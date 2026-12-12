module

public import LonelyRunner.Sieve.QuarticFlagDispatchExt

@[expose] public section

/-!
# Pure-Kernel Stage-0 / Stage-2 Ignition Bridge for `Mix(.50, 1/4)` (`QuarticIgnitionBridge`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`)
ignition layer on top of `LonelyRunner.Sieve.QuarticFlagDispatchExt` formalizing all 4 Stage-0 /
Stage-2 ignition levers from `ideas/RESEARCH_stage0_ignition_k19_21.md` across ALL `n ≥ 3`:

1. **§1 `L5b` Coloop-Complement Theorem (`coloopSet_card_ge_of_rank_one_max_card`,
   `card_lt_sub_of_rank_one_of_coloop_le`):**
   If `finrank ℝ V = j + 1`, `|C| = n - j`, and `matroidRank V C = 1`, then `Cᶜ ⊆ coloopSet V`,
   hence `j ≤ (coloopSet V).card`. Whenever `sMax < j`, the worst diagonal `k = n - j` is
   eliminated unconditionally (both automatically in `checkQuarticLevelAdvanceIgnition` and via
   the explicit `.coloopComplement` Stage-2 witness).
2. **§2 `L5a` `W`-Complement Cardinality-Share Closure (`one_sub_classWeightShareQuartic_mul_le`,
   `checkStage2WComplEtaQ`, `checkStage2WComplPddRowEtaQ`):**
   `(1 - classWeightShareQuartic u C) * totalWQuartic u ≤ (n - k) / 2`, refuting any rank-1 class
   `C` whenever `(n - k) / 2 < (1 - ρ_hi) * W_lo` with ZERO `lamHi` / `B_lower` dependence
   (for both `Dmax` and `PDD` at arbitrary `etaSq`, `.vor2D` or `.hkz3`).
3. **§3 `a`-Coupled Odd-Hadamard Cap (`oddHadamardCap`, `capWithOddOverflowUpTo`):**
   Every rank-`r` odd-weight dual basis supported on `a` coordinates has row squared-norms
   `≤ maxOddLe a`, giving `det(H Hᵀ) ≤ (maxOddLe a)^r` and unlocking `r_hi = [12, 13, 14]`.
4. **§4 Optional `LagrangeTailCut2` Branch Split + `wfFloor`-Aware `R++` (Grid & Fast Tangent):**
   - `tailGe` / `tailLe` telescoping cascade with automatic `W ≤ s / 2 + W_cut` truncation
     (`totalWQuartic_le_of_tailLe`).
   - `checkTailCutDirectW2Q` wired directly into BOTH `SectionBoundHoldsVor2D` and
     `SectionBoundHoldsHkz3`.
   - `wfFloor`-aware support-capped `R++` (NEVER dropping `s = 0`!) in BOTH `.grid`
     (`checkRppColoopQuarticLevelBoundedFloorQ`) and fast 30-tangent `.tang`
     (`checkRppColoopTangLevelBoundedQ`) modes.
5. **§5 Modular Ignition Checkers (`checkWIntervalChainIgnition_of_parts`,
   `checkWTailLayersIgnition_cons_of_parts`, `checkWTailLayersIgnition_last_of_parts`) &
   Multi-Round Global Descending-`B` Ladder (`GlobalIgnitionRound`, `GlobalIgnitionLadderValid`):**
   Each global round proves `Real.log (speedProd v) < B_r` across ALL covering `W`-regions/intervals
   using `B_{r-1}` as `bPrior` and feeds `B_r` into the next round.
6. **§6 Flagship Unconditional Endpoints (`∀ n ≥ 3`, ZERO `hcell`, ZERO `hcone`):**
   - `log_speedProd_lt_of_global_round_W17Ignition` / `_regions`
   - `log_speedProd_lt_of_globalLadder_W17Ignition`
   - `lonelyRunnerPosInt_W17Ignition_ladder_uncond`
   - `lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond`
   - `lonelyRunnerPosInt_W17Ignition_ladder_primeCert_noImproper_uncond`
   - Single-round flat-chain convenience wrappers `lonelyRunnerPosInt_W17Ignition_uncond` /
     `_primeCert_uncond` / `_primeCert_noImproper_uncond`.
7. **§7 Fast `decide +kernel` Smoke Tests** exercising every lever and checker path.
-/

namespace LonelyRunner.QuarticIgnitionBridge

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
open LonelyRunner.QuarticFlagDispatchExt

/-! ## §1  `L5b` Coloop-Complement Theorem (`k < n - j` whenever `j > sMax`) -/

section ColoopComplement

/-- **Coloop-Complement Theorem (`coloopSet_card_ge_of_rank_one_max_card`):**
If `finrank ℝ V = j + 1`, `C : Finset (Fin n)` has `C.card = n - j` (`j ≤ n`), and
`matroidRank V C = 1`, then every coordinate `i ∈ Cᶜ` is a coloop of `V` (`Cᶜ ⊆ coloopSet V`),
hence `j ≤ (coloopSet V).card`. -/
theorem coloopSet_card_ge_of_rank_one_max_card {n j : ℕ} (hjn : j ≤ n)
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    (C : Finset (Fin n)) (hC_card : C.card = n - j) (hC_rk : matroidRank V C = 1) :
    j ≤ (coloopSet V).card := by
  let f : V →ₗ[ℝ] (C → ℝ) := (restrictToF C).domRestrict V
  have hrange_f : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_domRestrict]
    exact hC_rk
  have hker_f : Module.finrank ℝ (LinearMap.ker f) = j := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_f, hV_dim] at h
    omega
  let K : Submodule ℝ (Fin n → ℝ) := (LinearMap.ker f).map V.subtype
  let L : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (restrictToF C)
  have hK_dim : Module.finrank ℝ K = j := by
    dsimp only [K]
    rw [Submodule.finrank_map_subtype_eq, hker_f]
  have hK_le_L : K ≤ L := by
    rintro x ⟨y, hy, rfl⟩
    exact LinearMap.mem_ker.mp hy
  have hsurj : Function.Surjective (restrictToF C) := fun g =>
    ⟨fun i => if hi : i ∈ C then g ⟨i, hi⟩ else 0, by
      ext ⟨i, hi⟩
      simp [restrictToF, hi]⟩
  have hL_dim : Module.finrank ℝ L = j := by
    have h := LinearMap.finrank_range_add_finrank_ker (restrictToF C)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_fin, hC_card] at h
    dsimp only [L]
    omega
  have hKL : K = L := Submodule.eq_of_le_of_finrank_eq hK_le_L (by rw [hK_dim, hL_dim])
  have hCc_sub : Cᶜ ⊆ coloopSet V := by
    intro i hi
    have hi_notC : i ∉ C := Finset.mem_compl.mp hi
    have hsingle_L : Pi.single i (1 : ℝ) ∈ L := by
      rw [LinearMap.mem_ker]
      ext ⟨k, hk⟩
      have hki : k ≠ i := fun h => hi_notC (h ▸ hk)
      simp [restrictToF, Pi.single_eq_of_ne hki]
    rw [← hKL] at hsingle_L
    rcases hsingle_L with ⟨y, _, hy_eq⟩
    exact mem_coloopSet.mpr (hy_eq ▸ y.2)
  have hCc_card : Cᶜ.card = j := by
    rw [Finset.card_compl, Fintype.card_fin, hC_card]
    omega
  rw [← hCc_card]
  exact Finset.card_le_card hCc_sub

/-- **Support-Capped Maximum Rank-1 Class Size (`card_lt_sub_of_rank_one_of_coloop_le`):**
If `(coloopSet V).card ≤ sMax` and `sMax < j`, then NO rank-1 class `C` can have `C.card = n - j`;
hence `C.card ≤ n - j - 1`. -/
theorem card_lt_sub_of_rank_one_of_coloop_le {n j sMax : ℕ} (hjn : j ≤ n) (hsj : sMax < j)
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    (hcol : (coloopSet V).card ≤ sMax)
    (C : Finset (Fin n)) (hC_le : C.card ≤ n - j) (hC_rk : matroidRank V C = 1) :
    C.card ≤ n - j - 1 := by
  by_contra h
  have heq : C.card = n - j := by omega
  have hge := coloopSet_card_ge_of_rank_one_max_card hjn V hV_dim C heq hC_rk
  omega

/-- Unconditional coloop-count bound `(coloopSet V).card ≤ j` for any `(j + 1)`-dimensional
subspace `V` (`j + 2 ≤ n`) containing a strictly positive vector `v`. -/
theorem coloopSet_card_le_of_pos_mem {n j : ℕ} (hjn : j + 2 ≤ n)
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hvV : (fun i => (v i : ℝ)) ∈ V) :
    (coloopSet V).card ≤ j := by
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
  have hcol_rk := matroidRank_union_coloops V Finset.univ
  rw [hrk_univ, Finset.univ_inter] at hcol_rk
  by_contra hgt
  push Not at hgt
  have hSc_rk0 : matroidRank V (Finset.univ \ coloopSet V) = 0 := by omega
  have hSc_ne : (Finset.univ \ coloopSet V).Nonempty := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (coloopSet V))
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    have hpos : 0 < (Finset.univ \ coloopSet V).card := by omega
    exact Finset.card_pos.mp hpos
  have h1 := one_le_matroidRank_of_pos_mem V hv hvV hSc_ne
  omega

end ColoopComplement

/-! ## §2  `L5a` `W`-Complement Cardinality-Share Closure (Zero-`lamHi`) -/

section WComplementClosure

/-- **`W`-Complement Lower Bound on Class Weight Share (`one_sub_classWeightShareQuartic_mul_le`):**
For any `u : Fin n → ℝ` with `u i ∈ (0, 1]` and `u k₀ = 1`, and any `C : Finset (Fin n)` with
`C.card = k`: `(1 - classWeightShareQuartic u C) * totalWQuartic u ≤ (n - k) / 2`. -/
theorem one_sub_classWeightShareQuartic_mul_le {n k : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (C : Finset (Fin n)) (hC : C.card = k) :
    (1 - classWeightShareQuartic u C) * totalWQuartic u ≤ (((n - k : ℕ) : ℝ) / 2) := by
  have hW_pos : 0 < totalWQuartic u := by
    have hb := totalWQuartic_bounds hu k₀ hk₀
    linarith [hb.1]
  have hsplit : (∑ i ∈ C, rppWQuartic (u i)) + (∑ i ∈ Cᶜ, rppWQuartic (u i)) = totalWQuartic u :=
    Finset.sum_add_sum_compl C (fun i => rppWQuartic (u i))
  have hlhs : (1 - classWeightShareQuartic u C) * totalWQuartic u =
      ∑ i ∈ Cᶜ, rppWQuartic (u i) := by
    unfold classWeightShareQuartic
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hW_pos.ne']
    linarith
  rw [hlhs]
  have hCc_card : Cᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hC]
  calc ∑ i ∈ Cᶜ, rppWQuartic (u i)
      ≤ ∑ _i ∈ Cᶜ, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
    _ = ((n - k : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hCc_card]
        ring

/-- Pure-rational `W`-Complement checker at arbitrary `etaSq` (`etaVor2D j` or `1`), with ZERO
`lamHi` or `B_lower` dependence! -/
def checkStage2WComplEtaQ (n k j M dCap : ℕ) (W_lo W_hi Fj etaSq : ℚ) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rho_hi : ℚ := (dCap : ℚ) ^ 2 * th2
  decide (1 ≤ j ∧ 2 ≤ k ∧ k ≤ n ∧ 1 ≤ dCap ∧ 0 < M ∧ 0 < W_lo ∧ 0 ≤ th2 ∧
    ((n - k : ℕ) : ℚ) / 2 < (1 - rho_hi) * W_lo)

/-- Soundness of `checkStage2WComplEtaQ` for ANY `etaSq : ℚ` (zero `lamHi`!). -/
theorem stage2_wCompl_eta_closed {n k j M dCap : ℕ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hd_le : C.gcd v ≤ dCap)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hchk : checkStage2WComplEtaQ n k j M dCap W_lo W_hi Fj etaSq = true) :
    False := by
  unfold checkStage2WComplEtaQ at hchk
  rcases decide_eq_true_eq.mp hchk with ⟨_, _, _, _, _, hWlo_posQ, hth_nnQ, hstrictQ⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  set th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  set rho_hi : ℚ := (dCap : ℚ) ^ 2 * th2
  have hth_nn : (0 : ℝ) ≤ (th2 : ℝ) := by exact_mod_cast hth_nnQ
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_posQ
  have hstrictR : (((n - k : ℕ) : ℝ) / 2) < (1 - (rho_hi : ℝ)) * (W_lo : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hstrictQ
    push_cast at h
    exact h
  have h1m_pos : 0 < 1 - (rho_hi : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) / 2 := by positivity
    nlinarith
  have hd_sq_le : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ (dCap : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2
  have hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ) := by
    dsimp only [rho_hi]; push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right hd_sq_le hth_nn)
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le hWlo_pos hW_lo
  have hstep1 : (1 - (rho_hi : ℝ)) * (W_lo : ℝ) ≤ (1 - (rho_hi : ℝ)) * totalWQuartic u :=
    mul_le_mul_of_nonneg_left hW_lo h1m_pos.le
  have hstep2 : (1 - (rho_hi : ℝ)) * totalWQuartic u ≤
      (1 - classWeightShareQuartic u C) * totalWQuartic u :=
    mul_le_mul_of_nonneg_right (by linarith) hW_pos.le
  have hstep3 := one_sub_classWeightShareQuartic_mul_le hu k₀ hk₀ C hk_eq
  linarith

/-- Pure-rational `W`-Complement + Silver Lemma 3.1 PDD checker at arbitrary `etaSq` (zero `lamHi`!):
`C.gcd v ≥ row.Gp` contradicts `log(speedProd v) < B0`; `C.gcd v ≤ row.Gp - 1` closes via
`W`-Complement. -/
def checkStage2WComplPddRowEtaQ (n k j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj etaSq B0 : ℚ) (row : Stage2RhoT3wPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2WComplEtaQ n k j M (row.Gp - 1) W_lo W_hi Fj etaSq

/-- Soundness of `checkStage2WComplPddRowEtaQ` for ANY `etaSq : ℚ` (zero `lamHi`!). -/
theorem stage2_wCompl_pdd_eta_closed {n k j M D N_Q : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B0 : ℚ} {row : Stage2RhoT3wPddRow}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hchk : checkStage2WComplPddRowEtaQ n k j M N_Q facs W_lo W_hi Fj etaSq B0 row = true) :
    False := by
  unfold checkStage2WComplPddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hwcompl_ok⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hlt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdvd C hk_eq hge hpdd_ok
    linarith
  · exact stage2_wCompl_eta_closed hv k₀ hmax C hk_eq hW_lo (by omega) hshare hwcompl_ok

end WComplementClosure

/-! ## §3  `a`-Coupled Odd-Hadamard Cap (`oddHadamardCap` & `capWithOddOverflowUpTo`) -/

section OddHadamardCap

/-- **`a`-Coupled Odd-Hadamard Cap (`oddHadamardCap`):**
Every rank-`r` odd-weight ternary dual basis supported on `a` coordinates has row squared-norms
`≤ maxOddLe a`, so `det(H Hᵀ) ≤ (maxOddLe a)^r`. -/
def oddHadamardCap (n r a : ℕ) : ℕ :=
  if r + 1 ≤ a ∧ a ≤ n then (maxOddLe a) ^ r else 0

/-- Soundness of `oddHadamardCap n` for EVERY positive rank `r ≥ 1` (zero `rieszDelta` needed!). -/
theorem oddHadamardCap_sound_pos {n : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {r a : ℕ} (hr1 : 1 ≤ r) (h : Fin r → Fin n → ℤ)
    (hh : IsGreedyOddBasis v h)
    (hsupp : (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a) :
    oddHadamardCap n r a ≠ 0 ∧
    ∃ (b : Fin r → Fin n → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (oddHadamardCap n r a : ℝ) := by
  set S_supp := suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))
  have ha_le : a ≤ n := hsupp ▸ (Finset.card_le_univ S_supp).trans_eq (Fintype.card_fin n)
  have hzero_out : ∀ (k : Fin r) (i : Fin n), i ∉ S_supp → h k i = 0 := by
    intro k i hi
    by_contra hne
    apply hi
    unfold S_supp suppSub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨vecQ (h k), Submodule.subset_span ⟨k, rfl⟩, Int.cast_ne_zero.mpr hne⟩
  have hRa : r + 1 ≤ a := by
    let restrictQ : (Fin n → ℚ) →ₗ[ℚ] (S_supp → ℚ) :=
      { toFun := fun f s => f s.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_li : LinearIndependent ℚ (fun k : Fin r => restrictQ (vecQ (h k))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : ∑ k : Fin r, c k • vecQ (h k) = 0 := by
        ext i
        by_cases hi : i ∈ S_supp
        · have hci := congrFun hc ⟨i, hi⟩
          simpa [restrictQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hci
        · have hmem : ∑ k : Fin r, c k • vecQ (h k) ∈
              Submodule.span ℚ (Set.range fun k => vecQ (h k)) :=
            Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
          by_contra hne
          exact hi (by unfold S_supp suppSub; simp; exact ⟨_, hmem, hne⟩)
      exact Fintype.linearIndependent_iff.mp hh.2.1 c h0
    have hS_ne : S_supp.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : vecQ (h ⟨0, hr1⟩) = 0 := by
        ext i
        have hi : i ∉ S_supp := by rw [hemp]; exact Finset.notMem_empty i
        simp [vecQ, hzero_out ⟨0, hr1⟩ i hi]
      exact hh.2.1.ne_zero ⟨0, hr1⟩ h0
    let vS : S_supp → ℚ := fun s => (v s.1 : ℚ)
    have hvS_not_mem : vS ∉ Submodule.span ℚ (Set.range fun k : Fin r => restrictQ (vecQ (h k))) := by
      intro hmem
      have horth_all : ∀ w ∈ Submodule.span ℚ (Set.range fun k : Fin r => restrictQ (vecQ (h k))),
          ∑ s : S_supp, w s * vS s = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨k, rfl⟩
          have hfull : ∑ i : Fin n, (h k i : ℚ) * (v i : ℚ) = 0 := by
            have hkZ := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh.1 k)).1).2
            exact_mod_cast hkZ
          have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S_supp),
              (h k i : ℚ) * (v i : ℚ) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [hzero_out k i (Finset.mem_filter.mp hi).2]; simp
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ S_supp),
            hrest, add_zero] at hfull
          rw [← hfull]
          refine Finset.sum_bij (fun s _ => s.1)
            (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
            (fun _ _ _ _ h' => Subtype.ext h')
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
          ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, mul_self_pos.mpr (Nat.cast_ne_zero.mpr (hv_pos i₀).ne')⟩
      linarith
    have hlt : Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin r => restrictQ (vecQ (h k)))) <
        Module.finrank ℚ (S_supp → ℚ) := by
      apply Submodule.finrank_lt
      intro htop
      exact hvS_not_mem (htop ▸ Submodule.mem_top)
    rw [finrank_span_eq_card hres_li, Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hlt
    omega
  have hval : oddHadamardCap n r a = (maxOddLe a) ^ r := by
    simp [oddHadamardCap, hRa, ha_le]
  have hmo_pos : 0 < maxOddLe a := by
    unfold maxOddLe; split_ifs <;> omega
  rw [hval]
  refine ⟨pow_ne_zero r hmo_pos.ne', h, linearIndependent_real_of_rat hh.2.1,
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh.1 k)).1).2, rfl, ?_⟩
  have hhad := gramMat_det_le_prod_normSq (fun k : Fin r => vecR (h k))
  have hterm : ∀ k : Fin r, normSq (vecR (h k)) ≤ (maxOddLe a : ℝ) := fun k => by
    have hkO := Finset.mem_filter.mp (hh.1 k)
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hkO.1).1
    rw [normSq_vecR_eq_l1Weight hbox]
    have hl1_le_a : l1Weight (h k) ≤ a := by
      unfold l1Weight
      have hsum_S : ∑ s : Fin n, (h k s).natAbs = ∑ s ∈ S_supp, (h k s).natAbs := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S_supp) fun s _ hs => ?_
        simp [hzero_out k s hs]
      rw [hsum_S]
      have htern := (mem_ternaryRels.mp hkO.1).1
      calc ∑ s ∈ S_supp, (h k s).natAbs
          ≤ ∑ _s ∈ S_supp, (1 : ℕ) := Finset.sum_le_sum fun s _ => by
            rcases htern s with hs | hs | hs <;> simp [hs]
        _ = S_supp.card := by simp
        _ = a := hsupp
    have hodd : l1Weight (h k) % 2 = 1 := Nat.odd_iff.mp hkO.2
    have hle_odd : l1Weight (h k) ≤ maxOddLe a := by
      unfold maxOddLe; split_ifs <;> omega
    exact_mod_cast hle_odd
  have hprod_le : (∏ k : Fin r, normSq (vecR (h k))) ≤ (((maxOddLe a) ^ r : ℕ) : ℝ) := by
    calc ∏ k : Fin r, normSq (vecR (h k))
        ≤ ∏ _k : Fin r, (maxOddLe a : ℝ) :=
          prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
      _ = (((maxOddLe a) ^ r : ℕ) : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  exact hhad.trans hprod_le

/-- For any `2 ≤ n` with `0 < rieszDelta n`, `oddHadamardCap n` is unconditionally sound for ALL
`(r, a)`. -/
theorem oddHadamardCap_sound {n : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n) :
    HasCapSound n (oddHadamardCap n) := by
  intro v hv_pos _ hce r a h hh hsupp
  by_cases hr0 : r = 0
  · subst hr0
    exfalso
    have hriesz := riesz_odd_sub_even_gt_delta hn hv_pos hce
    have hO_empty : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hsp := hh.2.2.2.1 x hx
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hsp
      have hx0 : x = 0 := by
        ext i
        have hi := congrFun hsp i
        exact Int.cast_eq_zero.mp hi
      have hodd := (Finset.mem_filter.mp hx).2
      rw [hx0] at hodd
      have hl0 : l1Weight (0 : Fin n → ℤ) = 0 := by simp [l1Weight]
      rw [hl0] at hodd
      exact Nat.not_odd_zero hodd
    rw [hO_empty, Finset.sum_empty] at hriesz
    have hE_nn : (0 : ℝ) ≤ ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
      Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (by positivity)
    linarith
  · exact oddHadamardCap_sound_pos hv_pos (by omega) h hh hsupp

/-- Combines an upper-bounded cap `cap` on `r ≤ r_cut` with the sharp `a`-coupled
`oddHadamardCap n` (`(maxOddLe a)^r`) for `r > r_cut`. -/
def capWithOddOverflowUpTo (n r_cut : ℕ) (cap : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  if r ≤ r_cut then cap r a else oddHadamardCap n r a

/-- Soundness of `capWithOddOverflowUpTo n r_cut cap` directly from any bounded-rank soundness
witness on `0 ≤ r ≤ r_cut` (matches `SpecConeSound.HasCapSoundUpTo n r_cut cap` definitionally;
zero `rieszDelta` hypothesis needed!). -/
theorem hasCapSound_capWithOddOverflowUpTo_of_bounded {n r_cut : ℕ} {cap : ℕ → ℕ → ℕ}
    (h_upTo : ∀ (v : Fin n → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →
      ∀ (r a : ℕ) (h : Fin r → Fin n → ℤ),
        0 ≤ r → r ≤ r_cut →
        IsGreedyOddBasis v h →
        (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a →
        cap r a ≠ 0 ∧
        ∃ (b : Fin r → Fin n → ℤ),
          LinearIndependent ℝ (fun k => vecR (b k)) ∧
          (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
          Submodule.span ℝ (Set.range fun k => vecR (b k)) =
            Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
          (gramMat (fun k => vecR (b k))).det ≤ (cap r a : ℝ)) :
    HasCapSound n (capWithOddOverflowUpTo n r_cut cap) := by
  intro v hv_pos hv_inj hce r a h hh hsupp
  unfold capWithOddOverflowUpTo
  split_ifs with hr
  · exact h_upTo v hv_pos hv_inj hce r a h (Nat.zero_le r) hr hh hsupp
  · exact oddHadamardCap_sound_pos hv_pos (by omega) h hh hsupp

/-- Soundness of `capWithOddOverflowUpTo n r_cut cap` directly from `HasCapSound n cap`
(zero `rieszDelta` hypothesis needed!). -/
theorem hasCapSound_capWithOddOverflowUpTo {n r_cut : ℕ} {cap : ℕ → ℕ → ℕ}
    (hcap : HasCapSound n cap) :
    HasCapSound n (capWithOddOverflowUpTo n r_cut cap) :=
  hasCapSound_capWithOddOverflowUpTo_of_bounded
    (fun v hv_pos hv_inj hce r a h _ _ hh hsupp => hcap v hv_pos hv_inj hce r a h hh hsupp)

end OddHadamardCap

/-! ## §4  `LagrangeTailCut2` Branch Split & `wfFloor`-Aware `R++` (Grid + Fast Tangent) -/

section TailCut2AndFloorRpp

/-! ### §4.1  Tail-Weight Predicates & `W ≤ s / 2 + W_cut` Truncation -/

/-- Lower-tail predicate: every `(n - s)`-subset `T` avoiding `k₀` has weight `≥ W_cut`. -/
def tailGe (n s : ℕ) (u : Fin n → ℝ) (k₀ : Fin n) (W_cut : ℝ) : Prop :=
  ∀ T : Finset (Fin n), T.card = n - s → k₀ ∉ T → W_cut ≤ ∑ i ∈ T, rppWQuartic (u i)

/-- Upper-tail predicate: there exists an `(n - s)`-subset `T` avoiding `k₀` of weight `≤ W_cut`. -/
def tailLe (n s : ℕ) (u : Fin n → ℝ) (k₀ : Fin n) (W_cut : ℝ) : Prop :=
  ∃ T : Finset (Fin n), T.card = n - s ∧ k₀ ∉ T ∧ ∑ i ∈ T, rppWQuartic (u i) ≤ W_cut

theorem tailGe_or_tailLe (n s : ℕ) (u : Fin n → ℝ) (k₀ : Fin n) (W_cut : ℝ) :
    tailGe n s u k₀ W_cut ∨ tailLe n s u k₀ W_cut := by
  by_cases h : tailGe n s u k₀ W_cut
  · exact Or.inl h
  · right
    unfold tailGe at h
    push Not at h
    rcases h with ⟨T, hcard, hk₀, hlt⟩
    exact ⟨T, hcard, hk₀, hlt.le⟩

/-- If `tailGe n s u k₀ W_cut` holds and `W_cut ≤ 1 / 2`, then EVERY subset `F` with
`n - s ≤ F.card` has weight `≥ W_cut`. -/
theorem tail_ge_of_tailGe {n s : ℕ} {u : Fin n → ℝ} {k₀ : Fin n} {W_cut : ℝ}
    (hk₀ : u k₀ = 1) (hW_half : W_cut ≤ 1 / 2)
    (hT : tailGe n s u k₀ W_cut)
    {F : Finset (Fin n)} (hFcard : n - s ≤ F.card) :
    W_cut ≤ ∑ i ∈ F, rppWQuartic (u i) := by
  by_cases hk₀F : k₀ ∈ F
  · have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk₀F
    rw [hk₀, rppWQuartic_one] at h1
    exact hW_half.trans h1
  · rcases Finset.exists_subset_card_eq hFcard with ⟨T, hTF, hTcard⟩
    have hk₀T : k₀ ∉ T := fun h => hk₀F (hTF h)
    have h1 := hT T hTcard hk₀T
    have h2 : ∑ i ∈ T, rppWQuartic (u i) ≤ ∑ i ∈ F, rppWQuartic (u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTF fun i _ _ => rppWQuartic_nonneg (u i)
    exact h1.trans h2

/-- **Automatic `W` Upper Truncation under `tailLe` (`totalWQuartic_le_of_tailLe`):**
If `tailLe n s u k₀ W_cut` holds (`s ≤ n`), then `totalWQuartic u ≤ s / 2 + W_cut`! -/
theorem totalWQuartic_le_of_tailLe {n s : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hsn : s ≤ n) {W_cut : ℝ}
    (hT : tailLe n s u k₀ W_cut) :
    totalWQuartic u ≤ (s : ℝ) / 2 + W_cut := by
  rcases hT with ⟨T, hTcard, _, hTsum⟩
  have hsplit : (∑ i ∈ T, rppWQuartic (u i)) + (∑ i ∈ Tᶜ, rppWQuartic (u i)) = totalWQuartic u :=
    Finset.sum_add_sum_compl T (fun i => rppWQuartic (u i))
  have hTc_card : Tᶜ.card = s := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
    omega
  have hTc_le : ∑ i ∈ Tᶜ, rppWQuartic (u i) ≤ (s : ℝ) / 2 := by
    calc ∑ i ∈ Tᶜ, rppWQuartic (u i)
        ≤ ∑ _i ∈ Tᶜ, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      _ = (s : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul, hTc_card]; ring
  linarith

/-! ### §4.2  `LagrangeTailCut2` `DirectW` Checker & `Vor2D` / `HKZ-3` SectionBound Bridges -/

theorem exp_div_pow_le_max_endpoints {m : ℕ} {μ W_lo W_hi W : ℝ}
    (hlo_pos : 0 < W_lo) (hlo : W_lo ≤ W) (hhi : W ≤ W_hi) :
    Real.exp (μ * (W - 1 / 2)) / W ^ m ≤
      max (Real.exp (μ * (W_lo - 1 / 2)) / W_lo ^ m)
          (Real.exp (μ * (W_hi - 1 / 2)) / W_hi ^ m) := by
  have hW_pos : 0 < W := lt_of_lt_of_le hlo_pos hlo
  have hhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hhi
  by_cases heq : W_lo = W_hi
  · have hW : W = W_lo := le_antisymm (hhi.trans heq.symm.le) hlo
    rw [hW]; exact le_max_left _ _
  · have hdiff : 0 < W_hi - W_lo := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) heq)
    set t : ℝ := (W - W_lo) / (W_hi - W_lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hdiff.le
    have ht1 : t ≤ 1 := (div_le_one hdiff).mpr (sub_le_sub_right hhi W_lo)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : (1 - t) * W_lo + t * W_hi = W := by
      dsimp [t]; field_simp [hdiff.ne']; ring
    have hlog1 : Real.log W_lo - Real.log W ≤ W_lo / W - 1 := by
      rw [← Real.log_div hlo_pos.ne' hW_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hlo_pos hW_pos)
    have hlog2 : Real.log W_hi - Real.log W ≤ W_hi / W - 1 := by
      rw [← Real.log_div hhi_pos.ne' hW_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hhi_pos hW_pos)
    have hlog : (1 - t) * Real.log W_lo + t * Real.log W_hi ≤ Real.log W := by
      have ha := mul_le_mul_of_nonneg_left hlog1 h1t
      have hb := mul_le_mul_of_nonneg_left hlog2 ht0
      have hsum : (1 - t) * (W_lo / W - 1) + t * (W_hi / W - 1) = 0 := by
        have h1 : (1 - t) * (W_lo / W - 1) + t * (W_hi / W - 1) =
            ((1 - t) * W_lo + t * W_hi) / W - 1 := by ring
        rw [h1, hcomb, div_self hW_pos.ne', sub_self]
      linarith
    set f : ℝ → ℝ := fun x => μ * (x - 1 / 2) - (m : ℝ) * Real.log x
    have hf_le : f W ≤ (1 - t) * f W_lo + t * f W_hi := by
      dsimp [f]
      have hlin : μ * (W - 1 / 2) = (1 - t) * (μ * (W_lo - 1 / 2)) + t * (μ * (W_hi - 1 / 2)) := by
        rw [← hcomb]; ring
      have hmlog : (m : ℝ) * ((1 - t) * Real.log W_lo + t * Real.log W_hi) ≤ (m : ℝ) * Real.log W :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
      linarith
    have hmax : (1 - t) * f W_lo + t * f W_hi ≤ max (f W_lo) (f W_hi) := by
      calc (1 - t) * f W_lo + t * f W_hi
          ≤ (1 - t) * max (f W_lo) (f W_hi) + t * max (f W_lo) (f W_hi) := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
        _ = max (f W_lo) (f W_hi) := by ring
    have hexp_eq : ∀ x : ℝ, 0 < x → Real.exp (f x) = Real.exp (μ * (x - 1 / 2)) / x ^ m := by
      intro x hx
      dsimp [f]
      rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hx]
    rw [← hexp_eq W hW_pos, ← hexp_eq W_lo hlo_pos, ← hexp_eq W_hi hhi_pos]
    rcases le_total (f W_lo) (f W_hi) with h | h
    · rw [max_eq_right h] at hmax
      exact (Real.exp_le_exp.mpr (hf_le.trans hmax)).trans (le_max_right _ _)
    · rw [max_eq_left h] at hmax
      exact (Real.exp_le_exp.mpr (hf_le.trans hmax)).trans (le_max_left _ _)

/-- Pure-rational `LagrangeTailCut2` `DirectW` certificate checker. -/
def checkTailCutDirectW2Q (n r s kExp1 kExp2 : ℕ)
    (W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2 : ℚ)
    (certIn1 : LagrangeMinCert) (certOut1 : LagrangeMoutCert)
    (certIn2 : LagrangeMinCert) (certOut2 : LagrangeMoutCert) : Bool :=
  decide (0 < n) && decide (1 ≤ r) && decide (r ≤ n) &&
  decide (1 ≤ s) && decide (s ≤ n) &&
  decide (0 < W_lo) && decide (W_lo ≤ W_hi) && decide (0 ≤ W_cut) &&
  decide (0 < H_val) && decide (0 ≤ μ1) && decide (0 ≤ μ2) &&
  decide (0 ≤ eCap1) && decide (0 ≤ eCap2) &&
  decide (certIn1.mu = μ1) && decide (certOut1.mu = μ1) &&
  decide (certIn2.mu = μ2) && decide (certOut2.mu = μ2) &&
  checkLagrangeMinCert certIn1 && checkLagrangeMoutCert n certOut1 &&
  checkLagrangeMinCert certIn2 && checkLagrangeMoutCert n certOut2 &&
  checkExpDivPowQ kExp1 n (μ1 * (W_lo - 1 / 2)) W_lo eCap1 &&
  checkExpDivPowQ kExp1 n (μ1 * (W_hi - 1 / 2)) W_hi eCap1 &&
  checkExpDivPowQ kExp2 1 (μ2 * W_cut) 1 eCap2 &&
  ([true, false]).all fun k0In =>
    let rr := if k0In then r - 1 else r
    let qk0 : ℚ := if k0In then 1 else (1 : ℚ) / (2 : ℚ) ^ n
    (List.range (rr + 1)).all fun t =>
      if t ≤ n - s ∧ rr - t ≤ s - 1 then
        decide (H_val ^ n * (eCap1 * eCap2 * qk0 *
          certIn1.bound ^ (rr - t) * certOut1.bound ^ (s - 1 - (rr - t)) *
          certIn2.bound ^ t * certOut2.bound ^ (n - s - t)) ≤ 1)
      else true

/-- Soundness of `checkTailCutDirectW2Q` for every `r`-subset `B : Finset (Fin n)`. -/
theorem direct_W_quartic_tailCut2_of_check {n r s kExp1 kExp2 : ℕ}
    {W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2 : ℚ}
    {certIn1 : LagrangeMinCert} {certOut1 : LagrangeMoutCert}
    {certIn2 : LagrangeMinCert} {certOut2 : LagrangeMoutCert}
    (hchk : checkTailCutDirectW2Q n r s kExp1 kExp2 W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2
      certIn1 certOut1 certIn2 certOut2 = true)
    (u : Fin n → ℝ) (k0 : Fin n)
    (hu : ∀ k, 0 < u k ∧ u k ≤ 1) (hk0 : u k0 = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u)
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hTail : tailLe n s u k0 (W_cut : ℝ))
    (B : Finset (Fin n)) (hB : B.card = r) :
    (H_val : ℝ) ^ n * (∏ k : Fin n, (u k) ^ 2) ≤
      (totalWQuartic u) ^ n * (∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n) := by
  unfold checkTailCutDirectW2Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hr1⟩, _⟩, hs1⟩, hsn⟩, hWlo_pos⟩, _⟩, _⟩,
    hH_pos⟩, hμ1_nn⟩, hμ2_nn⟩, he1_nn⟩, he2_nn⟩, hci1_mu⟩, hco1_mu⟩, hci2_mu⟩, hco2_mu⟩,
    hci1⟩, hco1⟩, hci2⟩, hco2⟩, hexp1_lo⟩, hexp1_hi⟩, hexp2⟩, hcases⟩
  rcases hTail with ⟨T, hTcard, hk0T, hTsum⟩
  set W : ℝ := totalWQuartic u
  have hWloR : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_pos
  have hW_pos : 0 < W := lt_of_lt_of_le hWloR hW_lo
  have hq_pos : ∀ k, 0 < speedWeightQuartic (u k) := fun k => speedWeightQuartic_pos (u k)
  have hq1_eq : speedWeightQuartic 1 = 2 := speedWeightQuartic_one
  have hQ_pos : 0 < ∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n :=
    Finset.prod_pos fun k _ => pow_pos (hq_pos k) n
  have hTsum_nn : 0 ≤ ∑ i ∈ T, rppWQuartic (u i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq_pos i).le
  set Top : Finset (Fin n) := (Finset.univ \ T).erase k0
  have hk0_in_sdiff : k0 ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k0, hk0T⟩
  have hTop_card : Top.card = s - 1 := by
    have h1 : (Finset.univ \ T).card = s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
      omega
    rw [Finset.card_erase_of_mem hk0_in_sdiff, h1]
  have hdisj_Top_T : Disjoint Top T := by
    rw [Finset.disjoint_left]
    intro x hxTop hxT
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxTop)).2 hxT
  have hk0_not_Top : k0 ∉ Top := Finset.notMem_erase k0 _
  have hunion_all : insert k0 (Top ∪ T) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Top, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_univ, true_and, iff_true]
    by_cases h1 : x = k0
    · left; exact h1
    · right; by_cases h2 : x ∈ T
      · right; exact h2
      · left; exact ⟨h1, h2⟩
  have hw_k0 : rppWQuartic (u k0) = 1 / 2 := by rw [hk0]; exact rppWQuartic_one
  have hTop_sum : ∑ i ∈ Top, rppWQuartic (u i) ≤ W - 1 / 2 := by
    have hW_eq : W = rppWQuartic (u k0) + (∑ i ∈ Top, rppWQuartic (u i)) + (∑ i ∈ T, rppWQuartic (u i)) := by
      change ∑ i : Fin n, rppWQuartic (u i) = _
      rw [← hunion_all, Finset.sum_insert (by simp [hk0_not_Top, hk0T]),
          Finset.sum_union hdisj_Top_T]; ring
    linarith
  have hMin1 : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-(μ1 : ℝ) * rppWQuartic x) ≤ (certIn1.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hci1_mu]; exact lagrangeMin_le_of_cert hci1 hx1 hx2
  have hMout1 : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-(μ1 : ℝ) * rppWQuartic x) ≤ (certOut1.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hco1_mu]; exact lagrangeMout_le_of_cert hco1 hx1 hx2
  have hMin2 : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-(μ2 : ℝ) * rppWQuartic x) ≤ (certIn2.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hci2_mu]; exact lagrangeMin_le_of_cert hci2 hx1 hx2
  have hMout2 : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-(μ2 : ℝ) * rppWQuartic x) ≤ (certOut2.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hco2_mu]; exact lagrangeMout_le_of_cert hco2 hx1 hx2
  have hMin1_nn : 0 ≤ (certIn1.bound : ℝ) := by
    have h1 := hMin1 1 zero_lt_one le_rfl; have : 0 ≤ (1 : ℝ) ^ 2 * Real.exp (-(μ1 : ℝ) * rppWQuartic 1) := by positivity
    exact this.trans h1
  have hMout1_nn : 0 ≤ (certOut1.bound : ℝ) := by
    have h1 := hMout1 1 zero_lt_one le_rfl
    have : 0 ≤ ((1 : ℝ) ^ 2 / (speedWeightQuartic 1) ^ n) * Real.exp (-(μ1 : ℝ) * rppWQuartic 1) := by
      rw [hq1_eq]; positivity
    exact this.trans h1
  have hMin2_nn : 0 ≤ (certIn2.bound : ℝ) := by
    have h1 := hMin2 1 zero_lt_one le_rfl; have : 0 ≤ (1 : ℝ) ^ 2 * Real.exp (-(μ2 : ℝ) * rppWQuartic 1) := by positivity
    exact this.trans h1
  have hMout2_nn : 0 ≤ (certOut2.bound : ℝ) := by
    have h1 := hMout2 1 zero_lt_one le_rfl
    have : 0 ≤ ((1 : ℝ) ^ 2 / (speedWeightQuartic 1) ^ n) * Real.exp (-(μ2 : ℝ) * rppWQuartic 1) := by
      rw [hq1_eq]; positivity
    exact this.trans h1
  have hTop_lag := prod_stage2_subset_le_lagrange hu Top B
    (by exact_mod_cast hμ1_nn) hTop_sum hMin1_nn hMout1_nn hMin1 hMout1
  have hT_lag := prod_stage2_subset_le_lagrange hu T B
    (by exact_mod_cast hμ2_nn) hTsum hMin2_nn hMout2_nn hMin2 hMout2
  have hexp1 : Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n ≤ (eCap1 : ℝ) := by
    have h1 := exp_div_pow_le_max_endpoints (m := n) (μ := (μ1 : ℝ)) hWloR hW_lo hW_hi
    have hlo_e := exp_div_pow_le_of_checkExpDivPowQ hexp1_lo
    have hhi_e := exp_div_pow_le_of_checkExpDivPowQ hexp1_hi
    push_cast at hlo_e hhi_e
    exact h1.trans (max_le hlo_e hhi_e)
  have hexp2_e : Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) ≤ (eCap2 : ℝ) := by
    have h2 := exp_div_pow_le_of_checkExpDivPowQ hexp2
    push_cast at h2; simpa using h2
  set f : Fin n → ℝ := fun k => if k ∈ B then (u k) ^ 2 else (u k) ^ 2 / (speedWeightQuartic (u k)) ^ n
  have hprod_eq : (∏ k : Fin n, (u k) ^ 2) / (∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n) =
      ∏ k : Fin n, f k := by
    have hsplit : (Finset.univ : Finset (Fin n)) = B ∪ (Finset.univ \ B) := by ext x; simp
    have hdisjB : Disjoint B (Finset.univ \ B) := Finset.disjoint_sdiff
    have hnum : ∏ k : Fin n, (u k) ^ 2 = (∏ k ∈ B, (u k) ^ 2) * (∏ k ∈ Finset.univ \ B, (u k) ^ 2) := by
      conv_lhs => rw [hsplit]
      exact Finset.prod_union hdisjB
    have hrhs : ∏ k : Fin n, f k = (∏ k ∈ B, f k) * (∏ k ∈ Finset.univ \ B, f k) := by
      conv_lhs => rw [hsplit]
      exact Finset.prod_union hdisjB
    rw [hnum, hrhs, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_; simp [f, hk]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkB : k ∉ B := (Finset.mem_sdiff.mp hk).2
      simp [f, hkB]
  have hprod_split_S : ∀ S : Finset (Fin n),
      ∏ k ∈ S, f k = (∏ i ∈ B ∩ S, (u i) ^ 2) * (∏ i ∈ S \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) := by
    intro S
    have h1 : S = (B ∩ S) ∪ (S \ B) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ B <;> tauto
    have h2 : Disjoint (B ∩ S) (S \ B) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    conv_lhs => rw [h1]
    rw [Finset.prod_union h2]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_; simp [f, (Finset.mem_inter.mp hk).1]
    · refine Finset.prod_congr rfl fun k hk => ?_; simp [f, (Finset.mem_sdiff.mp hk).2]
  have hprod_3 : ∏ k : Fin n, f k = f k0 * (∏ k ∈ Top, f k) * (∏ k ∈ T, f k) := by
    rw [← hunion_all, Finset.prod_insert (by simp [hk0_not_Top, hk0T]),
        Finset.prod_union hdisj_Top_T, mul_assoc]
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    dsimp [f]; split_ifs
    · exact sq_nonneg _
    · exact div_nonneg (sq_nonneg _) (pow_nonneg (hq_pos k).le n)
  have hfk0_eq : f k0 = if k0 ∈ B then (1 : ℝ) else 1 / (2 : ℝ) ^ n := by
    dsimp [f]; rw [hk0]; split_ifs
    · norm_num
    · rw [hq1_eq]; norm_num
  have hcard_BT : (B ∩ T).card + (B ∩ Top).card + (if k0 ∈ B then 1 else 0) = r := by
    have hB_eq : B = (B ∩ T) ∪ (B ∩ Top) ∪ (if k0 ∈ B then {k0} else ∅) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Top, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      by_cases hxk : x = k0
      · subst hxk; split_ifs with hkB <;> simp [hkB, hk0T]
      · split_ifs with hkB
        · simp only [Finset.mem_singleton, hxk, or_false]; by_cases hxT : x ∈ T <;> tauto
        · simp only [Finset.notMem_empty, or_false]; by_cases hxT : x ∈ T <;> tauto
    have hd1 : Disjoint (B ∩ T) (B ∩ Top) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        Finset.disjoint_left.mp hdisj_Top_T (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hd2 : Disjoint ((B ∩ T) ∪ (B ∩ Top)) (if k0 ∈ B then {k0} else ∅) := by
      split_ifs
      · simp [hk0T, hk0_not_Top]
      · simp
    have hc := congrArg Finset.card hB_eq
    rw [hB, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    split_ifs at hc ⊢ <;> simpa using hc.symm
  have hcard_T_sdiff : (T \ B).card = n - s - (B ∩ T).card := by
    have h1 : (B ∩ T).card + (T \ B).card = T.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ B <;> tauto
    omega
  have hcard_Top_sdiff : (Top \ B).card = s - 1 - (B ∩ Top).card := by
    have h1 : (B ∩ Top).card + (Top \ B).card = Top.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ B <;> tauto
    omega
  set k0B : Bool := decide (k0 ∈ B)
  have hk0B_mem : k0B ∈ ([true, false] : List Bool) := by cases k0B <;> simp
  have hcase_k0 := List.all_eq_true.mp hcases k0B hk0B_mem
  set rr : ℕ := if k0B then r - 1 else r
  set t : ℕ := (B ∩ T).card
  have ht_le_rr : t ≤ rr := by
    dsimp [t, rr, k0B]; by_cases h : k0 ∈ B <;> simp [h] at hcard_BT ⊢ <;> omega
  have ht_le_ns : t ≤ n - s := by
    dsimp [t]; exact (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
  have hTop_B_eq : (B ∩ Top).card = rr - t := by
    dsimp [t, rr, k0B]; by_cases h : k0 ∈ B <;> simp [h] at hcard_BT ⊢ <;> omega
  have hrr_t_le : rr - t ≤ s - 1 := by
    rw [← hTop_B_eq]
    exact (Finset.card_le_card Finset.inter_subset_right).trans hTop_card.le
  have hcase_t := List.all_eq_true.mp hcase_k0 t (List.mem_range.mpr (Nat.lt_succ_of_le ht_le_rr))
  simp only [ht_le_ns, hrr_t_le, and_self, ↓reduceIte, decide_eq_true_eq] at hcase_t
  set qk0Q : ℚ := if k0B then 1 else (1 : ℚ) / (2 : ℚ) ^ n
  have hfk0_cast : f k0 = (qk0Q : ℝ) := by
    rw [hfk0_eq]; dsimp [qk0Q, k0B]; by_cases h : k0 ∈ B <;> simp [h]
  have hboundR : (H_val : ℝ) ^ n * ((eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) *
      (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
      (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t)) ≤ 1 := by
    exact_mod_cast hcase_t
  have hratio_le : (∏ k : Fin n, (u k) ^ 2) / (W ^ n * ∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n) ≤
      (eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) *
      (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
      (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by
    rw [div_mul_eq_div_div, div_right_comm, hprod_eq, hprod_3, hfk0_cast,
        hprod_split_S Top, hprod_split_S T]
    have hT_nn : 0 ≤ (∏ i ∈ B ∩ T, (u i) ^ 2) * (∏ i ∈ T \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) := by
      rw [← hprod_split_S T]; exact Finset.prod_nonneg fun k _ => hf_nn k
    have hqk0_nn : 0 ≤ (qk0Q : ℝ) := by rw [← hfk0_cast]; exact hf_nn k0
    have hstep1 : (qk0Q : ℝ) * ((∏ i ∈ B ∩ Top, (u i) ^ 2) * (∏ i ∈ Top \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
        ((∏ i ∈ B ∩ T, (u i) ^ 2) * (∏ i ∈ T \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) ≤
        (qk0Q : ℝ) * (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) * (certIn1.bound : ℝ) ^ (B ∩ Top).card * (certOut1.bound : ℝ) ^ (Top \ B).card) *
        (Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) * (certIn2.bound : ℝ) ^ (B ∩ T).card * (certOut2.bound : ℝ) ^ (T \ B).card) := by
      have hm1 := mul_le_mul_of_nonneg_left hTop_lag hqk0_nn
      exact mul_le_mul hm1 hT_lag hT_nn (by positivity)
    have hstep2 := div_le_div_of_nonneg_right hstep1 (pow_pos hW_pos n).le
    calc _ ≤ (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) *
          (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
          (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by
            refine hstep2.trans_eq ?_
            rw [hTop_B_eq, hcard_Top_sdiff, hTop_B_eq, hcard_T_sdiff]; ring
      _ ≤ (eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) *
          (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
          (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by
            have h12 : (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) ≤
                (eCap1 : ℝ) * (eCap2 : ℝ) :=
              mul_le_mul hexp1 hexp2_e (Real.exp_pos _).le (by exact_mod_cast he1_nn)
            have hrest_nn : 0 ≤ (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) *
                (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by positivity
            have hmul := mul_le_mul_of_nonneg_right h12 hrest_nn
            linarith [show (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) *
                ((qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                 (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t)) =
                (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) *
                (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) by ring,
              show (eCap1 : ℝ) * (eCap2 : ℝ) *
                ((qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                 (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t)) =
                (eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) *
                (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) * (certIn2.bound : ℝ) ^ t *
                (certOut2.bound : ℝ) ^ (n - s - t) by ring]
  have hden_pos : 0 < W ^ n * ∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n :=
    mul_pos (pow_pos hW_pos n) hQ_pos
  have hH_nn : 0 ≤ (H_val : ℝ) ^ n := pow_nonneg (by exact_mod_cast hH_pos.le) n
  have hfin := (mul_le_mul_of_nonneg_left hratio_le hH_nn).trans hboundR
  rw [← mul_div_assoc, div_le_one hden_pos] at hfin
  exact hfin

/-- Shared covolume inequality extracted from `checkTailCutDirectW2Q`, feeding directly into BOTH
`SectionBoundHoldsVor2D` and `SectionBoundHoldsHkz3`. -/
private theorem covol_of_tailCutDirectW2 {n r m s kExp1 kExp2 : ℕ}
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
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2 X : ℚ} {D_cell : ℝ}
    {certIn1 : LagrangeMinCert} {certOut1 : LagrangeMoutCert}
    {certIn2 : LagrangeMinCert} {certOut2 : LagrangeMoutCert}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hTail : tailLe n s (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ (W_cut : ℝ))
    (hchk : checkTailCutDirectW2Q n r s kExp1 kExp2 W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2
      certIn1 certOut1 certIn2 certOut2 = true)
    (hH_pos : 0 < (H_val : ℝ)) (_hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (X : ℝ) * 1 / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m,
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢; omega
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
  have hu_orig : ∀ k : Fin n, 0 < u_orig k ∧ u_orig k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))⟩
  have hk₀_orig : u_orig k₀ = 1 := div_self hM_pos.ne'
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightQuartic_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightQuartic_mono (hu_anti hij)
  -- Top-`r` coordinates in `u_orig` via `σ`
  let B_idx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < r)
  let B : Finset (Fin n) := B_idx.image σ
  have hBidx_card : B_idx.card = r := by
    have heq : B_idx = Finset.image (fun i : Fin r => (⟨i.1, by omega⟩ : Fin n)) Finset.univ := by
      ext x
      simp only [B_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = r := by
    rw [Finset.card_image_of_injective _ σ.injective, hBidx_card]
  have hpow_bound := direct_W_quartic_tailCut2_of_check hchk u_orig k₀ hu_orig hk₀_orig
    hW_lo hW_hi hTail B hB_card
  -- Take the `(1 / n)`-th power of `hpow_bound`
  have hW_pos : 0 < totalWQuartic u_orig := by
    have hb := totalWQuartic_bounds hu_orig k₀ hk₀_orig; linarith [hb.1]
  have hQ_out_pos : 0 < ∏ k ∈ Finset.univ \ B, q_orig k :=
    Finset.prod_pos fun k _ => hq_orig_pos k
  have hprod_u_pos : 0 < ∏ k : Fin n, u_orig k :=
    Finset.prod_pos fun k _ => (hu_orig k).1
  have hinv_n_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrpow_le : (H_val : ℝ) * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWQuartic u_orig * ∏ k ∈ Finset.univ \ B, q_orig k := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_bound hinv_n_nn
    have hlhs : ((H_val : ℝ) ^ n * ∏ k : Fin n, u_orig k ^ 2) ^ ((1 : ℝ) / (n : ℝ)) =
        (H_val : ℝ) * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg hH_pos.le n) (Finset.prod_nonneg fun k _ => sq_nonneg _),
        ← Real.rpow_natCast (H_val : ℝ) n, ← Real.rpow_mul hH_pos.le,
        mul_one_div_cancel hn_ne, Real.rpow_one, Finset.prod_pow,
        ← Real.rpow_natCast (∏ k : Fin n, u_orig k) 2, ← Real.rpow_mul hprod_u_pos.le]
      congr 2; push_cast; ring
    have hrhs : ((totalWQuartic u_orig) ^ n * ∏ k ∈ Finset.univ \ B, (q_orig k) ^ n) ^ ((1 : ℝ) / (n : ℝ)) =
        totalWQuartic u_orig * ∏ k ∈ Finset.univ \ B, q_orig k := by
      rw [Finset.prod_pow,
        Real.mul_rpow (pow_nonneg hW_pos.le n) (pow_nonneg hQ_out_pos.le n),
        ← Real.rpow_natCast (totalWQuartic u_orig) n, ← Real.rpow_mul hW_pos.le,
        ← Real.rpow_natCast (∏ k ∈ Finset.univ \ B, q_orig k) n, ← Real.rpow_mul hQ_out_pos.le,
        mul_one_div_cancel hn_ne, Real.rpow_one, Real.rpow_one]
    rwa [hlhs, hrhs] at h1
  -- Cauchy–Binet on `A_orig * diag(q_orig) * A_origᵀ` bounded by `Qmax * D_cell`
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
  let Qmax : ℝ := ∏ k ∈ B, q_orig k
  have hQmax_eq : Qmax = ∏ i : Fin r, q ⟨i.1, by omega⟩ := by
    dsimp only [Qmax, B]
    rw [Finset.prod_image (fun _ _ _ _ h => σ.injective h)]
    symm
    refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hQmax : ∀ I : Finset (Fin n), I.card = r → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    rw [hQmax_eq]
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin r, q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1)
          simp)
    rw [hprod_I]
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
  have hq_prod_split : (∏ k : Fin n, q_orig k) = Qmax * ∏ k ∈ Finset.univ \ B, q_orig k := by
    have hsplit : (Finset.univ : Finset (Fin n)) = B ∪ (Finset.univ \ B) := by ext x; simp
    conv_lhs => rw [hsplit]
    exact Finset.prod_union Finset.disjoint_sdiff
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun k _ => hq_orig_pos k
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hmain : (H_val : ℝ) * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) := by
    have hW_eq_sum : totalWQuartic u_orig = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := rfl
    calc (H_val : ℝ) * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWQuartic u_orig * ∏ k ∈ Finset.univ \ B, q_orig k := hrpow_le
      _ ≤ (totalWQuartic u_orig * ∏ k ∈ Finset.univ \ B, q_orig k) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) :=
          le_mul_of_one_le_right (mul_nonneg hW_pos.le hQ_out_pos.le) h1_le_QDt
      _ = D_cell * ((Qmax * ∏ k ∈ Finset.univ \ B, q_orig k) *
            totalWQuartic u_orig * ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hW_eq_sum]
  -- Finish covolume identity identically to `sectionBoundHoldsHkz3_of_main_bound`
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
        mul_div_cancel₀ _ hn_ne,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsub_nn : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le
  have hbound : 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) *
        ((H_val : ℝ) * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h2 : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * (D_cell * ((∏ k : Fin n, q_orig k) *
        (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
      have : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * (D_cell * ((∏ k : Fin n, q_orig k) *
          (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)) =
          ((4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * D_cell) * ((∏ k : Fin n, q_orig k) *
            (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hX_le hsub_nn
    exact hmul.trans h2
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

/-- Extended `H_W` certificate supporting all 4 standard `QuarticHWCert` variants PLUS
`LagrangeTailCut2` (`tailCutDirectW2`). -/
inductive QuarticHWCertIgnition where
  | std (c : QuarticHWCert)
  | tailCutDirectW2 (s kExp1 kExp2 : ℕ) (W_cut μ1 μ2 eCap1 eCap2 : ℚ)
      (certIn1 : LagrangeMinCert) (certOut1 : LagrangeMoutCert)
      (certIn2 : LagrangeMinCert) (certOut2 : LagrangeMoutCert)
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticHWCertIgnition` against optional `tailLeCtx`. -/
def QuarticHWCertIgnition.check (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) : QuarticHWCertIgnition → Bool
  | .std c => c.check n r W_lo W_hi H_val
  | .tailCutDirectW2 s kExp1 kExp2 W_cut μ1 μ2 eCap1 eCap2 ci1 co1 ci2 co2 =>
    match tailLeCtx with
    | none => false
    | some (s_le, w_le) =>
      decide (s_le = s ∧ w_le ≤ W_cut) &&
      checkTailCutDirectW2Q n r s kExp1 kExp2 W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2 ci1 co1 ci2 co2

/-- Per-rank `H_W` entry stored once per `W`-interval in `WIntervalChainIgnition.hwTable`. -/
structure QuarticHWEntryIgnition where
  r : ℕ
  H_val : ℚ
  hwCert : QuarticHWCertIgnition
  deriving DecidableEq, Repr

def QuarticHWEntryIgnition.ofStd (e : QuarticHWEntry) : QuarticHWEntryIgnition :=
  ⟨e.r, e.H_val, .std e.hwCert⟩

def QuarticHWEntryIgnition.check (n : ℕ) (W_lo W_hi : ℚ) (tailLeCtx : Option (ℕ × ℚ))
    (e : QuarticHWEntryIgnition) : Bool :=
  decide (1 ≤ e.r ∧ e.r ≤ n - 2 ∧ 0 < e.H_val) &&
  e.hwCert.check n e.r W_lo W_hi e.H_val tailLeCtx

/-- Optional `tailLe` validity predicate on normalized speeds `u`. -/
def TailLeValid {n : ℕ} (u : Fin n → ℝ) (k₀ : Fin n) : Option (ℕ × ℚ) → Prop
  | none => True
  | some (s, wc) => tailLe n s u k₀ (wc : ℝ)

/-- Optional `tailGe` validity predicate on normalized speeds `u`. -/
def TailGeValid {n : ℕ} (u : Fin n → ℝ) (k₀ : Fin n) : Option (ℕ × ℚ) → Prop
  | none => True
  | some (s, wc) => s ≤ n ∧ (0 : ℝ) ≤ (wc : ℝ) ∧ (wc : ℝ) ≤ 1 / 2 ∧ tailGe n s u k₀ (wc : ℝ)

theorem QuarticHWEntryIgnition.sectionBoundHoldsVor2D {n r m : ℕ}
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
    {W_lo W_hi X : ℚ} {D_cell : ℝ} {tailLeCtx : Option (ℕ × ℚ)} {e : QuarticHWEntryIgnition}
    (hr_eq : e.r = r)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hWhi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : TailLeValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (he_ok : e.check n W_lo W_hi tailLeCtx = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (e.H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  unfold QuarticHWEntryIgnition.check at he_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
  rcases he_ok with ⟨⟨hr1_e, hrn_e, hH_posQ⟩, hcert⟩
  cases hhw : e.hwCert with
  | std c =>
    rw [hhw] at hcert
    let eStd : QuarticHWEntry := ⟨e.r, e.H_val, c⟩
    have heStd_ok : eStd.check n W_lo W_hi = true := by
      unfold QuarticHWEntry.check
      simp only [eStd, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hr1_e, hrn_e, hH_posQ⟩, hcert⟩
    exact eStd.sectionBoundHoldsVor2D hn3 hr1 hmr v hv k₀ hmax z hdet bStar horth hgs
      ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z hr_eq hWlo hWhi heStd_ok hX_pos hD_nn hX_le hdetH_le
  | tailCutDirectW2 s kExp1 kExp2 W_cut μ1 μ2 eCap1 eCap2 ci1 co1 ci2 co2 =>
    rw [hhw] at hcert
    cases htl : tailLeCtx with
    | none => simp [QuarticHWCertIgnition.check, htl] at hcert
    | some sw =>
      rcases sw with ⟨s_le, w_le⟩
      simp only [QuarticHWCertIgnition.check, htl, Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨⟨hs_eq, hw_le⟩, htc_chk⟩
      rw [hr_eq] at htc_chk
      rw [htl] at htail
      have htail_cut : tailLe n s (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ (W_cut : ℝ) := by
        rcases htail with ⟨T, hTc, hkT, hTsum⟩
        exact ⟨T, hs_eq ▸ hTc, hkT, hTsum.trans (Rat.cast_le.mpr hw_le)⟩
      have hH_pos : (0 : ℝ) < (e.H_val : ℝ) := by exact_mod_cast hH_posQ
      have hcovol := covol_of_tailCutDirectW2 (by omega) hmr v hv k₀ hmax z hdet bStar horth hgs
        h hh_li hh_v hh_z hWlo hWhi htail_cut htc_chk hH_pos hD_nn hX_le hdetH_le
      have hb_pos := wNormSq_bStar_pos_of_projected_covol (by omega)
        (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun _ => speedWeightQuartic_pos _) (fun k => (v k : ℝ)) z hdet bStar horth hgs
      exact sectionBoundHoldsVor2D_of_covol (by omega) hmr v hv
        (fun i : Fin m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩))
        (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tVor htVor hX_pos (by linarith) hcovol

theorem QuarticHWEntryIgnition.sectionBoundHoldsHkz3 {n r m : ℕ}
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
    {W_lo W_hi X : ℚ} {D_cell : ℝ} {tailLeCtx : Option (ℕ × ℚ)} {e : QuarticHWEntryIgnition}
    (hr_eq : e.r = r)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hWhi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : TailLeValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (he_ok : e.check n W_lo W_hi tailLeCtx = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (e.H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsHkz3 v r m X tSum := by
  unfold QuarticHWEntryIgnition.check at he_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
  rcases he_ok with ⟨⟨hr1_e, hrn_e, hH_posQ⟩, hcert⟩
  cases hhw : e.hwCert with
  | std c =>
    rw [hhw] at hcert
    let eStd : QuarticHWEntry := ⟨e.r, e.H_val, c⟩
    have heStd_ok : eStd.check n W_lo W_hi = true := by
      unfold QuarticHWEntry.check
      simp only [eStd, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hr1_e, hrn_e, hH_posQ⟩, hcert⟩
    exact QuarticHWEntry.sectionBoundHoldsHkz3 hn3 hr1 hmr v hv k₀ hmax z hdet bStar horth hgs
      ht_kz ht_hkz3 tSum htSum h hh_li hh_v hh_z hr_eq hWlo hWhi heStd_ok hX_pos hD_nn hX_le hdetH_le
  | tailCutDirectW2 s kExp1 kExp2 W_cut μ1 μ2 eCap1 eCap2 ci1 co1 ci2 co2 =>
    rw [hhw] at hcert
    cases htl : tailLeCtx with
    | none => simp [QuarticHWCertIgnition.check, htl] at hcert
    | some sw =>
      rcases sw with ⟨s_le, w_le⟩
      simp only [QuarticHWCertIgnition.check, htl, Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨⟨hs_eq, hw_le⟩, htc_chk⟩
      rw [hr_eq] at htc_chk
      rw [htl] at htail
      have htail_cut : tailLe n s (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ (W_cut : ℝ) := by
        rcases htail with ⟨T, hTc, hkT, hTsum⟩
        exact ⟨T, hs_eq ▸ hTc, hkT, hTsum.trans (Rat.cast_le.mpr hw_le)⟩
      have hH_pos : (0 : ℝ) < (e.H_val : ℝ) := by exact_mod_cast hH_posQ
      have hcovol := covol_of_tailCutDirectW2 (by omega) hmr v hv k₀ hmax z hdet bStar horth hgs
        h hh_li hh_v hh_z hWlo hWhi htail_cut htc_chk hH_pos hD_nn hX_le hdetH_le
      have hb_pos := wNormSq_bStar_pos_of_projected_covol (by omega)
        (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun _ => speedWeightQuartic_pos _) (fun k => (v k : ℝ)) z hdet bStar horth hgs
      exact sectionBoundHoldsHkz3_of_covol (by omega) hmr v hv
        (fun i : Fin m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩))
        (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tSum htSum hX_pos (by linarith) hcovol

/-! ### §4.3  `wfFloor`-Aware Grid `R++` (Reusing `ColoopLambdaShift.checkColoopLambdaCellQ`) -/

/-- `wfFloor`-aware single-case `Coloop λ-Shift R++` checker (reuses `checkColoopLambdaCellQ`). -/
def checkColoopLambdaCaseWithFloorQ (M : MetricUpperQ) (n j s ρmin M_H : ℕ)
    (g r W_lo W_hi wfFloor : ℚ) (caseA : Bool) (cells : List ColoopWfCell) : Bool :=
  let kF := n - s
  let wfMin := if caseA then max (max M.w_max wfFloor) (W_lo - (s : ℚ) * M.w_max)
               else max (max 0 wfFloor) (W_lo - (s : ℚ) * M.w_max)
  let wfMax := if caseA then min ((kF : ℚ) * M.w_max) W_hi
               else min ((kF : ℚ) * M.w_max) (W_hi - M.w_max)
  checkCellsCoverQ wfMin wfMax cells &&
    cells.all (checkColoopLambdaCellQ M n j s ρmin M_H g r W_hi caseA)

/-- `wfFloor`-aware row checker for `Coloop λ-Shift R++` (`1 ≤ s < j`). -/
def checkColoopLambdaRowWithFloorQ (M : MetricUpperQ) (n j s ρmin M_H : ℕ)
    (g r W_lo W_hi wfFloor : ℚ) (cellsA cellsB : List ColoopWfCell) : Bool :=
  decide (1 ≤ s) && decide (s < j) && decide (j ≤ n - 2) &&
    decide (0 ≤ g) && decide (2 * g ≤ 1) && decide (0 ≤ r) && decide (0 < W_hi) &&
    decide (r ^ 2 * M.Q_max ≤ (1 / 2 - g) ^ 2) &&
    checkColoopLambdaCaseWithFloorQ M n j s ρmin M_H g r W_lo W_hi wfFloor true cellsA &&
    checkColoopLambdaCaseWithFloorQ M n j s ρmin M_H g r W_lo W_hi wfFloor false cellsB

theorem checkColoopLambdaRowWithFloorQ_sound {n j ρmin M_H : ℕ}
    {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    {g r W_lo W_hi wfFloor : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ wNormSq (fun i => q_fn (u i)) u)
    (hW_hi : wNormSq (fun i => q_fn (u i)) u ≤ (W_hi : ℝ))
    (hWF_floor : (wfFloor : ℝ) ≤ subsetWeight (fun i => q_fn (u i)) u (coloopSet V)ᶜ)
    {cellsA cellsB : List ColoopWfCell}
    (hchk : checkColoopLambdaRowWithFloorQ M n j (coloopSet V).card ρmin M_H g r W_lo W_hi wfFloor
      cellsA cellsB = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => q_fn (u i)
    let hq : ∀ i, 0 < q i := fun i => (hM.q_bounds (u i) (hu i).1 (hu i).2).1
    ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      (S = ∅ → lam = 0) ∧
      (∀ i ∈ S,
        (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ lam i) ≤ 1 / 2 - (g : ℝ)) ∧
      (∀ H : Finset (Fin n), H ⊆ Sᶜ → ρmin ≤ matroidRank V H →
        ∑ k ∈ H, (2 * (g : ℝ) +
          2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ lam k)) ≤
            (matroidRank V H : ℝ)) := by
  intro S q hq
  unfold checkColoopLambdaRowWithFloorQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS1, hSj⟩, hjn⟩, hg0⟩, hg2⟩, hr0⟩, hWhi_pos⟩, _⟩, hcaseA_chk⟩, hcaseB_chk⟩
  change 1 ≤ S.card at hS1
  have hS_ne_emp : S ≠ ∅ := by intro hemp; rw [hemp, Finset.card_empty] at hS1; omega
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
  · unfold checkColoopLambdaCaseWithFloorQ at hcaseA_chk
    simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hcaseA_chk
    rcases hcaseA_chk with ⟨hcov, hall⟩
    have hWF_ge_wmax : (M.w_max : ℝ) ≤ subsetWeight q u Sᶜ := by
      have h1 : coordWeight q u k₀ ≤ subsetWeight q u Sᶜ :=
        Finset.single_le_sum (fun i _ => coordWeight_nonneg hq u i) hk₀F
      have h2 : coordWeight q u k₀ = (M.w_max : ℝ) := by
        unfold coordWeight; dsimp [q]; rw [hk₀]; exact hM.w_one
      linarith
    have hWF_lo_min : ((max (max M.w_max wfFloor) (W_lo - (S.card : ℚ) * M.w_max) : ℚ) : ℝ) ≤
        subsetWeight q u Sᶜ := by
      rw [Rat.cast_max, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      exact max_le (max_le hWF_ge_wmax hWF_floor) hWF_ge_Wlo
    have hWF_hi_max : subsetWeight q u Sᶜ ≤ ((min ((n - S.card : ℕ) * M.w_max) W_hi : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
      refine le_min hWF_le_card ?_
      have hWS_nn : 0 ≤ subsetWeight q u S := subsetWeight_nonneg hq u S
      linarith
    rcases exists_cell_of_checkCellsCoverQ hcov hWF_lo_min hWF_hi_max with ⟨c, hc_mem, hc_lo, hc_hi⟩
    have hcs := checkColoopLambdaCellQ_sound hM hu hk₀ V huV hV_dim hS1 hSj hjn
      (iff_of_true hk₀F rfl) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi hW_hi (hall c hc_mem)
    exact ⟨(c.lam : ℝ), hcs.1, fun h => (hS_ne_emp h).elim, hcs.2.1, hcs.2.2⟩
  · unfold checkColoopLambdaCaseWithFloorQ at hcaseB_chk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hcaseB_chk
    rcases hcaseB_chk with ⟨hcov, hall⟩
    have hk₀S : k₀ ∈ S := Finset.notMem_compl.mp hk₀F
    have hWS_ge_wmax : (M.w_max : ℝ) ≤ subsetWeight q u S := by
      have h1 : coordWeight q u k₀ ≤ subsetWeight q u S :=
        Finset.single_le_sum (fun i _ => coordWeight_nonneg hq u i) hk₀S
      have h2 : coordWeight q u k₀ = (M.w_max : ℝ) := by
        unfold coordWeight; dsimp [q]; rw [hk₀]; exact hM.w_one
      linarith
    have hWF_lo_min : ((max (max 0 wfFloor) (W_lo - (S.card : ℚ) * M.w_max) : ℚ) : ℝ) ≤
        subsetWeight q u Sᶜ := by
      rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      exact max_le (max_le (subsetWeight_nonneg hq u Sᶜ) hWF_floor) hWF_ge_Wlo
    have hWF_hi_max : subsetWeight q u Sᶜ ≤
        ((min ((n - S.card : ℕ) * M.w_max) (W_hi - M.w_max) : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub]
      exact le_min hWF_le_card (by linarith)
    rcases exists_cell_of_checkCellsCoverQ hcov hWF_lo_min hWF_hi_max with ⟨c, hc_mem, hc_lo, hc_hi⟩
    have hcs := checkColoopLambdaCellQ_sound hM hu hk₀ V huV hV_dim hS1 hSj hjn
      (iff_of_false hk₀F Bool.false_ne_true) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi hW_hi (hall c hc_mem)
    exact ⟨(c.lam : ℝ), hcs.1, fun h => (hS_ne_emp h).elim, hcs.2.1, hcs.2.2⟩

/-- Support-capped, `wfFloor`-aware Grid `R++` level checker (ALWAYS checks `s = 0` plus
`1 ≤ s ≤ min (j - 1) sMax`!). -/
def checkRppColoopQuarticLevelBoundedFloorQ (n j sMax sCutMax M_H M : ℕ)
    (r W_lo W_hi wfCut : ℚ) (cert : ColoopQuarticLevelCert) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let sCap := min (j - 1) sMax
  decide (0 ≤ r ∧ 2 * r ^ 2 ≤ (1 / 2 - g) ^ 2 ∧ sCap ≤ cert.coloopRows.length) &&
  checkRppS0QuarticQ n j M_H M g r W_lo W_hi &&
  (List.range sCap).all fun idx =>
    let s := idx + 1
    let row := cert.coloopRows.getD idx ([], [])
    let wfFloor := if s ≤ sCutMax then wfCut else 0
    checkColoopLambdaRowWithFloorQ (quarticMetricUpperQ M) n j s 2 M_H g r W_lo W_hi wfFloor
      row.1 row.2

/-! ### §4.4  Fast 30-Tangent `wfFloor`-Aware Support-Capped `R++` (`use_tang = true`) -/

def checkQuarticTangentSpecN (spec : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, q, aNum, aDen, bNum, bDen) := spec
  decide (0 < p ∧ 0 < q ∧ 0 < aDen ∧ 0 < bNum ∧ 0 < bDen ∧
    (8 * q ^ 2 + 14 * p * q + 6 * p ^ 2) * aDen ≤ aNum * q * (8 * q + 7 * p) ∧
    (q + p) ^ 2 * q ^ 6 * bDen ≤ bNum * p ^ 7 * (8 * q + 7 * p))

/-- 30 exact rational tangent lines `q(u) ≤ A + B * w(u)` for `Mix(.50, 1/4)`. -/
def quarticTangentSpecs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 10, 201, 125, 5441, 2000),
  (33, 50, 3147, 2000, 4003, 1000),
  (37, 50, 657, 400, 3781, 2000),
  (31, 50, 1539, 1000, 12079, 2000),
  (39, 50, 1677, 1000, 2681, 2000),
  (17, 25, 3181, 2000, 6581, 2000),
  (18, 25, 3251, 2000, 1131, 500),
  (16, 25, 389, 250, 9801, 2000),
  (19, 25, 83, 50, 397, 250),
  (4, 5, 3389, 2000, 142, 125),
  (3, 5, 3043, 2000, 937, 125),
  (41, 50, 3423, 2000, 387, 400),
  (21, 25, 1729, 1000, 827, 1000),
  (43, 50, 873, 500, 1419, 2000),
  (22, 25, 3527, 2000, 611, 1000),
  (9, 10, 3561, 2000, 66, 125),
  (93, 100, 3613, 2000, 427, 1000),
  (24, 25, 733, 400, 139, 400),
  (1, 1, 1867, 1000, 267, 1000),
  (14, 25, 1487, 1000, 23643, 2000),
  (13, 25, 581, 400, 19307, 1000),
  (12, 25, 567, 400, 1643, 50),
  (21, 50, 2731, 2000, 1999, 25),
  (9, 25, 2627, 2000, 5609, 25),
  (3, 10, 2523, 2000, 766, 1),
  (6, 25, 2419, 2000, 3464, 1),
  (9, 50, 463, 400, 24561, 1),
  (3, 25, 221, 200, 396019, 1),
  (3, 50, 421, 400, 47669532, 1),
  (1, 50, 407, 400, 99854115480, 1)
]

def quarticTangents : List (ℚ × ℚ) :=
  quarticTangentSpecs.map fun (_, _, aN, aD, bN, bD) => ((aN : ℚ) / (aD : ℚ), (bN : ℚ) / (bD : ℚ))

theorem quarticTangentSpecs_ok :
    quarticTangentSpecs.all checkQuarticTangentSpecN = true := by
  decide +kernel

theorem speedWeightQuartic_le_tangent_ab {ab : ℚ × ℚ} (hab : ab ∈ quarticTangents)
    {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ (ab.1 : ℝ) ∧ 0 < (ab.2 : ℝ) ∧
    speedWeightQuartic x ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic x := by
  rcases List.mem_map.mp hab with ⟨⟨p, q, aN, aD, bN, bD⟩, hs_mem, rfl⟩
  have hchk := (List.all_eq_true.mp quarticTangentSpecs_ok) (p, q, aN, aD, bN, bD) hs_mem
  unfold checkQuarticTangentSpecN at hchk
  rcases decide_eq_true_eq.mp hchk with ⟨hp, hq, haD, hbN, hbD, ha_ineq, hb_ineq⟩
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have haDR : (0 : ℝ) < (aD : ℝ) := Nat.cast_pos.mpr haD
  have hbNR : (0 : ℝ) < (bN : ℝ) := Nat.cast_pos.mpr hbN
  have hbDR : (0 : ℝ) < (bD : ℝ) := Nat.cast_pos.mpr hbD
  refine ⟨by push_cast; positivity, by push_cast; positivity, ?_⟩
  set t0 : ℝ := (p : ℝ) / (q : ℝ)
  have ht0_pos : 0 < t0 := div_pos hpR hqR
  have htan := speedWeightQuarticT_le_tangent ht0_pos (qdrtPos_nonneg x)
  rw [← speedWeightQuartic_eq_T_qdrt x, ← rppWQuartic_eq_rppWQuarticT hx0] at htan
  have hrew : speedWeightQuarticT t0 + qOfWQuarticSlope t0 * (rppWQuartic x - rppWQuarticT t0) =
      (8 + 14 * t0 + 6 * t0 ^ 2) / (8 + 7 * t0) +
        ((1 + t0) ^ 2 / (t0 ^ 7 * (8 + 7 * t0))) * rppWQuartic x := by
    unfold qOfWQuarticSlope rppWQuarticTDeriv rppWQuarticT speedWeightQuarticT
    have h1t : 1 + t0 ≠ 0 := by linarith
    have h87 : 8 + 7 * t0 ≠ 0 := by linarith
    field_simp [ht0_pos.ne', h1t, h87]; ring
  rw [hrew] at htan
  have ha_leR : (8 + 14 * t0 + 6 * t0 ^ 2) / (8 + 7 * t0) ≤ (aN : ℝ) / (aD : ℝ) := by
    have hcast : ((8 * q ^ 2 + 14 * p * q + 6 * p ^ 2) * aD : ℝ) ≤
        ((aN * q * (8 * q + 7 * p) : ℕ) : ℝ) := by exact_mod_cast ha_ineq
    push_cast at hcast
    dsimp [t0]
    rw [div_le_div_iff₀ (by positivity) haDR]
    have hmul : (8 + 14 * ((p : ℝ) / (q : ℝ)) + 6 * ((p : ℝ) / (q : ℝ)) ^ 2) * (aD : ℝ) * (q : ℝ) ^ 2 =
        (8 * (q : ℝ) ^ 2 + 14 * (p : ℝ) * (q : ℝ) + 6 * (p : ℝ) ^ 2) * (aD : ℝ) := by
      field_simp [hqR.ne']
    have hmul2 : (aN : ℝ) * (8 + 7 * ((p : ℝ) / (q : ℝ))) * (q : ℝ) ^ 2 =
        (aN : ℝ) * (q : ℝ) * (8 * (q : ℝ) + 7 * (p : ℝ)) := by
      field_simp [hqR.ne']
    nlinarith [sq_pos_of_pos hqR]
  have hb_leR : (1 + t0) ^ 2 / (t0 ^ 7 * (8 + 7 * t0)) ≤ (bN : ℝ) / (bD : ℝ) := by
    have hcast : (((q + p) ^ 2 * q ^ 6 * bD : ℕ) : ℝ) ≤
        ((bN * p ^ 7 * (8 * q + 7 * p) : ℕ) : ℝ) := by exact_mod_cast hb_ineq
    push_cast at hcast
    dsimp [t0]
    rw [div_le_div_iff₀ (by positivity) hbDR]
    have hmul1 : (1 + (p : ℝ) / (q : ℝ)) ^ 2 * (bD : ℝ) * (q : ℝ) ^ 8 =
        ((q : ℝ) + (p : ℝ)) ^ 2 * (q : ℝ) ^ 6 * (bD : ℝ) := by
      field_simp [hqR.ne']
    have hmul2 : (bN : ℝ) * (((p : ℝ) / (q : ℝ)) ^ 7 * (8 + 7 * ((p : ℝ) / (q : ℝ)))) * (q : ℝ) ^ 8 =
        (bN : ℝ) * (p : ℝ) ^ 7 * (8 * (q : ℝ) + 7 * (p : ℝ)) := by
      field_simp [hqR.ne']
    nlinarith [pow_pos hqR 8]
  have hw_nn : 0 ≤ rppWQuartic x := rppWQuartic_nonneg x
  push_cast
  exact htan.trans (add_le_add ha_leR (mul_le_mul_of_nonneg_right hb_leR hw_nn))

def checkQuadLeQ (r2_4 α B ρ c lo hi rhsSq : ℚ) : Bool :=
  let vLo := (α + B * lo) * (ρ - c * lo)
  let vHi := (α + B * hi) * (ρ - c * hi)
  if !(decide (r2_4 * vLo ≤ rhsSq) && decide (r2_4 * vHi ≤ rhsSq)) then false
  else if decide (c ≤ 0) || decide (B ≤ 0) then true
  else
    let num := B * ρ - α * c
    let den := 2 * B * c
    if decide (lo * den < num) && decide (num < hi * den) then
      let s := α * c + B * ρ
      decide (r2_4 * s * s ≤ 4 * B * c * rhsSq)
    else true

private theorem quad_le_of_checkQuadLeQ {r2_4 α B ρ c lo hi rhsSq : ℚ}
    (hchk : checkQuadLeQ r2_4 α B ρ c lo hi rhsSq = true)
    (hr2 : 0 ≤ (r2_4 : ℝ)) (hB : 0 < (B : ℝ)) (hc : 0 ≤ (c : ℝ))
    {w : ℝ} (hlo : (lo : ℝ) ≤ w) (hhi : w ≤ (hi : ℝ)) :
    (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w)) ≤ (rhsSq : ℝ) := by
  unfold checkQuadLeQ at hchk
  dsimp only at hchk
  have h1t : (decide (r2_4 * ((α + B * lo) * (ρ - c * lo)) ≤ rhsSq) &&
      decide (r2_4 * ((α + B * hi) * (ρ - c * hi)) ≤ rhsSq)) = true := by
    by_contra h1
    have h1f := Bool.eq_false_iff.mpr h1
    rw [h1f] at hchk; simp at hchk
  have hvLo_hi : (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) ∧
      (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) ≤ (rhsSq : ℝ) := by
    have h1 := h1t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  rw [h1t] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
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
    rw [hcond] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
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
        have h1 : (lo : ℝ) * (2 * (B : ℝ) * (c : ℝ)) < (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) :=
          (lt_div_iff₀ h2Bc).mp hmid.1
        have h2 : (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) < (hi : ℝ) * (2 * (B : ℝ) * (c : ℝ)) :=
          (div_lt_iff₀ h2Bc).mp hmid.2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [hmidQ] at hchk
      simp only [↓reduceIte, decide_eq_true_eq] at hchk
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

def checkTangQuadPairQ (hasK0 : Bool) (k : ℕ) (r ρ c lo hi rhsSq : ℚ) : Bool :=
  if decide (hi < lo) then true
  else
    let r2_4 := 4 * r * r
    let hMax := if decide (ρ - c * lo ≤ 0) then 0 else ρ - c * lo
    if decide (r2_4 * ((2 * k : ℕ) : ℚ) * hMax ≤ rhsSq) then true
    else if hasK0 && decide (k = 1) then
      decide (r2_4 * (2 * hMax) ≤ rhsSq)
    else
      quarticTangents.any fun ab =>
        let α := if hasK0 then 2 + ((k - 1 : ℕ) : ℚ) * ab.1 - ab.2 / 2 else (k : ℚ) * ab.1
        checkQuadLeQ r2_4 α ab.2 ρ c lo hi rhsSq

private theorem checkTangQuadPairQ_sound {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r ρ c lo hi rhsSq : ℚ} (hc : 0 ≤ c) (hrhs : 0 ≤ rhsSq)
    (hlo : (lo : ℝ) ≤ ∑ i ∈ A, rppWQuartic (u i))
    (hhi : ∑ i ∈ A, rppWQuartic (u i) ≤ (hi : ℝ))
    (hchk : checkTangQuadPairQ hasK0 A.card r ρ c lo hi rhsSq = true) :
    4 * (r : ℝ) ^ 2 * ((∑ i ∈ A, speedWeightQuartic (u i)) *
      ((ρ : ℝ) - (c : ℝ) * ∑ i ∈ A, rppWQuartic (u i))) ≤ (rhsSq : ℝ) := by
  have hc_nn : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hrhs_nn : 0 ≤ (rhsSq : ℝ) := by exact_mod_cast hrhs
  have hlo_le_hi : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have hnot_lt : ¬(hi < lo) := not_lt.mpr hlo_le_hi
  unfold checkTangQuadPairQ at hchk
  simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set W_G : ℝ := ∑ i ∈ A, rppWQuartic (u i)
  set Q_G : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_G ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_G ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => speedWeightQuartic_le_qMax (hu i).2
    simpa [mul_comm] using h1
  by_cases hHneg : (ρ : ℝ) - (c : ℝ) * W_G ≤ 0
  · have hQ_nn : 0 ≤ Q_G := Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hQ_nn hHneg)).trans hrhs_nn
  · push Not at hHneg
    have hH_le_lo : (ρ : ℝ) - (c : ℝ) * W_G ≤ (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := by nlinarith
    have hHlo_pos : 0 < (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := lt_of_lt_of_le hHneg hH_le_lo
    have hHlo_not_le : ¬(ρ - c * lo ≤ 0) := fun h =>
      not_lt_of_ge (show (ρ : ℝ) - (c : ℝ) * (lo : ℝ) ≤ 0 by exact_mod_cast h) hHlo_pos
    simp only [hHlo_not_le, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * (ρ - c * lo) ≤ rhsSq) = true
    · simp only [decide_eq_true_eq] at h2k
      have h2kR : 4 * (r : ℝ) ^ 2 * ((2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
        have h2k' : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) ≤ (rhsSq : ℝ) := by
          exact_mod_cast h2k
        push_cast at h2k'; linarith [sq (r : ℝ)]
      have h1 : Q_G * ((ρ : ℝ) - (c : ℝ) * W_G) ≤ (2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) :=
        mul_le_mul hQ_le_2k hH_le_lo hHneg.le (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2kR
    · have h2kf := Bool.eq_false_iff.mpr h2k
      rw [h2kf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : hasK0 = true ∧ A.card = 1
      · rcases hk1 with ⟨rfl, hcard1⟩
        simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
        have h1 : 4 * (r : ℝ) ^ 2 * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
          have h1' : 4 * (r : ℝ) * (r : ℝ) * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
            exact_mod_cast hchk
          linarith [sq (r : ℝ)]
        have hQ_eq : Q_G = 2 := by
          have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
          have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          dsimp [Q_G]; rw [← heq]; simp [hk₀, speedWeightQuartic_one]
        rw [hQ_eq]; nlinarith [sq_nonneg (r : ℝ)]
      · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
        rw [hcond] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hquad⟩
        have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
        set αQ : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 - ab.2 / 2 else (A.card : ℚ) * ab.1
        have hQ_le : Q_G ≤ (αQ : ℝ) + (ab.2 : ℝ) * W_G := by
          cases hasK0 with
          | false =>
            have hsum : Q_G ≤ ∑ i ∈ A, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
              Finset.sum_le_sum fun i _ => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
            simpa [αQ, W_G] using hsum
          | true =>
            have hk0G := hK0 rfl
            have hGe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0G
            have hq0 : speedWeightQuartic (u k₀) = 2 := by rw [hk₀]; exact speedWeightQuartic_one
            have hw0 : rppWQuartic (u k₀) = 1 / 2 := by rw [hk₀]; exact rppWQuartic_one
            have hsumQ : Q_G = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0G; linarith
            have hsumW : W_G = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0G; linarith
            have hsum_er : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
                ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have h1 := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hGe] at h1
              exact h1
            have hα : (αQ : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) - (ab.2 : ℝ) / 2 := by
              dsimp [αQ]; push_cast; ring
            rw [hα]; nlinarith
        have hr_eq : ((4 * r * r : ℚ) : ℝ) = 4 * (r : ℝ) ^ 2 := by push_cast; ring
        have hstep1 : 4 * (r : ℝ) ^ 2 * (Q_G * ((ρ : ℝ) - (c : ℝ) * W_G)) ≤
            ((4 * r * r : ℚ) : ℝ) * (((αQ : ℝ) + (ab.2 : ℝ) * W_G) * ((ρ : ℝ) - (c : ℝ) * W_G)) := by
          rw [hr_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le hHneg.le) (by positivity)
        have hr2_nn : 0 ≤ ((4 * r * r : ℚ) : ℝ) := by rw [hr_eq]; positivity
        exact hstep1.trans (quad_le_of_checkQuadLeQ hquad hr2_nn hB_pos hc_nn hlo hhi)

def checkTangEdgeQ (hasK0 : Bool) (k : ℕ) (r wHi hUp rhsSq : ℚ) : Bool :=
  if decide (k = 0) then true
  else
    let r2_4 := 4 * r * r
    if decide (r2_4 * ((2 * k : ℕ) : ℚ) * hUp ≤ rhsSq) then true
    else if hasK0 && decide (k = 1) then
      decide (r2_4 * 2 * hUp ≤ rhsSq)
    else
      let wRem : ℚ := if decide (wHi ≤ 1 / 2) then 0 else wHi - 1 / 2
      quarticTangents.any fun ab =>
        let qUp := if hasK0 then 2 + ((k - 1 : ℕ) : ℚ) * ab.1 + ab.2 * wRem
                   else (k : ℚ) * ab.1 + ab.2 * wHi
        decide (r2_4 * qUp * hUp ≤ rhsSq)

private theorem checkTangEdgeQ_sound {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} (hA : A.Nonempty) {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r wHi hUp rhsSq : ℚ} (hhUp : 0 ≤ hUp)
    (hwHi : ∑ i ∈ A, rppWQuartic (u i) ≤ (wHi : ℝ))
    (hchk : checkTangEdgeQ hasK0 A.card r wHi hUp rhsSq = true) :
    4 * (r : ℝ) ^ 2 * (∑ i ∈ A, speedWeightQuartic (u i)) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
  have hh_nn : 0 ≤ (hUp : ℝ) := by exact_mod_cast hhUp
  have hk0c : A.card ≠ 0 := hA.card_pos.ne'
  unfold checkTangEdgeQ at hchk
  simp only [hk0c, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set Q_F : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_F ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_F ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => speedWeightQuartic_le_qMax (hu i).2
    simpa [mul_comm] using h1
  by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * hUp ≤ rhsSq) = true
  · simp only [decide_eq_true_eq] at h2k
    have h2kR : 4 * (r : ℝ) ^ 2 * (2 * (A.card : ℝ)) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
      have h1 : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast h2k
      push_cast at h1; linarith [sq (r : ℝ)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le_2k (by positivity)) hh_nn).trans h2kR
  · have h2kf := Bool.eq_false_iff.mpr h2k
    rw [h2kf] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hk1 : hasK0 = true ∧ A.card = 1
    · rcases hk1 with ⟨rfl, hcard1⟩
      simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
      have h1 : 4 * (r : ℝ) ^ 2 * 2 * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
        have h1' : 4 * (r : ℝ) * (r : ℝ) * 2 * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast hchk
        linarith [sq (r : ℝ)]
      have hQ_eq : Q_F = 2 := by
        have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
        have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
        dsimp [Q_F]; rw [← heq]; simp [hk₀, speedWeightQuartic_one]
      rw [hQ_eq]; exact h1
    · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
      rw [hcond] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hle⟩
      simp only [decide_eq_true_eq] at hle
      have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
      have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
      set wRem : ℚ := if wHi ≤ 1 / 2 then 0 else wHi - 1 / 2
      set qUp : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 + ab.2 * wRem
                     else (A.card : ℚ) * ab.1 + ab.2 * wHi
      have hleR : 4 * (r : ℝ) ^ 2 * (qUp : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
        have h1 : 4 * (r : ℝ) * (r : ℝ) * (qUp : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast hle
        linarith [sq (r : ℝ)]
      have hQ_le : Q_F ≤ (qUp : ℝ) := by
        cases hasK0 with
        | false =>
          have h1 : Q_F ≤ (A.card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A, rppWQuartic (u i) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ A) => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
            exact this
          have hq_eq : (qUp : ℝ) = (A.card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wHi : ℝ) := by dsimp [qUp]; push_cast; ring
          rw [hq_eq]; nlinarith
        | true =>
          have hk0F := hK0 rfl
          have hFe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0F
          have hq0 : speedWeightQuartic (u k₀) = 2 := by rw [hk₀]; exact speedWeightQuartic_one
          have hw0 : rppWQuartic (u k₀) = 1 / 2 := by rw [hk₀]; exact rppWQuartic_one
          have hsumQ : Q_F = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
            have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0F; linarith
          have hsumW : ∑ i ∈ A, rppWQuartic (u i) = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
            have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0F; linarith
          have hWer_le : ∑ i ∈ A.erase k₀, rppWQuartic (u i) ≤ (wRem : ℝ) := by
            dsimp [wRem]; split_ifs with h
            · have hwHi_le : (wHi : ℝ) ≤ (1 : ℝ) / 2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h
              push_cast; linarith
            · push_cast; linarith
          have h1 : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
              ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hFe] at this
            exact this
          have hq_eq : (qUp : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wRem : ℝ) := by
            dsimp [qUp]; push_cast; ring
          rw [hq_eq]; nlinarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by positivity)) hh_nn).trans hleR

private theorem margin_sum_le_of_prod_sq_ign {n : ℕ} {A : Finset (Fin n)}
    {q h : Fin n → ℝ} (hq : ∀ i ∈ A, 0 ≤ q i) (hh : ∀ i ∈ A, 0 ≤ h i)
    {g r ρ : ℝ} (hr : 0 ≤ r) (hdiff : 0 ≤ ρ - 2 * (A.card : ℝ) * g)
    (hsq : 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2) :
    ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) ≤ ρ := by
  have hCS : (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ A, q i) * (∑ i ∈ A, h i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
    have hL : ∑ i ∈ A, Real.sqrt (q i) * Real.sqrt (h i) = ∑ i ∈ A, Real.sqrt (q i * h i) :=
      Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hq i hi) (h i)).symm
    have hR1 : ∑ i ∈ A, Real.sqrt (q i) ^ 2 = ∑ i ∈ A, q i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
    have hR2 : ∑ i ∈ A, Real.sqrt (h i) ^ 2 = ∑ i ∈ A, h i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
    rw [hL, hR1, hR2] at h1; exact h1
  have h2r_sq : (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := by
    calc (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2
        = 4 * r ^ 2 * (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := hsq
  have h2r_nn : 0 ≤ 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2r_le : 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) ≤ ρ - 2 * (A.card : ℝ) * g := by nlinarith
  have hsum_eq : ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) =
      2 * (A.card : ℝ) * g + 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith

def checkRppS0TangQ (n j : ℕ) (g r W_lo W_hi : ℚ) : Bool :=
  let okBasic := decide (0 ≤ g ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi)
  let okFull :=
    decide (2 * (n : ℚ) * g ≤ ((j + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ true n r W_hi (j : ℚ) ((((j + 1 : ℕ) : ℚ) - 2 * (n : ℚ) * g) ^ 2)
  let okInter :=
    (List.range (j + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (n - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          let wgMin := max 0 (W_lo - ((n - k : ℕ) : ℚ) / 2)
          let wgMax := min ((k : ℚ) / 2) W_hi
          if wgMax < wgMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            let c := 1 / W_hi
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            checkTangQuadPairQ false k r (ρ : ℚ) c wgMin (min wgMax (W_hi - 1 / 2)) rhsSq &&
            checkTangQuadPairQ true k r (ρ : ℚ) c (max wgMin (1 / 2)) wgMax rhsSq
        else true
  okBasic && okFull && okInter

theorem checkRppS0TangQ_sound {n j : ℕ} {g r W_lo W_hi : ℚ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS_emp : coloopSet V = ∅)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hchk : checkRppS0TangQ n j g r W_lo W_hi = true) :
    ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
      ∑ k ∈ G, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
          leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
            (fun _ => speedWeightQuartic_pos _)
            (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ) := by
  unfold checkRppS0TangQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hg0, hr0, hWlo_pos, hWlo_hi⟩, ⟨hfull_g, hfull_edge⟩⟩, hinter⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq_pos : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
  have hv_ne0 : (fun i : Fin n => (v i : ℝ)) ≠ 0 := fun h =>
    (Nat.cast_pos.mpr (hv k₀)).ne' (congrFun h k₀)
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by exact_mod_cast hWlo_pos) hW_lo
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hsum_all_lev : ∑ k : Fin n, leverageScore q hq_pos L k = (j : ℝ) := by
    have h := sum_leverageScore_projOff_eq q hq_pos V hvV hv_ne0
    rw [hV_dim] at h; push_cast at h; linarith
  intro G hG2
  have hG_rk_le : matroidRank V G ≤ j + 1 := by
    rw [← hV_dim]; exact Submodule.finrank_map_le (restrictToF G) V
  by_cases hfull : matroidRank V G = j + 1
  · have hq_le_all : ∑ k ∈ G, q k ≤ ∑ k : Fin n, q k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun k _ _ => (hq_pos k).le
    have hh_le_j : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (j : ℝ) := by
      rw [← hsum_all_lev]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun k _ _ => leverageScore_nonneg q hq_pos L k
    have hcard_le : (G.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
    have hg0R : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hfull_gR : 2 * (n : ℝ) * (g : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull_g
    have hG_eq : (matroidRank V G : ℝ) = ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull
    have h2g : 2 * (G.card : ℝ) * (g : ℝ) ≤ 2 * (n : ℝ) * (g : ℝ) := by nlinarith
    have hdiff : 0 ≤ (matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by linarith
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    have hedge := checkTangEdgeQ_sound hu hk₀ huniv_ne (fun _ => Finset.mem_univ k₀)
      (Nat.cast_nonneg j) (by simpa [totalWQuartic] using hW_hi)
      (by simpa [Finset.card_univ, Fintype.card_fin] using hfull_edge)
    have hsq_mono : (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by nlinarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k : Fin n, q k) * (j : ℝ) :=
        mul_le_mul hq_le_all hh_le_j (Finset.sum_nonneg fun k _ => leverageScore_nonneg q hq_pos L k)
          (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k : Fin n, q k) * (j : ℝ)) ≤
          (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge ⊢; linarith
      exact h2.trans (h3.trans hsq_mono)
    exact margin_sum_le_of_prod_sq_ign (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le
  · set ρ : ℕ := matroidRank V G
    have hρ_lt : ρ < j + 1 := lt_of_le_of_ne hG_rk_le hfull
    have hG_ne : G.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ρ = 0 := by dsimp [ρ]; rw [hempty, matroidRank_empty]
      omega
    have hS_card0 : (coloopSet V).card = 0 := by rw [hS_emp]; rfl
    have hG_sub_compl : G ⊆ (coloopSet V)ᶜ := by rw [hS_emp, Finset.compl_empty]; exact Finset.subset_univ G
    have ht7 := subspace_proper_flat_card_le V hV_dim hS_card0.symm (Nat.zero_le j) hG_sub_compl rfl (by omega)
    have hdr_lt : ρ - 2 < j + 1 - 2 := by omega
    have hdk_lt : G.card - 1 < min (n - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
      have hpos := hG_ne.card_pos; omega
    have hpair := hinter (ρ - 2) hdr_lt (G.card - 1) hdk_lt
    have hρ_eq : 2 + (ρ - 2) = ρ := by omega
    have hk_eq : G.card - 1 + 1 = G.card := Nat.sub_add_cancel hG_ne.card_pos
    have hcond : G.card + j + 2 ≤ n + ρ := by omega
    rw [hρ_eq, hk_eq] at hpair
    simp only [hcond, ↓reduceIte] at hpair
    set WG : ℝ := ∑ i ∈ G, rppWQuartic (u i)
    set wgMin : ℚ := max 0 (W_lo - ((n - G.card : ℕ) : ℚ) / 2)
    set wgMax : ℚ := min ((G.card : ℚ) / 2) W_hi
    have hWG_nn : 0 ≤ WG := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hWG_ge_min : (wgMin : ℝ) ≤ WG := by
      dsimp [wgMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
      refine max_le hWG_nn ?_
      have hcompl_card : Gᶜ.card = n - G.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gᶜ, rppWQuartic (u i) ≤ ((n - G.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Gᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - G.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : WG + ∑ i ∈ Gᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl G (fun i => rppWQuartic (u i))
      push_cast; linarith
    have hWG_le_max : WG ≤ (wgMax : ℝ) := by
      dsimp [wgMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      calc WG ≤ ∑ _i ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (G.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        _ = (G.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
    have hmin_le_max : wgMin ≤ wgMax := by exact_mod_cast (hWG_ge_min.trans hWG_le_max)
    have hnot_lt : ¬ wgMax < wgMin := not_lt.mpr hmin_le_max
    change (if wgMax < wgMin then true else _) = true at hpair
    simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
    rcases hpair with ⟨⟨hg_q, hchk_noK0⟩, hchk_hasK0⟩
    have hh_sub : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG := by
      have h1 := sum_leverageScore_projOff_subset_le q hq_pos V hvV hv_ne0 G
      have hscale : (∑ k ∈ G, (v k : ℝ) ^ 2 / q k) / (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
          WG / totalWQuartic u := by
        have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
          ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
        have hws := weightShare_smul q hMv_pos.ne' u G
        rw [← hv_eq] at hws
        simpa [WG, totalWQuartic, rppWQuartic] using hws
      rw [hscale] at h1
      have hdiv_le : ((1 / W_hi : ℚ) : ℝ) * WG ≤ WG / totalWQuartic u := by
        push_cast; rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hWG_nn hW_pos hW_hi
      exact h1.trans (by dsimp only [ρ, matroidRank]; linarith)
    have hdiff : 0 ≤ (ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by
      have h : 2 * (G.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
      linarith
    have hc_nn : (0 : ℚ) ≤ 1 / W_hi := div_nonneg zero_le_one hWhi_pos.le
    have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 := sq_nonneg _
    have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ G, q i) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have hcast_rhs : ((((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
          ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
      rw [← hcast_rhs]
      by_cases hk0G : k₀ ∈ G
      · have hWG_ge_half : ((max wgMin (1 / 2) : ℚ) : ℝ) ≤ WG := by
          rw [Rat.cast_max]; refine max_le hWG_ge_min ?_
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
          rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
        simpa [q, WG] using checkTangQuadPairQ_sound hu hk₀ (fun _ => hk0G) hc_nn hrhs_nn
          hWG_ge_half hWG_le_max hchk_hasK0
      · have hWG_le_sub : WG ≤ ((min wgMax (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min hWG_le_max ?_
          have hsub : insert k₀ G ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          rw [Finset.sum_insert hk0G, hk₀, rppWQuartic_one] at hle
          have hW_hi' : ∑ i : Fin n, rppWQuartic (u i) ≤ (W_hi : ℝ) := hW_hi
          push_cast; linarith
        simpa [q, WG] using checkTangQuadPairQ_sound hu hk₀ (fun h => by cases h) hc_nn hrhs_nn
          hWG_ge_min hWG_le_sub hchk_noK0
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k ∈ G, q k) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG) :=
        mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
    exact margin_sum_le_of_prod_sq_ign (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le

def checkColoopLambdaTangCellQ (n j s : ℕ) (g r W_hi : ℚ) (caseA : Bool) (cell : ColoopWfCell) : Bool :=
  let kF := n - s
  let wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
  let alpha : ℚ := coloopAlphaQ cell.lam cell.wfLo W_hi
  let okColoop : Bool :=
    if !caseA then
      decide (r ^ 2 * 2 ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * 2 * (1 + (1 / 2) * alpha) ≤ (1 / 2 - g) ^ 2)
    else
      quarticTangents.any fun (A, B) =>
        let qCap := min 2 (A + B * wCap)
        decide (r ^ 2 * qCap ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * qCap * (1 + wCap * alpha) ≤ (1 / 2 - g) ^ 2)
  let hF : ℚ := ((j - s : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
  let okEdge : Bool :=
    decide (2 * (kF : ℚ) * g ≤ ((j - s + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ caseA kF r cell.wfHi hF ((((j - s + 1 : ℕ) : ℚ) - 2 * (kF : ℚ) * g) ^ 2)
  let cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
  let okInter : Bool :=
    (List.range (j - s + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (kF - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          let whMin := max 0 (cell.wfLo - ((kF - k : ℕ) : ℚ) / 2)
          let whMax := min ((k : ℚ) / 2) cell.wfHi
          if whMax < whMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            if !caseA then
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin whMax rhsSq
            else
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin (min whMax (cell.wfHi - 1 / 2)) rhsSq &&
              checkTangQuadPairQ true k r (ρ : ℚ) cSlope (max whMin (1 / 2)) whMax rhsSq
        else true
  decide (0 ≤ cell.wfLo ∧ cell.wfLo ≤ cell.wfHi ∧ 0 < cell.wfHi ∧
    0 ≤ cell.lam ∧ cell.lam ≤ 1 ∧ (cell.lam = 0 ∨ 0 < cell.wfLo)) &&
  okColoop && okEdge && okInter

def checkColoopLambdaTangRowQ (n j s : ℕ) (g r W_lo W_hi wfFloor : ℚ)
    (cellsA cellsB : List ColoopWfCell) : Bool :=
  let kF := n - s
  let wfMinA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxA := min ((kF : ℚ) / 2) W_hi
  let wfMinB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxB := min ((kF : ℚ) / 2) (W_hi - 1 / 2)
  decide (1 ≤ s ∧ s < j ∧ j ≤ n - 2 ∧ 0 ≤ g ∧ 2 * g ≤ 1 ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi) &&
  checkCellsCoverQ wfMinA wfMaxA cellsA &&
  cellsA.all (checkColoopLambdaTangCellQ n j s g r W_hi true) &&
  checkCellsCoverQ wfMinB wfMaxB cellsB &&
  cellsB.all (checkColoopLambdaTangCellQ n j s g r W_hi false)

theorem checkColoopLambdaTangCellQ_sound {n j : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS1 : 1 ≤ (coloopSet V).card) (hSj : (coloopSet V).card < j) (hjn : j ≤ n - 2)
    {caseA : Bool} (hcaseA : (k₀ ∈ (coloopSet V)ᶜ) ↔ caseA = true)
    {g r W_hi : ℚ} (hg0 : 0 ≤ g) (hg2 : 2 * g ≤ 1) (hr0 : 0 ≤ r) (hWhi_pos : 0 < W_hi)
    {cell : ColoopWfCell}
    (hWF_lo : (cell.wfLo : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ)
    (hWF_hi : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ (cell.wfHi : ℝ))
    (hW_hi : wNormSq (fun i => speedWeightQuartic (u i)) u ≤ (W_hi : ℝ))
    (hchk : checkColoopLambdaTangCellQ n j (coloopSet V).card g r W_hi caseA cell = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    ((0 : ℝ) ≤ (cell.lam : ℝ) ∧ (cell.lam : ℝ) ≤ 1) ∧
    (∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ)) ∧
    (∀ H : Finset (Fin n), H ⊆ Sᶜ → 2 ≤ matroidRank V H →
      ∑ k ∈ H, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          (matroidRank V H : ℝ)) := by
  intro S q hq
  change 1 ≤ S.card at hS1
  change S.card < j at hSj
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF_ne : Sᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hu_pos : ∀ i, 0 < u i := fun i => (hu i).1
  have hWF_pos : 0 < subsetWeight q u Sᶜ := subsetWeight_pos hq hu_pos hF_ne
  have hWS_pos : 0 < subsetWeight q u S := subsetWeight_pos hq hu_pos hS_ne
  have hW_eq : wNormSq q u = subsetWeight q u Sᶜ + subsetWeight q u S := by
    have h := wNormSq_eq_subsetWeight_add_compl q u S; linarith
  have hW_pos : 0 < wNormSq q u := by linarith
  have hcoord_eq : ∀ i, coordWeight q u i = rppWQuartic (u i) := fun i => by
    unfold coordWeight rppWQuartic; ring
  have hsubW_eq : ∀ A : Finset (Fin n), subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := fun A => by
    unfold subsetWeight; exact Finset.sum_congr rfl fun i _ => hcoord_eq i
  unfold checkColoopLambdaTangCellQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hwfLo0, hwf_le, hwfHi_pos, hlam0, hlam1, hlam_wf⟩, hcol_ok⟩, ⟨hedge_g, hedge_ok⟩⟩, hinter⟩
  have hlam0R : (0 : ℝ) ≤ (cell.lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (cell.lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have hcoloop : ∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ) := by
    intro i hi
    have hlev_i := shiftedLeverage_mem_coloop q hq V huV S hS_col hWF_pos hWS_pos (cell.lam : ℝ) hi
    set wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
    have hwi_le_wCap : coordWeight q u i ≤ (wCap : ℝ) := by
      have hwi_max : coordWeight q u i ≤ (1 / 2 : ℝ) := by
        rw [hcoord_eq i]; exact (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      cases caseA with
      | false => simpa [wCap] using hwi_max
      | true =>
        simp only [wCap, ↓reduceIte, Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_sub]
        refine le_max_of_le_right (le_min (by simpa using hwi_max) ?_)
        have hwi_le_WS : coordWeight q u i ≤ subsetWeight q u S :=
          Finset.single_le_sum (fun j _ => coordWeight_nonneg hq u j) hi
        linarith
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
    have hex_qCap : ∃ qCap : ℚ, q i ≤ (qCap : ℝ) ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) ≤ (1 / 2 - (g : ℝ)) ^ 2 ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) * (1 + (wCap : ℝ) * ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ)) ≤
          (1 / 2 - (g : ℝ)) ^ 2 := by
      cases caseA with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hcol_ok
        refine ⟨2, by simpa [q] using speedWeightQuartic_le_qMax (hu i).2, ?_, ?_⟩
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.1; push_cast at h; exact h
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.2; push_cast at h; simpa [wCap] using h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hcol_ok
        rcases hcol_ok with ⟨⟨A0, B0⟩, hab_mem, hbase, hcap⟩
        have htan := speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        set qC : ℚ := min 2 (A0 + B0 * wCap)
        refine ⟨qC, ?_, ?_, ?_⟩
        · dsimp [qC]; rw [Rat.cast_min]; refine le_min (by simpa [q] using speedWeightQuartic_le_qMax (hu i).2) ?_
          push_cast
          have h1 : rppWQuartic (u i) ≤ (wCap : ℝ) := hcoord_eq i ▸ hwi_le_wCap
          have h2 : (B0 : ℝ) * rppWQuartic (u i) ≤ (B0 : ℝ) * (wCap : ℝ) :=
            mul_le_mul_of_nonneg_left h1 htan.2.1.le
          linarith [htan.2.2]
        · have h : ((r ^ 2 * qC : ℚ) : ℝ) ≤ (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hbase
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
        · have h : ((r ^ 2 * qC * (1 + wCap * coloopAlphaQ cell.lam cell.wfLo W_hi) : ℚ) : ℝ) ≤
              (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hcap
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    rcases hex_qCap with ⟨qCap, hqi_le, hbaseR, hcapR⟩
    rw [halpha_cast] at hcapR
    have hmono := coloop_leverage_mono_bound (hq i) hqi_le (coordWeight_nonneg hq u i)
      hwi_le_wCap hW_pos hW_hi hWF_pos hWF_lo hlam_wfR hbaseR hcapR
    rw [← hlev_i] at hmono
    have hsq_le : ((r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u Sᶜ _ i))]; linarith
    have hrhs_nn : 0 ≤ 1 / 2 - (g : ℝ) := by
      have hg2R : 2 * (g : ℝ) ≤ 1 := by exact_mod_cast hg2
      linarith
    have hlhs_nn : 0 ≤ (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr0) (Real.sqrt_nonneg _)
    nlinarith
  have hedge : ∑ k ∈ Sᶜ, (2 * (g : ℝ) +
      2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        ((j - S.card + 1 : ℕ) : ℝ) := by
    have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hhF_eq := sum_shiftedLeverage_compl_eq q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ)
    set hFQ : ℚ := ((j - S.card : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
    have hhFQ_nn : (0 : ℚ) ≤ hFQ := by dsimp [hFQ]; positivity
    have hhF_le : ∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (hFQ : ℝ) := by
      rw [hhF_eq]; dsimp [hFQ]; push_cast
      have hwfLoR : (0 : ℝ) ≤ (cell.wfLo : ℝ) := by exact_mod_cast hwfLo0
      have homw_le : 1 - subsetWeight q u Sᶜ / wNormSq q u ≤ ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_div]
        refine le_max_of_le_right ?_
        have hdiv : (cell.wfLo : ℝ) / (W_hi : ℝ) ≤ subsetWeight q u Sᶜ / wNormSq q u :=
          (div_le_div_of_nonneg_left hwfLoR hW_pos hW_hi).trans (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
        linarith
      have hmul := mul_le_mul_of_nonneg_left homw_le (sq_nonneg (1 - (cell.lam : ℝ)))
      push_cast at hmul; linarith
    have hedge_sq := checkTangEdgeQ_sound hu hk₀ hF_ne (fun h => hcaseA.mpr h) hhFQ_nn
      (hsubW_eq Sᶜ ▸ hWF_hi) (by simpa [hF_card] using hedge_ok)
    have hdiff : 0 ≤ ((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ) := by
      rw [hF_card]
      have h : 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ) ≤ ((j - S.card + 1 : ℕ) : ℝ) := by exact_mod_cast hedge_g
      linarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        (((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
          (∑ k ∈ Sᶜ, q k) * (hFQ : ℝ) :=
        mul_le_mul_of_nonneg_left hhF_le (Finset.sum_nonneg fun k _ => (hq k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      rw [hF_card]
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (hFQ : ℝ)) ≤
          (((j - S.card + 1 : ℕ) : ℝ) - 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge_sq ⊢; linarith
      exact h2.trans h3
    exact margin_sum_le_of_prod_sq_ign (fun k _ => (hq k).le)
      (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le
  refine ⟨⟨hlam0R, hlam1R⟩, hcoloop, ?_⟩
  intro H hHF hH_rk_ge
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by dsimp only [S] at *; rw [hV_dim] at hcr; omega
  have hH_rk_le : matroidRank V H ≤ j - S.card + 1 := hcompl_rk ▸ matroidRank_mono V hHF
  rcases eq_or_lt_of_le hH_rk_le with hH_eq | hH_lt
  · rw [hH_eq]
    have hterm_nn : ∀ k ∈ Sᶜ, 0 ≤ 2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) := by
      intro k _
      have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      positivity
    exact (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k hk _ => hterm_nn k hk).trans hedge
  · by_cases hH_emp : H = ∅
    · simp [hH_emp]
    · have hH_ne : H.Nonempty := Finset.ne_empty_iff_nonempty.mp hH_emp
      have ht7 := subspace_proper_flat_card_le V hV_dim rfl hSj.le hHF rfl hH_lt
      have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      set ρ := matroidRank V H
      have hdr_lt : ρ - 2 < j - S.card + 1 - 2 := by omega
      have hdk_lt : H.card - 1 < min (n - S.card - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
        have := hH_ne.card_pos; omega
      have hpair := hinter (ρ - 2) hdr_lt (H.card - 1) hdk_lt
      have hρ_eq : 2 + (ρ - 2) = ρ := by omega
      have hk_eq : H.card - 1 + 1 = H.card := Nat.sub_add_cancel hH_ne.card_pos
      have hcond : H.card + j + 2 ≤ n + ρ := by omega
      rw [hρ_eq, hk_eq] at hpair
      simp only [hcond, ↓reduceIte] at hpair
      set WH : ℝ := ∑ i ∈ H, rppWQuartic (u i)
      set whMin : ℚ := max 0 (cell.wfLo - ((n - S.card - H.card : ℕ) : ℚ) / 2)
      set whMax : ℚ := min ((H.card : ℚ) / 2) cell.wfHi
      have hWH_eq : subsetWeight q u H = WH := hsubW_eq H
      have hWH_nn : 0 ≤ WH := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
      have hWH_ge_min : (whMin : ℝ) ≤ WH := by
        dsimp [whMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
        refine max_le hWH_nn ?_
        have hcompl_card : (Sᶜ \ H).card = n - S.card - H.card := by rw [Finset.card_sdiff_of_subset hHF, hF_card]
        have hdiff_le : subsetWeight q u (Sᶜ \ H) ≤ ((n - S.card - H.card : ℕ) : ℝ) / 2 := by
          rw [hsubW_eq]
          calc ∑ i ∈ Sᶜ \ H, rppWQuartic (u i)
              ≤ ∑ _i ∈ Sᶜ \ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = ((n - S.card - H.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
        have hsplit : subsetWeight q u H + subsetWeight q u (Sᶜ \ H) = subsetWeight q u Sᶜ := by
          unfold subsetWeight; rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHF]
        push_cast; linarith [hWF_lo, hWH_eq]
      have hWH_le_max : WH ≤ (whMax : ℝ) := by
        dsimp [whMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
        refine le_min ?_ (hWH_eq ▸ (subsetWeight_mono hq u hHF).trans hWF_hi)
        calc WH ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          _ = (H.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
      have hmin_le_max : whMin ≤ whMax := by exact_mod_cast (hWH_ge_min.trans hWH_le_max)
      have hnot_lt : ¬ whMax < whMin := not_lt.mpr hmin_le_max
      change (if whMax < whMin then true else _) = true at hpair
      simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
      rcases hpair with ⟨hg_q, hquad_pair⟩
      set cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
      have h1ml2_le1 : (1 - cell.lam) ^ 2 ≤ 1 := by nlinarith
      have hcSlope_nn : (0 : ℚ) ≤ cSlope :=
        add_nonneg (div_nonneg (sub_nonneg.mpr h1ml2_le1) hwfHi_pos.le) (div_nonneg (sq_nonneg _) hWhi_pos.le)
      have hh_sub : ∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (ρ : ℝ) - (cSlope : ℝ) * WH := by
        have h32 := (sum_shiftedLeverage_subset_le q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ) hHF).2
        have hmin_le : min ((ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ) ((j - S.card : ℕ) : ℝ) ≤
            (ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ := min_le_left _ _
        have hrew : ((ρ : ℝ) - WH / subsetWeight q u Sᶜ) +
            (1 - (cell.lam : ℝ)) ^ 2 * (WH / subsetWeight q u Sᶜ) * (1 - subsetWeight q u Sᶜ / wNormSq q u) =
            (ρ : ℝ) - ((1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
              (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u) * WH := by
          field_simp [hWF_pos.ne', hW_pos.ne']; ring
        have hc_le : (cSlope : ℝ) ≤ (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
            (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u := by
          dsimp [cSlope]; push_cast
          have h1 : (1 - (1 - (cell.lam : ℝ)) ^ 2) / (cell.wfHi : ℝ) ≤
              (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ :=
            div_le_div_of_nonneg_left (by nlinarith) hWF_pos hWF_hi
          have h2 : (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) ≤ (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u :=
            div_le_div_of_nonneg_left (sq_nonneg _) hW_pos hW_hi
          linarith
        have hmul := mul_le_mul_of_nonneg_right hc_le hWH_nn
        rw [hWH_eq] at hmin_le h32
        linarith
      have hdiff : 0 ≤ (ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ) := by
        have h : 2 * (H.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
        linarith
      have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 := sq_nonneg _
      have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ H, q i) * ((ρ : ℝ) - (cSlope : ℝ) * WH)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have hcast_rhs : ((((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
            ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
        rw [← hcast_rhs]
        cases caseA with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hquad_pair
          simpa [q, WH] using checkTangQuadPairQ_sound hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
            hWH_ge_min hWH_le_max hquad_pair
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hquad_pair
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_half : ((max whMin (1 / 2) : ℚ) : ℝ) ≤ WH := by
              rw [Rat.cast_max]; refine max_le hWH_ge_min ?_
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            simpa [q, WH] using checkTangQuadPairQ_sound hu hk₀ (fun _ => hk0H) hcSlope_nn hrhs_nn
              hWH_ge_half hWH_le_max hquad_pair.2
          · have hWH_le_sub : WH ≤ ((min whMax (cell.wfHi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min hWH_le_max ?_
              have hk0F : k₀ ∈ Sᶜ := hcaseA.mpr rfl
              have hsub : insert k₀ H ⊆ Sᶜ := Finset.insert_subset_iff.mpr ⟨hk0F, hHF⟩
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              rw [Finset.sum_insert hk0H, hk₀, rppWQuartic_one, ← hsubW_eq Sᶜ] at hle
              push_cast; linarith [hWF_hi]
            simpa [q, WH] using checkTangQuadPairQ_sound hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
              hWH_ge_min hWH_le_sub hquad_pair.1
      have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have h1 : (∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
            (∑ k ∈ H, q k) * ((ρ : ℝ) - (cSlope : ℝ) * WH) :=
          mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq k).le)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
      exact margin_sum_le_of_prod_sq_ign (fun k _ => (hq k).le)
        (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le

/-- Support-capped, `wfFloor`-aware 30-Tangent `R++` level checker (ALWAYS checks `s = 0` plus
`1 ≤ s ≤ min (j - 1) sMax`!). -/
def checkRppColoopTangLevelBoundedQ (n j sMax sCutMax : ℕ) (r W_lo W_hi wfCut : ℚ)
    (cert : ColoopQuarticLevelCert) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let sCap := min (j - 1) sMax
  decide (0 ≤ r ∧ 2 * r ^ 2 ≤ (1 / 2 - g) ^ 2 ∧ sCap ≤ cert.coloopRows.length) &&
  checkRppS0TangQ n j g r W_lo W_hi &&
  (List.range sCap).all fun idx =>
    let s := idx + 1
    let row := cert.coloopRows.getD idx ([], [])
    let wfFloor := if s ≤ sCutMax then wfCut else 0
    checkColoopLambdaTangRowQ n j s g r W_lo W_hi wfFloor row.1 row.2

/-! ### §4.5  Unified `QuarticRppEntryIgnition` (`grid` | `tang`) & `qC`-Aware Closure Soundness -/

/-- `R++` checker backend: either `ColoopLambdaShift` grid (`M_H, M_q`) or fast 30-tangent (`tang`). -/
inductive QuarticRppKindIgnition where
  | grid (M_H M_q : ℕ)
  | tang
  deriving DecidableEq, Repr

/-- Shared `R++` entry stored once per `W`-interval in `WIntervalChainIgnition.rppTable`. -/
structure QuarticRppEntryIgnition where
  kind : QuarticRppKindIgnition
  j : ℕ
  sMax : ℕ
  r_rad : ℚ
  cert : ColoopQuarticLevelCert
  deriving DecidableEq, Repr

def QuarticRppEntryIgnition.ofGrid (e : QuarticRppEntry) : QuarticRppEntryIgnition :=
  ⟨.grid e.M_H e.M_q, e.j, e.sMax, e.r_rad, e.cert⟩

def tailGeSCut : Option (ℕ × ℚ) → ℕ
  | none => 0
  | some (sc, _) => sc

def tailGeWfCut : Option (ℕ × ℚ) → ℚ
  | none => 0
  | some (_, wc) => wc

def QuarticRppEntryIgnition.check (n : ℕ) (W_lo W_hi : ℚ) (tailGeCtx : Option (ℕ × ℚ))
    (e : QuarticRppEntryIgnition) : Bool :=
  let sCutMax := tailGeSCut tailGeCtx
  let wfCut := tailGeWfCut tailGeCtx
  match e.kind with
  | .grid M_H M_q =>
    decide (1 ≤ e.j ∧ e.j ≤ n - 2 ∧ 0 < M_q) &&
    checkRppColoopQuarticLevelBoundedFloorQ n e.j e.sMax sCutMax M_H M_q e.r_rad W_lo W_hi wfCut e.cert
  | .tang =>
    decide (1 ≤ e.j ∧ e.j ≤ n - 2) &&
    checkRppColoopTangLevelBoundedQ n e.j e.sMax sCutMax e.r_rad W_lo W_hi wfCut e.cert

private theorem tailGe_wfFloor_le {n : ℕ} {u : Fin n → ℝ} {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) {tailGeCtx : Option (ℕ × ℚ)}
    (htail : TailGeValid u k₀ tailGeCtx) :
    ((if (coloopSet V).card ≤ tailGeSCut tailGeCtx then tailGeWfCut tailGeCtx else 0 : ℚ) : ℝ) ≤
      ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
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

theorem QuarticRppEntryIgnition.r_rad_nonneg {n : ℕ} {W_lo W_hi : ℚ} {tailGeCtx : Option (ℕ × ℚ)}
    {e : QuarticRppEntryIgnition} (hchk : e.check n W_lo W_hi tailGeCtx = true) :
    (0 : ℚ) ≤ e.r_rad := by
  unfold QuarticRppEntryIgnition.check at hchk
  cases hkind : e.kind with
  | grid M_H M_q =>
    rw [hkind] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    unfold checkRppColoopQuarticLevelBoundedFloorQ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.2.1.1.1
  | tang =>
    rw [hkind] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    unfold checkRppColoopTangLevelBoundedQ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.2.1.1.1

/-- Unified `qC`-aware support-capped `R++` closure for `QuarticRppEntryIgnition`
(handles BOTH `.grid` and `.tang` with optional `tailGeCtx` `wfFloor` boost!). -/
theorem QuarticRppEntryIgnition.rpp_closure_qC {n j : ℕ}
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
    {e : QuarticRppEntryIgnition} (hj_eq : e.j = j)
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ e.sMax)
    {W_lo W_hi : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (e.r_rad : ℝ))
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {tailGeCtx : Option (ℕ × ℚ)}
    (htail : TailGeValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ tailGeCtx)
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    (hchk : e.check n W_lo W_hi tailGeCtx = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  have hn1 : 1 ≤ n := by omega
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
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • (fun k => (v k : ℝ)) := by ext k; simp [u, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ (F : Finset (Fin n)) (lam : ℝ) (k : Fin n),
      shiftedLeverage q hq V (fun i => (v i : ℝ)) F lam k =
        shiftedLeverage q hq V u F lam k := fun F lam k => by
    have hv_eq : (fun i => (v i : ℝ)) = M_v • u := by ext i; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]
    exact shiftedLeverage_smul q hq V u F lam hMv_pos.ne' k
  have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_eq_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hwf_floor : ((if (coloopSet V).card ≤ tailGeSCut tailGeCtx then tailGeWfCut tailGeCtx else 0 : ℚ) : ℝ) ≤
      subsetWeight q u (coloopSet V)ᶜ := by
    rw [hWF_eq]
    exact tailGe_wfFloor_le hk₀ V htail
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
    refine rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim hvV
      hR0 hRR (hQ_col_of hr0 hQ2) hround ?_
    intro hS_lt
    by_cases hS_emp : coloopSet V = ∅
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
        fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
      intro G _ hG2
      simp_rw [shiftedLeverage_zero]
      simpa [hg_cast, q, u, M_v] using
        checkRppS0QuarticQ_sound hMq_pos hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
    · have hS1 : 1 ≤ (coloopSet V).card :=
        Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
      have hS_le' : (coloopSet V).card ≤ e.sMax := hS_le hS_lt
      have hidx : (coloopSet V).card - 1 < min (j - 1) e.sMax := by omega
      have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
      have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
      rw [hs_eq] at hrow_chk
      have hrow := checkColoopLambdaRowWithFloorQ_sound (quarticMetricUpperSound hMq_pos)
        hu hk₀ V huV hV_dim (hW_eq_tot.symm ▸ hW_lo) (hW_eq_tot.symm ▸ hW_hi) hwf_floor hrow_chk
      rcases hrow with ⟨lam, hlam_mem, hS0, hS_bud, hRpp⟩
      refine ⟨lam, hlam_mem, hS0, ?_, ?_⟩
      · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hS_bud i hi
      · intro G hG_sub hG2; simpa [hg_cast, hlev_scale, q, u, M_v] using hRpp G hG_sub hG2
  | tang =>
    rw [hkind] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨_, hrpp_chk⟩
    rw [hj_eq] at hrpp_chk
    unfold checkRppColoopTangLevelBoundedQ at hrpp_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hrpp_chk
    rcases hrpp_chk with ⟨⟨⟨hr0, hQ2, _⟩, hs0_chk⟩, hrows_chk⟩
    refine rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim hvV
      hR0 hRR (hQ_col_of hr0 hQ2) hround ?_
    intro hS_lt
    by_cases hS_emp : coloopSet V = ∅
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
        fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
      intro G _ hG2
      simp_rw [shiftedLeverage_zero]
      simpa [hg_cast, q, u, M_v] using
        checkRppS0TangQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
    · have hS1 : 1 ≤ (coloopSet V).card :=
        Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
      have hS_le' : (coloopSet V).card ≤ e.sMax := hS_le hS_lt
      have hidx : (coloopSet V).card - 1 < min (j - 1) e.sMax := by omega
      have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
      have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
      rw [hs_eq] at hrow_chk
      set s := (coloopSet V).card
      set wfFloor : ℚ := if s ≤ tailGeSCut tailGeCtx then tailGeWfCut tailGeCtx else 0
      unfold checkColoopLambdaTangRowQ at hrow_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_chk
      rcases hrow_chk with ⟨⟨⟨⟨⟨_, _, _, hg0, hg2, _, hWlo_pos, hWlo_hi⟩, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
      have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
      have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin]
      have hWF_ge_floor : (wfFloor : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := hwf_floor
      have hWS_le : subsetWeight q u (coloopSet V) ≤ (s : ℝ) / 2 := by
        unfold subsetWeight coordWeight
        calc ∑ i ∈ coloopSet V, (u i) ^ 2 / q i
            ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
              simpa [rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (s : ℝ) / 2 := by simp [s, div_eq_mul_inv]
      have hWF_ge_W : (W_lo : ℝ) - (s : ℝ) / 2 ≤ subsetWeight q u (coloopSet V)ᶜ := by
        have hsp := wNormSq_eq_subsetWeight_add_compl q u (coloopSet V)
        rw [hW_eq_tot] at hsp; linarith [hW_lo]
      have hWF_le_kF : subsetWeight q u (coloopSet V)ᶜ ≤ ((n - s : ℕ) : ℝ) / 2 := by
        rw [hWF_eq]
        calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
      have hWF_le_W : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) := by
        rw [hWF_eq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
      · have hWF_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
          rw [hWF_eq]
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
          rw [hk₀, rppWQuartic_one] at h1; exact h1
        have hloA : ((max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
            subsetWeight q u (coloopSet V)ᶜ := by
          rw [Rat.cast_max, Rat.cast_max]
          refine max_le (max_le (by push_cast; exact hWF_ge_half) hWF_ge_floor) ?_
          push_cast; exact hWF_ge_W
        have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) hWF_le_W
        rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
        have hres := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt hjn
          (caseA := true) (by simp [hk0F]) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
          (hallA cell hcell_mem)
        refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
        · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
        · intro G hGF hG2; simp_rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2
      · have hk0S : k₀ ∈ coloopSet V := Finset.notMem_compl.mp hk0F
        have hWS_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V) := by
          unfold subsetWeight coordWeight
          have h1 := Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg (u i)) (hq i).le) hk0S
          simpa [q, hk₀, speedWeightQuartic_one] using h1
        have hWF_le_WhiSub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
          have hsp := wNormSq_eq_subsetWeight_add_compl q u (coloopSet V)
          rw [hW_eq_tot] at hsp; linarith [hW_hi]
        have hloB : ((max (max 0 wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
            subsetWeight q u (coloopSet V)ᶜ := by
          rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
          refine max_le (max_le (subsetWeight_nonneg hq u _) hWF_ge_floor) ?_
          push_cast; exact hWF_ge_W
        have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤
            ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_WhiSub)
        rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
        have hres := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt hjn
          (caseA := false) (by simp [hk0F]) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
          (hallB cell hcell_mem)
        refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
        · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
        · intro G hGF hG2; simp_rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2

end TailCut2AndFloorRpp

/-! ## §5  Ignition Cell-Chain, Interval, Tail-Cut Region & Global Ladder Checkers -/

section IgnitionSpec

/-- Complete per-`(k)` Stage-2 closure witness supporting all 8 pure-kernel mechanisms at BOTH
`etaVor2D j` (`.vor2D`) AND `etaSq = 1` (`.hkz3`):
- `dmax`, `pdd`, `rhoT3wDmax`, `rhoT3wPdd`, `pddLadder` (from `QuarticFlagDispatchExt`)
- `wComplDmax`, `wComplPdd` (**Lever `L5a`**: zero-`lamHi` `W`-Complement)
- `coloopComplement` (**Lever `L5b`**: explicit `k = n - j ∧ sMax < j` witness, in addition to
  automatic skipping in `checkQuarticLevelAdvanceIgnition`). -/
inductive QuarticStage2WitnessIgnition where
  | dmax (M_th2 : ℕ) (row : Stage2LagrangeDmaxRow)
  | pdd (M_th2 : ℕ) (row : Stage2LagrangePddRow)
  | rhoT3wDmax (M_th2 : ℕ)
  | rhoT3wPdd (M_th2 : ℕ) (row : Stage2RhoT3wPddRow)
  | pddLadder (M_th2 : ℕ) (row : Stage2LagrangePddLadderRow)
  | wComplDmax (M_th2 : ℕ)
  | wComplPdd (M_th2 : ℕ) (row : Stage2RhoT3wPddRow)
  | coloopComplement
  deriving DecidableEq, Repr

/-- Pure-rational checker for `QuarticStage2WitnessIgnition` at `mode.etaSq j`. -/
def QuarticStage2WitnessIgnition.check (mode : QuarticPoolMode) (n k r m j dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ))) :
    QuarticStage2WitnessIgnition → Bool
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
  | .wComplDmax M_th2 =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTable n).length) &&
    checkStage2WComplEtaQ n k j M_th2 ((subsetDmaxTable n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j)
  | .wComplPdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      checkStage2WComplPddRowEtaQ n k j M_th2 N_Q facs W_lo W_hi Fj (mode.etaSq j) B0 row
  | .coloopComplement =>
    decide (k = n - j ∧ sMax < j)

/-- Witness advancing a single flag coordinate `jIdx` (`j = jIdx + 1`) in a stage transition. -/
structure QuarticLevelAdvanceIgnition where
  jIdx : ℕ
  rppIdx : ℕ
  s2Certs : List (ℕ × QuarticStage2WitnessIgnition)
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticLevelAdvanceIgnition` at coordinate `jIdx` (`j = jIdx + 1`).
Automatically applies **Lever `L5b` Coloop-Complement**: when `sMax < j`, only checks
`k ∈ [2, n - j - 1]` (skipping the impossible diagonal `k = n - j`!). -/
def checkQuarticLevelAdvanceIgnition (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (adv : QuarticLevelAdvanceIgnition) : Bool :=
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

/-- A single stage transition `curr → next` with per-coordinate `QuarticLevelAdvanceIgnition`. -/
structure QuarticStageStepIgnition where
  next : QuarticStageRow
  advances : List QuarticLevelAdvanceIgnition
  deriving DecidableEq, Repr

/-- Optional per-cell intermediate descending-`B` ladder round. -/
structure QuarticLadderRoundIgnition where
  B_mid : ℚ
  steps : List QuarticStageStepIgnition
  deriving DecidableEq, Repr

/-- Complete multi-stage certificate for a single `(r, a, dCell)` cell (or `overflowCell`) in the
Ignition engine. -/
structure QuarticCellChainIgnitionCert where
  mode : QuarticPoolMode
  r : ℕ
  a : ℕ
  dCell : ℕ
  sMax : ℕ
  hwIdx : ℕ
  initStage : QuarticStageRow
  rounds : List QuarticLadderRoundIgnition := []
  steps : List QuarticStageStepIgnition
  deriving DecidableEq, Repr

def checkQuarticStageStepIgnition (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntryIgnition)
    (curr : QuarticStageRow) (step : QuarticStageStepIgnition) : Bool :=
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
      checkQuarticLevelAdvanceIgnition mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        pddCtx rppTable adv

def checkQuarticStageStepsIgnition (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntryIgnition)
    (curr : QuarticStageRow) : List QuarticStageStepIgnition → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_lower pddCtx rppTable curr step &&
    checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower pddCtx rppTable
      step.next rest

def checkQuarticLadderRoundsIgnition (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntryIgnition)
    (initStage : QuarticStageRow) (finalSteps : List QuarticStageStepIgnition)
    (bPrior : ℚ) : List QuarticLadderRoundIgnition → Bool
  | [] =>
    checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_lower
      pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid
      pddCtx rppTable initStage rd.steps &&
    checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower
      pddCtx rppTable initStage finalSteps (min bPrior rd.B_mid) rest

def effBPrior (bPrior : Option ℚ) (bInit : ℚ) : ℚ :=
  match bPrior with
  | none => bInit
  | some bp => min bp bInit

/-- Pure-rational check of an entire `QuarticCellChainIgnitionCert` under optional global prior
`bPrior : Option ℚ` (`none` on Round 0, `some B_{r-1}` on Round `r ≥ 1`). -/
def checkQuarticCellChainIgnition (n : ℕ) (W_lo W_hi : ℚ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntryIgnition) (rppTable : List QuarticRppEntryIgnition)
    (c : QuarticCellChainIgnitionCert) : Bool :=
  let m := n - 1 - c.r
  let bPrior0 := effBPrior bPrior c.initStage.B_stage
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
    checkQuarticLadderRoundsIgnition c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

/-- Complete sound Ignition certificate for one `W`-interval `[lo, hi]`. -/
structure WIntervalChainIgnition where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntryIgnition
  rppTable : List QuarticRppEntryIgnition
  cells : List QuarticCellChainIgnitionCert
  overflowCell : QuarticCellChainIgnitionCert
  deriving DecidableEq, Repr

/-- Pure-rational cap-cover check for `WIntervalChainIgnition`. -/
def checkCapCoverIgnition (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (iv : WIntervalChainIgnition) : Bool :=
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

/-- Unified pure-rational check for one `WIntervalChainIgnition` (split into 5 fast `decide +kernel`
lemmas via `checkWIntervalChainIgnition_of_parts`). -/
def checkWIntervalChainIgnition (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (tailLeCtx tailGeCtx : Option (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainIgnition) : Bool :=
  iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) &&
  iv.rppTable.all (QuarticRppEntryIgnition.check n iv.lo iv.hi tailGeCtx) &&
  checkCapCoverIgnition n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable iv.overflowCell

/-- **Modular Interval Checker Combinator (`checkWIntervalChainIgnition_of_parts`):**
Allows emitters to verify `hwTable`, `rppTable`, `capCover`, `cells`, and `overflowCell` in
separate fast `decide +kernel` lemmas! -/
theorem checkWIntervalChainIgnition_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {iv : WIntervalChainIgnition}
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) = true)
    (hrpp : iv.rppTable.all (QuarticRppEntryIgnition.check n iv.lo iv.hi tailGeCtx) = true)
    (hcov : checkCapCoverIgnition n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx pddCtx iv = true := by
  unfold checkWIntervalChainIgnition
  simp [hhw, hrpp, hcov, hcells, hover]

/-! ### Sub-Interval Covering & Telescoping `LagrangeTailCut2` Regions -/

def checkWSubCoverAuxQ (hi cur : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (hi ≤ cur)
  | (a, b) :: tl => decide (a ≤ cur ∧ a ≤ b) && checkWSubCoverAuxQ hi (max cur b) tl

/-- Pure-rational check that `intervals` covers `[lo, hi]` (vacuously `true` when `hi < lo`, e.g.,
after `totalWQuartic_le_of_tailLe` truncates a region to an empty range). -/
def checkWSubCoverQ (lo hi : ℚ) (intervals : List (ℚ × ℚ)) : Bool :=
  if hi < lo then true
  else match intervals with
    | [] => false
    | (a0, b0) :: rest =>
      decide (a0 ≤ lo ∧ a0 ≤ b0) && checkWSubCoverAuxQ hi b0 rest

private theorem exists_mem_of_checkWSubCoverAuxQ {hi : ℚ} :
    ∀ {rest : List (ℚ × ℚ)} {cur : ℚ},
      checkWSubCoverAuxQ hi cur rest = true →
      ∀ {x : ℝ}, (cur : ℝ) ≤ x → x ≤ (hi : ℝ) →
        x ≤ (cur : ℝ) ∨ ∃ I ∈ rest, (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)
  | [], cur, hchk, x, _, hx_hi => by
    unfold checkWSubCoverAuxQ at hchk
    have hle : hi ≤ cur := decide_eq_true_eq.mp hchk
    left; exact hx_hi.trans (by exact_mod_cast hle)
  | (a, b) :: tl, cur, hchk, x, hx_lo, hx_hi => by
    unfold checkWSubCoverAuxQ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨ha_cur, _⟩, htl⟩
    by_cases hxb : x ≤ (b : ℝ)
    · right
      refine ⟨(a, b), List.mem_cons_self, ?_, hxb⟩
      exact (Rat.cast_le.mpr ha_cur).trans hx_lo
    · push Not at hxb
      have hmax_le : ((max cur b : ℚ) : ℝ) ≤ x := by
        rw [Rat.cast_max]; exact max_le hx_lo hxb.le
      rcases exists_mem_of_checkWSubCoverAuxQ htl hmax_le hx_hi with hle | ⟨I, hI_mem, hI_lo, hI_hi⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (b : ℝ) with hcb | hbc
        · rw [max_eq_right hcb] at hle; linarith
        · rw [max_eq_left hbc] at hle; exact Or.inl hle
      · exact Or.inr ⟨I, List.mem_cons_of_mem _ hI_mem, hI_lo, hI_hi⟩

theorem exists_mem_of_checkWSubCoverQ {lo hi : ℚ} {intervals : List (ℚ × ℚ)}
    (hchk : checkWSubCoverQ lo hi intervals = true)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ I ∈ intervals, (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) := by
  unfold checkWSubCoverQ at hchk
  split_ifs at hchk with hlt
  · have hltR : (hi : ℝ) < (lo : ℝ) := Rat.cast_lt.mpr hlt
    linarith
  · cases intervals with
    | nil => simp at hchk
    | cons p rest =>
      rcases p with ⟨a0, b0⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨ha0_lo, _⟩, hrest⟩
      by_cases hxb : x ≤ (b0 : ℝ)
      · exact ⟨(a0, b0), List.mem_cons_self, (Rat.cast_le.mpr ha0_lo).trans hx_lo, hxb⟩
      · push Not at hxb
        rcases exists_mem_of_checkWSubCoverAuxQ hrest hxb.le hx_hi with hle | ⟨I, hI_mem, hI_lo, hI_hi⟩
        · linarith
        · exact ⟨I, List.mem_cons_of_mem _ hI_mem, hI_lo, hI_hi⟩

/-- Single layer in a telescoping `LagrangeTailCut2` cascade over a `W`-region `[reg.lo, reg.hi]`:
- `s_ge = 0`: terminal layer (NO further tail split; covers `[reg.lo, effHi]` with `tailGeCtx = none`).
- `s_ge > 0`: splits on `tailGe n s_ge u k₀ w_ge`; `chains` covers the `tailGe` branch (unlocking
  `wfFloor = w_ge` on `s ≤ s_ge` in `rppTable`), while subsequent layers receive
  `tailLeCtx = some (s_ge, w_ge)` (unlocking `tailCutDirectW2` AND `W ≤ s_ge / 2 + w_ge`!). -/
structure WTailLayerIgnition where
  s_ge : ℕ
  w_ge : ℚ
  chains : List WIntervalChainIgnition
  deriving DecidableEq, Repr

/-- A `W`-region `[lo, hi]` with a telescoping list of `WTailLayerIgnition` layers.
For `0`-TC regions, pass a single layer `⟨0, 0, chains⟩` (or use `WRegionIgnition.uncut`). -/
structure WRegionIgnition where
  lo : ℚ
  hi : ℚ
  layers : List WTailLayerIgnition
  deriving DecidableEq, Repr

def WRegionIgnition.uncut (lo hi : ℚ) (chains : List WIntervalChainIgnition) : WRegionIgnition :=
  ⟨lo, hi, [⟨0, 0, chains⟩]⟩

/-- Effective upper `W` bound of a region `[regLo, regHi]` given an optional `tailLeCtx = some (s, wc)`:
since `tailLe` implies `totalWQuartic u ≤ s / 2 + wc`, the region automatically truncates at
`min regHi (s / 2 + wc)`! -/
def effRegHi (regHi : ℚ) : Option (ℕ × ℚ) → ℚ
  | none => regHi
  | some (s, wc) => min regHi ((s : ℚ) / 2 + wc)

/-- Recursive pure-rational verifier for a telescoping list of `WTailLayerIgnition` layers. -/
def checkWTailLayersIgnition (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (regLo regHi : ℚ) (tailLeCtx : Option (ℕ × ℚ)) : List WTailLayerIgnition → Bool
  | [] => false
  | layer :: rest =>
    let effHi := effRegHi regHi tailLeCtx
    if layer.s_ge = 0 then
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx none pddCtx)
    else
      decide (1 ≤ layer.s_ge ∧ layer.s_ge ≤ n ∧ 0 ≤ layer.w_ge ∧ layer.w_ge ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx
        (some (layer.s_ge, layer.w_ge)) pddCtx) &&
      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi
        (some (layer.s_ge, layer.w_ge)) rest

def checkWRegionIgnition (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (reg : WRegionIgnition) : Bool :=
  checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower pddCtx reg.lo reg.hi none reg.layers

/-- Modular combinator for a terminal (`s_ge = 0`) tail-cut layer. -/
theorem checkWTailLayersIgnition_last_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {regLo regHi : ℚ} {tailLeCtx : Option (ℕ × ℚ)}
    {layer : WTailLayerIgnition} {rest : List WTailLayerIgnition}
    (hs0 : layer.s_ge = 0)
    (hcov : checkWSubCoverQ regLo (effRegHi regHi tailLeCtx)
      (layer.chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ layer.chains,
      checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx none pddCtx iv = true) :
    checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
      (layer :: rest) = true := by
  unfold checkWTailLayersIgnition
  simp [hs0, hcov, List.all_eq_true.mpr hchains]

/-- Modular combinator for a splitting (`s_ge > 0`) tail-cut layer. -/
theorem checkWTailLayersIgnition_cons_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {regLo regHi : ℚ} {tailLeCtx : Option (ℕ × ℚ)}
    {layer : WTailLayerIgnition} {rest : List WTailLayerIgnition}
    (hs1 : 1 ≤ layer.s_ge) (hsn : layer.s_ge ≤ n)
    (hw0 : 0 ≤ layer.w_ge) (hw_half : layer.w_ge ≤ 1 / 2)
    (hcov : checkWSubCoverQ regLo (effRegHi regHi tailLeCtx)
      (layer.chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ layer.chains,
      checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx
        (some (layer.s_ge, layer.w_ge)) pddCtx iv = true)
    (hrest : checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi
      (some (layer.s_ge, layer.w_ge)) rest = true) :
    checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
      (layer :: rest) = true := by
  unfold checkWTailLayersIgnition
  have hne : layer.s_ge ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hs1, hsn, hw0, hw_half⟩, hcov⟩, List.all_eq_true.mpr hchains⟩, hrest⟩

/-- Modular combinator for an uncut (`0`-TC) `WRegionIgnition.uncut`. -/
theorem checkWRegionIgnition_uncut {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {lo hi : ℚ} {chains : List WIntervalChainIgnition}
    (hcov : checkWSubCoverQ lo hi (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower none none pddCtx iv = true) :
    checkWRegionIgnition n r_hi cap bPrior B_scen B_lower pddCtx (WRegionIgnition.uncut lo hi chains) = true :=
  checkWTailLayersIgnition_last_of_parts rfl hcov hchains

/-! ### Global Multi-Round Descending-`B` Ladder Specification -/

/-- A single global round in a multi-round descending-`B` ladder:
proves `Real.log (speedProd v) < B_round` across all covering `W`-regions using `bPrior` from
earlier rounds (or `none` on Round 0). Each round has its own `r_hi`, `B_scen`, `B_round`, and
`regions` (supporting `0`-TC OR full `LagrangeTailCut2` cascades). -/
structure GlobalIgnitionRound where
  r_hi : ℕ
  B_scen : ℚ
  B_round : ℚ
  regions : List WRegionIgnition
  deriving DecidableEq, Repr

/-- Build a `0`-TC `GlobalIgnitionRound` directly from a flat list of `WIntervalChainIgnition`
covering `[1/2, n/2]`. -/
def GlobalIgnitionRound.ofChains (n r_hi : ℕ) (B_scen B_round : ℚ)
    (chains : List WIntervalChainIgnition) : GlobalIgnitionRound :=
  ⟨r_hi, B_scen, B_round, [WRegionIgnition.uncut (1 / 2) ((n : ℚ) / 2) chains]⟩

/-- Inductive validity predicate for a multi-round global descending-`B` ladder
`rounds : List GlobalIgnitionRound` starting from `bPrior : Option ℚ` and reaching `B_final`:
each round is verified independently (letting emitters prove every interval/region/round in its
own fast `decide +kernel` lemma!). -/
def GlobalIgnitionLadderValid (n : ℕ) (cap : ℕ → ℕ → ℕ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ) :
    Option ℚ → List GlobalIgnitionRound → Prop
  | bPrior, [] => match bPrior with
    | none => False
    | some bp => bp ≤ B_final
  | bPrior, rd :: rest =>
    1 ≤ rd.r_hi ∧ rd.r_hi ≤ n - 2 ∧ rd.B_scen ≤ rd.B_round ∧
    checkWCoverQuartic n (rd.regions.map fun reg => (reg.lo, reg.hi)) = true ∧
    (∀ reg ∈ rd.regions,
      checkWRegionIgnition n rd.r_hi cap bPrior rd.B_scen rd.B_round pddCtx reg = true) ∧
    GlobalIgnitionLadderValid n cap pddCtx B_final (some rd.B_round) rest

end IgnitionSpec

/-! ## §6  Soundness Proofs & Flagship Unconditional Endpoints (`∀ n ≥ 3`) -/

section IgnitionSoundness

/-- Optional PDD divisibility context (`none` for pure `Dmax`, `some (N_Q, facs)` for `W17QuarticPrimeCert`). -/
def PddContextValidIgnition {n : ℕ} (v : Fin n → ℕ) : Option (ℕ × List (ℕ × ℕ)) → Prop
  | none => True
  | some (N_Q, facs) =>
    ∃ (D : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) ∧
      (∏ q ∈ Q, q = N_Q) ∧
      checkDvdFacs D facs = true ∧
      D * (∏ q ∈ Q, q) ∣ speedProd v

/-- Validity of an optional global prior bound `bPrior : Option ℚ` on `Real.log (speedProd v)`. -/
def bPriorValid {n : ℕ} (v : Fin n → ℕ) : Option ℚ → Prop
  | none => True
  | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ)

/-- Validity of the `s ≤ n` side condition for an optional `tailLeCtx : Option (ℕ × ℚ)`. -/
def tailLeBoundValid (n : ℕ) : Option (ℕ × ℚ) → Prop
  | none => True
  | some (s, _) => s ≤ n

private theorem lamHi_le_of_prod_lb_ign {m dCell pPrevNat : ℕ} {lamHi : ℚ}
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

private theorem prod_lb_of_checkCellRowVor2D_ign {n r m : ℕ}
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

/-- Core Ignition cell-chain refutation theorem supporting:
- `L5b` Coloop-Complement (both automatic skip & explicit `.coloopComplement`)
- `L5a` `W`-Complement (`wComplDmax`, `wComplPdd`, zero `lamHi`!)
- Global prior `bPrior : Option ℚ` + per-cell `rounds`
- `.vor2D` (`etaVor2D j`) and `.hkz3` (`etaSq = 1`)
- `.grid` and fast 30-tangent `.tang` `wfFloor`-aware `R++`
- Standard `DirectW`/`SchurW` and `LagrangeTailCut2` `tailCutDirectW2` `H_W`! -/
private theorem cell_chain_contradiction_ignition {n r m : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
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
    {W_lo W_hi B_scen B_lower : ℚ} {bPrior : Option ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : bPriorValid v bPrior)
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (htailGe : TailGeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailGeCtx)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppEntryIgnition.check n W_lo W_hi tailGeCtx) = true)
    {c : QuarticCellChainIgnitionCert}
    (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hc_ok : checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower pddCtx hwTable rppTable c = true) :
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
  -- Step 2: Unpack `checkQuarticCellChainIgnition`
  unfold checkQuarticCellChainIgnition at hc_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hc_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc_ok
    rcases hc_ok with ⟨⟨⟨⟨_, hr_le_n2, hm_pos, hm_le16, hmr_c, hhw_r, hinit_r, hinit_m,
      hX_posQ, hX_leQ⟩, hinit_ok⟩, hinit_fs⟩, hrounds_ok⟩
    have hm_eq_c : n - 1 - c.r = m := by omega
    rw [hm_eq_c] at hinit_m hinit_fs hrounds_ok
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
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
    -- Step 3: Build mode-specific `log_lt` and `prod_lb` evaluators once for all stages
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
          (hhw_r.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤
            dpVorPrefix tSeq ⟨j.1, by omega⟩ := fun j => by
          simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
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
        exact prod_lb_of_checkCellRowVor2D_ign hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    -- Step 4: Verify Stage 0 unconditionally via `C_pw = 27 / 20`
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
    -- Step 5: Single-round step walker under `(bPriorCur, B_end, B_lb)`
    have hwalk_round : ∀ (steps : List QuarticStageStepIgnition) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        c.mode.checkCellRow n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsIgnition c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkQuarticStageStepsIgnition at hlast
        have hBle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hlast
        have hlt_curr := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr (hBle.trans hBend)
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkQuarticStageStepsIgnition at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepIgnition at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        have hcurr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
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
              unfold checkQuarticLevelAdvanceIgnition at hadv_ok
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
                have hrpp_ok : rpp.check n W_lo W_hi tailGeCtx = true :=
                  (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                have hrpp_j_eq : rpp.j = j := by omega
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
                have hr_rad_nn : 0 ≤ (rpp.r_rad : ℝ) := by exact_mod_cast rpp.r_rad_nonneg hrpp_ok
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
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax :=
                  fun _ => hcol_Vj.trans hsMax_le
                -- Invoke unified `qC`-aware support-capped `R++` closure!
                obtain ⟨C, _, hC2, hC_le, hC_rk, hC_not_qC⟩ :=
                  rpp.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj hVj_props.1 hVj_props.2.1
                    hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi htailGe hround hrpp_ok
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                -- **Lever `L5b` Coloop-Complement:** automatically cap `C.card ≤ kMax`!
                have hC_le_kMax : C.card ≤ (if c.sMax < j then n - j - 1 else n - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1
                      hcol_Vj C hC_le hC_rk
                  · exact hC_le
                -- Mode-dispatched `classWeightShareQuartic` bound at `c.mode.etaSq j`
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
                -- Close `k = C.card ≤ kMax` via `checkT3wFjClosedQ` or `s2Certs`!
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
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
                    have hprod_pos : 0 < ∏ l : Fin m, tSeq l :=
                      Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    cases hw_c : pw.2 with
                    | dmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessIgnition.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hMth_pos, hn11, hn20, hk1, hkn, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                      have hlam_le := lamHi_le_of_prod_lb_ign hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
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
                      | none => simp [QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessIgnition.check, hpdd_eq, Bool.and_eq_true,
                          decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                        have hlam_le := lamHi_le_of_prod_lb_ign hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_pdd
                        exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
                    | rhoT3wDmax M_th2 =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessIgnition.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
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
                      | none => simp [QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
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
                      | none => simp [QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessIgnition.check, hpdd_eq, Bool.and_eq_true,
                          decide_eq_true_eq, List.all_eq_true] at hs2_branch
                        rcases hs2_branch with ⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, hlad_ok⟩
                        rw [hr_eq, hj_eq_adv] at hlad_ok
                        have hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                          fun b hb => lamHi_le_of_prod_lb_ign hD_nn hD_le hp_pos hprod_pos hprod_lb
                            (hlam_allQ b hb)
                        exact stage2_lagrange_pddLadder_eta_closed (by omega) hmr hprev v hv hprim
                          k₀ hmax Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          (hshare_fn M_th2 hMth_pos) hlam_all hB0_log hBlb hlad_ok
                    | wComplDmax M_th2 =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessIgnition.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hwc_ok⟩
                      rw [hj_eq_adv] at hwc_ok
                      have hMth_pos : 0 < M_th2 := by
                        unfold checkStage2WComplEtaQ at hwc_ok
                        exact (decide_eq_true_eq.mp hwc_ok).2.2.2.2.1
                      have hd_le : C.gcd v ≤ (subsetDmaxTable n).getD (n - C.card) 1 :=
                        gcd_le_subsetDmax_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
                        (hshare_fn M_th2 hMth_pos) hwc_ok
                    | wComplPdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                        rw [hj_eq_adv] at hs2_branch
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hs2_branch
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          exact hs2_branch.2.2.2.2.2.1
                        exact stage2_wCompl_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                          facs hfacs_pdd hdvd_pdd C rfl hW_lo
                          (hshare_fn M_th2 hMth_pos) hB0_log hs2_branch
                    | coloopComplement =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessIgnition.check, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨hC_eq, hsj⟩
                      rw [hj_eq_adv] at hC_eq hsj
                      have hge := coloopSet_card_ge_of_rank_one_max_card (by omega) Vj hVj_props.2.1
                        C hC_eq hC_rk
                      omega
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    -- Step 6: Induct through optional per-cell descending-`B` `rounds` then final `c.steps`!
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp =>
        simp only [effBPrior, Rat.cast_min]
        exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundIgnition) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsIgnition c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower pddCtx rppTable c.initStage c.steps bPriorCur rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbPrior hfinal
        unfold checkQuarticLadderRoundsIgnition at hfinal
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbPrior hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hfinal
      | cons rd rest ih =>
        intro bPriorCur hbPrior hrd_rest
        unfold checkQuarticLadderRoundsIgnition at hrd_rest
        simp only [Bool.and_eq_true] at hrd_rest
        rcases hrd_rest with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge
          push Not at hge
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbPrior hge
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hlt_min : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]
          exact lt_min hbPrior hlt_mid
        exact ih (min bPriorCur rd.B_mid) hlt_min hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

/-- Refute a counterexample inside a single verified `WIntervalChainIgnition`. -/
private theorem interval_contradiction_ignition {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (htailGe : TailGeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailGeCtx)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {iv : WIntervalChainIgnition}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainIgnition at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverIgnition at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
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
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm Vj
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
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_ignition hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior_glob hlog_lb
        htailLe htailGe hpdd hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · -- Explicit `R > r_hi` overflow branch (`r = r_hi`, `det ≤ (maxOddLe n)^r_hi`)
    have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)),
          ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_ignition hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe htailGe hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

/-- Refute a counterexample across a telescoping `WTailLayerIgnition` cascade on `[regLo, regHi]`. -/
private theorem tailLayers_contradiction_ignition {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {regLo regHi : ℚ}
    (hW_lo : (regLo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (regHi : ℝ)) :
    ∀ (layers : List WTailLayerIgnition) (tailLeCtx : Option (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx layers = true →
      False
  | [], _, _, _, hchk => by simp [checkWTailLayersIgnition] at hchk
  | layer :: rest, tailLeCtx, hsn_opt, htailLe, hchk => by
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
    have hW_effHi : totalWQuartic u ≤ ((effRegHi regHi tailLeCtx : ℚ) : ℝ) := by
      cases tailLeCtx with
      | none => exact hW_hi
      | some sw =>
        rcases sw with ⟨s, wc⟩
        simp only [effRegHi, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact le_min hW_hi (totalWQuartic_le_of_tailLe hu k₀ hsn_opt htailLe)
    unfold checkWTailLayersIgnition at hchk
    by_cases hs0 : layer.s_ge = 0
    · simp only [hs0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo hW_effHi with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_ignition hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
        hB_scen hprior_glob hlog_lb htailLe (tailGeCtx := none) trivial hpdd hI_lo hI_hi (hall iv hiv_mem)
    · simp only [hs0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨_, hsn_ge, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
      rcases tailGe_or_tailLe n layer.s_ge u k₀ (layer.w_ge : ℝ) with hge | hle
      · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo hW_effHi with ⟨I, hI_map, hI_lo, hI_hi⟩
        rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
        have hw_halfR : (layer.w_ge : ℝ) ≤ 1 / 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hw_half
          push_cast at h; exact h
        have htailGe : TailGeValid u k₀ (some (layer.s_ge, layer.w_ge)) :=
          ⟨hsn_ge, by exact_mod_cast hw0, hw_halfR, hge⟩
        exact interval_contradiction_ignition hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
          hB_scen hprior_glob hlog_lb htailLe htailGe hpdd hI_lo hI_hi (hall iv hiv_mem)
      · exact tailLayers_contradiction_ignition hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
          hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_ge, layer.w_ge))
          hsn_ge hle hrest

/-- **Single Global Round Soundness (Full `WRegionIgnition` with Optional `LagrangeTailCut2`):**
Given `bPrior : Option ℚ` with `hprior` (`none` on Round 0, `some B_{r-1}` on Round `r ≥ 1`),
proves **`Real.log (speedProd v : ℝ) < (B_next : ℝ)`** across ALL covering `W`-regions! -/
theorem log_speedProd_lt_of_global_round_W17Ignition_regions {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (regions : List WRegionIgnition)
    (bPrior : Option ℚ) (B_scen B_next : ℚ) (hB_scen : B_scen ≤ B_next)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hcover : checkWCoverQuartic n (regions.map fun reg => (reg.lo, reg.hi)) = true)
    (hregions : ∀ reg ∈ regions,
      checkWRegionIgnition n r_hi cap bPrior B_scen B_next pddCtx reg = true)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (B_next : ℝ) := by
  by_contra hge
  push Not at hge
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
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  exact tailLayers_contradiction_ignition hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none trivial trivial (hregions reg hreg_mem)

/-- **Single Global Round Soundness (Flat `0`-TC `List WIntervalChainIgnition`):**
Zero-TC convenience specialization of `log_speedProd_lt_of_global_round_W17Ignition_regions`. -/
theorem log_speedProd_lt_of_global_round_W17Ignition {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainIgnition)
    (bPrior : Option ℚ) (B_scen B_next : ℚ) (hB_scen : B_scen ≤ B_next)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_next none none pddCtx iv = true)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (B_next : ℝ) := by
  by_contra hge
  push Not at hge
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
  exact interval_contradiction_ignition hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge (tailLeCtx := none) trivial (tailGeCtx := none) trivial hpdd hW_lo hW_hi
    (hchains iv hiv_mem)

/-- **Multi-Round Global Descending-`B` Ladder Soundness (`log_speedProd_lt_of_globalLadder_W17Ignition`):**
Inducts across an arbitrary list of global rounds `B_0 > B_1 > ... > B_final`, proving
`Real.log (speedProd v : ℝ) < (B_final : ℝ)`! -/
theorem log_speedProd_lt_of_globalLadder_W17Ignition {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) :
    ∀ (rounds : List GlobalIgnitionRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      GlobalIgnitionLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    rcases hval with ⟨hr1, hrle, hB_scen, hcover, hregions, hrest⟩
    have hnext : Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) :=
      log_speedProd_lt_of_global_round_W17Ignition_regions hn hr1 hrle hprev cap hcap
        rd.regions bPrior rd.B_scen rd.B_round hB_scen pddCtx hcover hregions hv hprim hpdd hprior
    exact log_speedProd_lt_of_globalLadder_W17Ignition hn hprev cap hcap pddCtx B_final
      hv hprim hpdd rest (some rd.B_round) hnext hrest

private theorem lonelyRunnerPosInt_W17Ignition_ladder_core {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : GlobalIgnitionLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidIgnition v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_globalLadder_W17Ignition hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- **Flagship Multi-Round Global Ladder Endpoint 1 (`lonelyRunnerPosInt_W17Ignition_ladder_uncond`):**
Universal (`∀ n ≥ 3`), pure-kernel (`[propext, Classical.choice, Quot.sound]`) multi-round global
descending-`B` ladder theorem combining all 4 Stage-0/Stage-2 ignition levers (`L5b` Coloop-Complement,
`L5a` `W`-Complement, global `B`-ladder, `a`-coupled `oddHadamardCap` + optional `LagrangeTailCut2`)! -/
theorem lonelyRunnerPosInt_W17Ignition_ladder_uncond {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ)
    (hladder : GlobalIgnitionLadderValid n cap none B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_W17Ignition_ladder_core hn hprev cap hcap rounds B_target none hladder
    (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Flagship Multi-Round Global Ladder Endpoint 2 (`lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond`):**
Universal (`∀ n ≥ 3`), pure-kernel prime-certificate multi-round global ladder endpoint enabling
ALL 8 Stage-2 witnesses (`dmax`, `pdd`, `rhoT3wDmax`, `rhoT3wPdd`, `pddLadder`, `wComplDmax`,
`wComplPdd`, `coloopComplement`), `.vor2D` + `.hkz3`, `.grid` + `.tang`, optional `LagrangeTailCut2`,
and ZERO `hcell` / ZERO `hcone`! -/
theorem lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_W17Ignition_ladder_core hn hprev cap hcap rounds B_target
    (some (pc.primes.prod, facs)) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩⟩

/-- **Flagship Multi-Round Global Ladder Endpoint 3 (`lonelyRunnerPosInt_W17Ignition_ladder_primeCert_noImproper_uncond`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_W17Ignition_ladder_primeCert_noImproper_uncond {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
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
  refine lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond hn hprev cap hcap rounds
    B_target pc facs hprime hfacs hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

/-- Single-round flat-chain convenience endpoint (`0`-TC, general `hlog_lb`). -/
theorem lonelyRunnerPosInt_W17Ignition_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainIgnition)
    (B_target B_scen : ℚ) (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainIgnition n r_hi cap none B_scen B_target none none none iv = true)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_global_round_W17Ignition hn hr_hi1 hr_hi_le hprev cap hcap
    chains none B_scen B_target hB_scen none hcover hchains hv hprim_gcd trivial trivial
  linarith [hlog_lb v hv hprim]

/-- Single-round flat-chain convenience endpoint (`0`-TC, `W17QuarticPrimeCert`). -/
theorem lonelyRunnerPosInt_W17Ignition_primeCert_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainIgnition)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainIgnition n r_hi cap none B_scen B_target none none (some (pc.primes.prod, facs)) iv = true)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_global_round_W17Ignition hn hr_hi1 hr_hi_le hprev cap hcap
    chains none B_scen B_target hB_scen (some (pc.primes.prod, facs)) hcover hchains hv hprim_gcd
    ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩ trivial
  linarith

/-- Single-round flat-chain convenience endpoint (`0`-TC, `W17QuarticPrimeCert` + `PrimeGate`). -/
theorem lonelyRunnerPosInt_W17Ignition_primeCert_noImproper_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainIgnition)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainIgnition n r_hi cap none B_scen B_target none none (some (pc.primes.prod, facs)) iv = true)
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
  refine lonelyRunnerPosInt_W17Ignition_primeCert_uncond hn hr_hi1 hr_hi_le hprev cap hcap chains
    B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end IgnitionSoundness

/-! ## §7  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsIgnition

theorem smoke_oddHadamardCap_values :
    oddHadamardCap 19 0 0 = 0 ∧
    oddHadamardCap 19 12 18 = 17 ^ 12 ∧
    oddHadamardCap 19 12 19 = 19 ^ 12 ∧
    oddHadamardCap 20 13 20 = 19 ^ 13 := by
  decide +kernel

theorem smoke_checkStage2WComplEtaQ_both :
    checkStage2WComplEtaQ 18 16 2 16 1 3 (7 / 2) (1 / 100) (etaVor2D 2) = true ∧
    checkStage2WComplEtaQ 18 16 2 16 1 3 (7 / 2) (1 / 100) 1 = true := by
  decide +kernel

theorem smoke_checkStage2WComplPddRowEtaQ_both :
    let row : Stage2RhoT3wPddRow := ⟨10, 7, 1, 1, 10⟩
    checkStage2WComplPddRowEtaQ 18 16 2 16 100 [(2, 1)] 3 (7 / 2) (1 / 1000) (etaVor2D 2) 6 row = true ∧
    checkStage2WComplPddRowEtaQ 18 16 2 16 100 [(2, 1)] 3 (7 / 2) (1 / 1000) 1 6 row = true := by
  decide +kernel

theorem smoke_checkWSubCoverQ :
    checkWSubCoverQ (1 / 2) (9 / 4) [(1 / 2, 1), (1, 9 / 4)] = true ∧
    checkWSubCoverQ (9 / 4) (1001 / 1000) [] = true := by
  decide +kernel

theorem smoke_witness_coloopComplement_and_wCompl :
    QuarticStage2WitnessIgnition.coloopComplement.check .vor2D 18 16 6 11 2 100 1 1 3 (7 / 2) (1 / 100) 500 500 none = true ∧
    QuarticStage2WitnessIgnition.coloopComplement.check .vor2D 18 16 6 11 2 100 2 1 3 (7 / 2) (1 / 100) 500 500 none = false ∧
    (QuarticStage2WitnessIgnition.wComplDmax 16).check .vor2D 18 16 6 11 2 100 1 1 3 (7 / 2) (1 / 10000) 500 500 none = true := by
  decide +kernel

theorem smoke_checkRppS0TangQ_ok :
    checkRppS0TangQ 18 2 (1 / 19) (1 / 60) 3 (7 / 2) = true := by
  decide +kernel

end SmokeTestsIgnition

end LonelyRunner.QuarticIgnitionBridge
