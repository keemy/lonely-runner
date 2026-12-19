module

public import LonelyRunner.Sieve.BaseLcmPddN3
public import LonelyRunner.Sieve.QuarticN3DeepHkz3LiftKernel

@[expose] public section

/-!
# `BaseLcm-PDD` Zero-Loss Bridge for `QuarticN3DeepHkz3LiftKernel` (`BaseLcmPddHkz3Bridge`)

Strictly additive, 100% pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `admit`, zero `native_decide`, zero `unsafe`, zero `partial`, zero warnings) bridge
connecting `LonelyRunner.BaseLcmPddN3` (`PddContextValidSem`, `stage2_witness_fused_closed_sem`,
`pddContextValidSem_of_primeCert_baseLcm`) to `LonelyRunner.QuarticN3DeepHkz3LiftKernel`
(`N3DeepHkz3ShardedLadderValid`, 3-step HKZ-3 lifts, and zero-loss pure-isotropic `Vor2D`).

Exposes:
- `log_speedProd_lt_of_n3DeepHkz3_sharded_round_sem`
- `log_speedProd_lt_of_n3DeepHkz3_sharded_ladder_sem`
- `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_sem`
- `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd`
- `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd`
- `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd_split`
- `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd_split`
-/

namespace LonelyRunner.BaseLcmPddHkz3Bridge

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.FlagGeometry LonelyRunner.TorusRpp LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus LonelyRunner.GenumCaps LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.Voronoi2DPooling LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticIgnitionBridge LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost LonelyRunner.Hkz3VoronoiN3
open LonelyRunner.Rank3FlatShiftN3 LonelyRunner.QuarticBoostN2Fusion
open LonelyRunner.QuarticN3Kernel LonelyRunner.Rank3DeepShiftN3
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticN3DeepHkz3LiftKernel
open LonelyRunner.BaseLcmPddN3

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

private theorem hgs_restrict_br {n j m : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (hm_le : m ≤ n - 1) (k : Fin j) :
    wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
      Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}) := by
  have hk := hgs ⟨k.1, by omega⟩
  refine Submodule.span_mono ?_ hk
  rintro x ⟨i, hi, rfl⟩
  have hik : i.1 < k.1 := hi
  exact ⟨⟨i.1, by omega⟩, Fin.lt_def.mpr hik, rfl⟩

private theorem sum_Iic_eq_sum_prefix_br {m : ℕ} (tSeq : Fin m → ℝ) (jIdx : Fin m) :
    ∑ i ∈ Finset.Iic jIdx, tSeq i = ∑ i : Fin (jIdx.1 + 1), tSeq ⟨i.1, by omega⟩ := by
  refine Finset.sum_bij (fun i _ => ⟨i.1, by have := Finset.mem_Iic.mp (by assumption : i ∈ Finset.Iic jIdx); omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; refine ⟨⟨b.1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)), Fin.ext rfl⟩

private theorem hgauss_restrict_br {n m j : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)) (hm : m ≤ n - 1)
    (hgauss : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) :
    ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩) := by
  intro i hi
  obtain ⟨r_i, μ, hmem, hμ, hgl⟩ := hgauss ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩ (by dsimp; omega)
  refine ⟨r_i, μ, ?_, hμ, hgl⟩
  have heq : (fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩} =
      (fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i} := by
    ext x; constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_trans hl i.isLt⟩, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_of_lt_of_le l.isLt hjm⟩, hl, rfl⟩
  rwa [heq] at hmem

set_option maxHeartbeats 1600000 in
private theorem cell_chain_contradiction_n3DeepHkz3_sem {n r m : ℕ}
    (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun c : Fin r => fun i : Fin n => (h c i : ℝ)))
    (hh_v : ∀ c : Fin r, ∑ i : Fin n, h c i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepHkz3Entry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN3DeepHkz3Entry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN3Cert}
    (hr_eq : c.r = r)
    (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (c₀ : Fin r) (l : Fin m), ∑ i : Fin n, h c₀ i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hcell_ok : checkQuarticCellChainN3DeepHkz3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  have hm_eq : n - 1 - c.r = m := by omega
  unfold checkQuarticCellChainN3DeepHkz3 at hcell_ok
  rw [hm_eq] at hcell_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hcell_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcell_ok
    rcases hcell_ok with ⟨⟨⟨⟨_, _, hm0, _, hwr, hinit_r, hinit_m, hX_posQ, hXH_ge⟩, hinit_ok⟩, hinit_Fs⟩, hrounds_ok⟩
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    let q : Fin n → ℝ := fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos _
    obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
      exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
    let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
    let tBound : Fin m → ℝ := fun jIdx =>
      match c.mode with
      | .vor2D => dpVorPrefix tSeq jIdx
      | .hkz3 => ∑ l ∈ Finset.Iic jIdx, tSeq l
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := Rat.cast_pos.mpr hX_posQ
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : 4 * (n : ℝ) ^ 2 * D_cell ≤ 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have h2 : 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hXH_ge; push_cast at h'; exact h'
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2DN3 (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2DN3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_Fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_br (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_br (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_br (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_br (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN3) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN3DeepHkz3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcok hcsat hsteps
        unfold checkQuarticStageStepsN3DeepHkz3 at hsteps
        have hle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hsteps
        have hlt := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcsat
        have h1 : (curr.B_stage : ℝ) ≤ (B_end : ℝ) := Rat.cast_le.mpr hle
        have h2 : (B_end : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr hBend
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcok hcurr_sat hsteps
        unfold checkQuarticStageStepsN3DeepHkz3 at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN3DeepHkz3 at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hall_j⟩
        have hB_curr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hB_curr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, tSeq l := hrow_prod_lb curr.row curr.B_stage hcm hcok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hj_branch := hall_j jIdx.1 jIdx.isLt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hj_branch
          rcases hj_branch with hle | hadv_branch
          · exact (Rat.cast_le.mpr hle).trans (hcurr_sat jIdx)
          · by_contra hlt_tb; push Not at hlt_tb
            cases hfind_adv : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind_adv] at hadv_branch
            | some adv =>
              simp only [hfind_adv, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              unfold checkQuarticLevelAdvanceN3DeepHkz3 at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j_eq, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                set j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := Nat.succ_pos _
                have hjm : j ≤ m := jIdx.isLt
                have hjn2 : j ≤ n - 2 := by omega
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                have hrpp_j_eq : rpp.j = j := by omega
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
                      (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (hgauss_restrict_br hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega)) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                    (rpp.isIgn = true →
                      R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ∧
                      (∀ qEff : ℝ,
                        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
                        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                      (∀ qSumEff : ℝ,
                        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1))) := by
                  cases hrpp_c : rpp with
                  | deep ed =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    cases hed : ed with
                    | n3 e3 =>
                      rw [hed] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      cases he3 : e3 with
                      | ign e0 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                        simp only [QuarticRppN3DeepHkz3Entry.checkFjBound, QuarticRppN3DeepEntry.checkFjBound,
                          QuarticRppN3Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                        have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                        have hRR : R ≤ (e0.r_rad : ℝ) := by
                          have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                            have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                          nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                        obtain ⟨C, h1, h2, h3, _, h5, hnot_pt, hnot_ed⟩ :=
                          rpp_entry_closure_boost_uncond e0 hj1 hjn2 hprev hv k₀ hmax B_int Vj
                            hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                            (tailGeListHead_valid hge) hround hrpp_ok
                        have hnot_qC : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                            ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                          intro qC hqC
                          refine hnot_pt qC (fun i hi => ?_)
                          have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                            have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                              unfold classWeightShareQuartic
                              exact div_nonneg (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                                (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                            linarith
                          nlinarith [hqC i hi, speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                        exact ⟨C, h1, h2, h3, h5, R, hR0,
                          by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                            QuarticRppN3Entry.effT3wFj] using hR_sq_Fj,
                          hnot_qC, fun _ => ⟨hR_sq_Fj, hnot_pt, hnot_ed⟩⟩
                      | n2 e2 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                        cases he2 : e2 with
                        | ign e0 =>
                          rw [he2] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                          simp only [QuarticRppN3DeepHkz3Entry.checkFjBound, QuarticRppN3DeepEntry.checkFjBound,
                            QuarticRppN3Entry.checkFjBound, QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                          have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                          have hRR : R ≤ (e0.r_rad : ℝ) := by
                            have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                              have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                            nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                            hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                            (tailGeListHead_valid hge) hround hrpp_ok
                          exact ⟨C, h1, h2, h3, h4, R, hR0,
                            by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                              QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj] using hR_sq_Fj,
                            hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                              QuarticRppN3Entry.isIgn] at h⟩
                        | aniso _ _ _ _ _ _ =>
                          rw [he2] at hmodeOk
                          have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                          have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                          have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [← hsum_eq]; exact hlt_tb
                          have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                              (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                            have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                              simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq ⟨k, by omega⟩
                            rwa [hsum_k] at hsat_k
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                            (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                            hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                            (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                            (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                            (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                          have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [he2] at hFj_ok
                            unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                              QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1
                          refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                            Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                            fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                              QuarticRppN3Entry.isIgn] at h⟩
                          rw [he2]; dsimp only [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                            QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj]
                          exact (Real.sq_sqrt (div_nonneg hFj_nn (by norm_num))).le
                        | anisoFull _ _ _ _ _ _ _ _ _ =>
                          rw [he2] at hmodeOk
                          have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                          have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                          have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [← hsum_eq]; exact hlt_tb
                          have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                              (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                            have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                              simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq ⟨k, by omega⟩
                            rwa [hsum_k] at hsat_k
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                            (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                            hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                            (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                            (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                            (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                          have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [he2] at hFj_ok
                            unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                              QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                          have heff_nn : (0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                            have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                              rw [he2]; simp [QuarticRppN2Entry.effT3wFj]
                            linarith
                          refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                            Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                            fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                              QuarticRppN3Entry.isIgn] at h⟩
                          rw [he2]; exact (Real.sq_sqrt (by rw [← he2]; linarith)).le
                      | anisoN3 j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        simp only [QuarticRppN3DeepHkz3Entry.j, QuarticRppN3DeepEntry.j, QuarticRppN3Entry.j] at hrpp_j_eq
                        subst hrpp_j_eq
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                            QuarticRppN3Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, hnot,
                          fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                            QuarticRppN3Entry.isIgn] at h⟩
                        simp only [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                          QuarticRppN3Entry.effT3wFj]
                        exact (Real.sq_sqrt (by linarith)).le
                    | anisoN3Deep j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                      rw [hed] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      simp only [QuarticRppN3DeepHkz3Entry.j, QuarticRppN3DeepEntry.j] at hrpp_j_eq
                      subst hrpp_j_eq
                      simp only [Bool.or_eq_true] at hmodeOk
                      rcases hmodeOk with hmode_hkz_b | hpure_ok
                      · have hmode_hkz : c.mode = .hkz3 := by simpa using hmode_hkz_b
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, hnot,
                          fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn] at h⟩
                        simp only [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj]
                        exact (Real.sq_sqrt (by linarith)).le
                      · have hFj_4r : step.next.row.Fs.getD jIdx.1 0 ≤ 4 * r0 ^ 2 := by
                          unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact hFj_ok.1.1.1.1.1.1.2
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_pureIso_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          B_int Vj hVj_props.1 hVj_props.2.1 hVj_props.2.2 hS_le hR0 hR_sq_Fj hFj_4r
                          hW_lo hW_hi hge hround hrpp_ok hpure_ok
                        have hR_le_eff : R ^ 2 ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4 := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        exact ⟨C, h1, h2, h3, h4, R, hR0,
                          by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj] using hR_le_eff,
                          hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn] at h⟩
                  | anisoN3DeepHkz3 j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    simp only [QuarticRppN3DeepHkz3Entry.j] at hrpp_j_eq
                    subst hrpp_j_eq
                    simp only [Bool.or_eq_true] at hmodeOk
                    rcases hmodeOk with hmode_hkz_b | hpure_ok
                    · have hmode_hkz : c.mode = .hkz3 := by simpa using hmode_hkz_b
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_br tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3DeepHkz3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_br hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        unfold QuarticRppN3DeepHkz3Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                      have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn] at h⟩
                      simp only [QuarticRppN3DeepHkz3Entry.effT3wFj]
                      exact (Real.sq_sqrt (by linarith)).le
                    · have hFj_4r : step.next.row.Fs.getD jIdx.1 0 ≤ 4 * r0 ^ 2 := by
                        unfold QuarticRppN3DeepHkz3Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact hFj_ok.1.1.1.1.1.1.2
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_pureIso_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        B_int Vj hVj_props.1 hVj_props.2.1 hVj_props.2.2 hS_le hR0 hR_sq_Fj hFj_4r
                        hW_lo hW_hi hge hround hrpp_ok hpure_ok
                      have hR_le_eff : R ^ 2 ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4 := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      exact ⟨C, h1, h2, h3, h4, R, hR0,
                        by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj] using hR_le_eff,
                        hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn] at h⟩
                rcases hC_exists with ⟨C, _, hC2, hC_le, hC_rk, R_eff, hReff0, hReff_sq, hC_not_qC, hC_boost⟩
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                have hC_le_kMax : C.card ≤ (if c.sMax < j then n - j - 1 else n - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1 hcol_Vj C hC_le hC_rk
                  · exact hC_le
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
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
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_br tSeq jIdx
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => speedWeightQuartic_le_qMax
                    ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)))
                    (t3w_fj_closed_of_check hReff0 hReff_sq ht3w_ok)
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find, Bool.and_eq_true] at hs2_branch
                    rcases hs2_branch with ⟨⟨hboostOk, hrhoOk⟩, hs2_branch⟩
                    rw [hr_eq, hj_eq_adv] at hs2_branch
                    exact stage2_witness_fused_closed_sem c.mode hn hmr hj1 hjm hprev hv hprim k₀ hmax
                      z hdet bStar hb_pos horth hgs h hh_li hh_v hh_z hD_nn hD_le hdetH_le
                      hprod_lb Vj hVj_props.2.1 hcol_Vj C hC2 hC_rk hW_lo hW_hi hB0_log hBlb
                      htailLe hge hpdd hshare_fn hReff0 hC_not_qC hReff_sq hC_boost
                      hrhoOk hboostOk hs2_branch
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundN3) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsN3DeepHkz3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPriorCur rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbCur hok
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbCur hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hok
      | cons rd rest ih =>
        intro bPriorCur hbCur hok
        unfold checkQuarticLadderRoundsN3DeepHkz3 at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge_mid; push Not at hge_mid
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbCur hge_mid
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hmin_lt : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbCur hlt_mid
        exact ih (min bPriorCur rd.B_mid) hmin_lt hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

private theorem interval_contradiction_n3DeepHkz3_sem {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {iv : WIntervalChainN3DeepHkz3}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN3DeepHkz3 at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN3DeepHkz3 at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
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
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_n3DeepHkz3_sem hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior_glob hlog_lb
        htailLe hge hpdd hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)), ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_n3DeepHkz3_sem hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n3DeepHkz3_sem {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {regLo regHi : ℚ}
    (hW_lo : (regLo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (regHi : ℝ)) :
    ∀ (layers : List WTailLayerN3DeepHkz3) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN3DeepHkz3] at hchk
  | layer :: rest, tailLeCtx, geList, hsn_opt, htailLe, hge, hchk => by
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
    have heff_hi : ∀ ctx, tailLeBoundValid n ctx → TailLeValid u k₀ ctx →
        totalWQuartic u ≤ ((effRegHi regHi ctx : ℚ) : ℝ) := fun ctx hsn htl => by
      cases ctx with
      | none => exact hW_hi
      | some sw =>
        rcases sw with ⟨s, wc⟩
        simp only [effRegHi, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact le_min hW_hi (totalWQuartic_le_of_tailLe hu k₀ hsn htl)
    unfold checkWTailLayersN3DeepHkz3 at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n3DeepHkz3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
        hB_scen hprior_glob hlog_lb htailLe hge hpdd hI_lo hI_hi (hall iv hiv_mem)
    · simp only [hs0, ite_false] at hchk
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          exact tailLayers_contradiction_n3DeepHkz3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3DeepHkz3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb (tailLeCtx := some (layer.s_cut, layer.w_cut)) hle_c hge hpdd hI_lo hI_hi (hall iv hiv_mem)
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3DeepHkz3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n3DeepHkz3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- Semantic-PDD Wave N3-W4 sharded round soundness (`log_speedProd_lt_of_n3DeepHkz3_sharded_round_sem`). -/
theorem log_speedProd_lt_of_n3DeepHkz3_sharded_round_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N3DeepHkz3ShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N3DeepHkz3ShardedRoundValid n cap pddCtx bPrior rd)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidSem v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) := by
  rcases hvalid with ⟨hr1, hrle, hB_scen, hcover, hshards⟩
  by_contra hge; push Not at hge
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  rcases List.mem_flatMap.mp hreg_mem with ⟨sh, hsh_mem, hreg_sh⟩
  have hsh_ok := hshards sh hsh_mem
  unfold N3DeepHkz3Shard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n3DeepHkz3_sem hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- Semantic-PDD Wave N3-W4 multi-round sharded ladder soundness. -/
theorem log_speedProd_lt_of_n3DeepHkz3_sharded_ladder_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidSem v pddCtx) :
    ∀ (rounds : List N3DeepHkz3ShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N3DeepHkz3ShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N3DeepHkz3ShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n3DeepHkz3_sharded_round_sem hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n3DeepHkz3_sharded_ladder_sem hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

/-- Generic semantic-PDD top-level endpoint for `N3DeepHkz3ShardedLadderValid`. -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N3DeepHkz3ShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidSem v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n3DeepHkz3_sharded_ladder_sem hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- Wave N3-W4 `BaseLcm-PDD` zero-loss top-level endpoint (`pddCtx = some (pc.primes.prod * D₀, [])`). -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ : ℕ)
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD₀_pc : D₀ ∣ pc.D)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepHkz3ShardedLadderValid n cap (some (pc.primes.prod * D₀, [])) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_n3DeepHkz3_ladder_sem hn hprev cap hcap rounds B_target
    (some (pc.primes.prod * D₀, [])) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, pddContextValidSem_of_primeCert_baseLcm hv hprime hD₀_base hD₀_pc (hq v hv hprim)⟩

/-- Wave N3-W4 `BaseLcm-PDD` zero-loss top-level endpoint with automatic `noImproper` discharge. -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ : ℕ)
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD₀_pc : D₀ ∣ pc.D)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepHkz3ShardedLadderValid n cap (some (pc.primes.prod * D₀, [])) B_target none rounds)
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
  refine lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd hn hprev cap hcap rounds B_target
    pc D₀ hprime hD₀_base hD₀_pc hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

/-- Wave N3-W4 coprime-split `BaseLcm-PDD` top-level endpoint. -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd_split {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ D_extra : ℕ) (facs_extra : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra)
    (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepHkz3ShardedLadderValid n cap (some (pc.primes.prod * D₀, facs_extra)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_n3DeepHkz3_ladder_sem hn hprev cap hcap rounds B_target
    (some (pc.primes.prod * D₀, facs_extra)) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  have hDe_dvd : D_extra ∣ speedProd v :=
    ((dvd_mul_left D_extra D₀).trans hD_pc).trans (hD v hv hprim)
  exact ⟨by linarith,
    pddContextValidSem_of_primeCert_baseLcm_split hv hprime hD₀_base hD_pc hcop hfacs hDe_dvd (hq v hv hprim)⟩

/-- Wave N3-W4 coprime-split `BaseLcm-PDD` `noImproper` top-level endpoint. -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd_split {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ D_extra : ℕ) (facs_extra : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra)
    (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepHkz3ShardedLadderValid n cap (some (pc.primes.prod * D₀, facs_extra)) B_target none rounds)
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
  refine lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd_split hn hprev cap hcap rounds
    B_target pc D₀ D_extra facs_extra hprime hD₀_base hD_pc hcop hfacs hB_cert hladder hD
    (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end LonelyRunner.BaseLcmPddHkz3Bridge
