module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.StagedCellsW17Sound16
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `k = 16` (`n = 15`) Runners Theorem (`SixteenRunnersW17`)

Top-level pure-kernel + audited `RustTrustV2` theorem for `k = 16` (`n = 15`, Track `G`),
with **ZERO `hcell`** and **ZERO `hcone`**:

* **Analytic / Geometry Certificate (`StagedCellsW17Sound16`):**
  100%-sound `QuarticIgnitionBridge` certificate (4-round global descending-`B` ladder,
  `r_hi = 10` odd-Hadamard overflow, per-cell hybrid `.hkz3`/`.vor2D`, 30-tangent support-capped
  `R++` `.tang` always checking `s = 0`, `L5b` Coloop-Complement, `L5a` `W`-Complement,
  Stage-0 `(20/27) * flagFdelta`, Tier-B `r = 4` dropped, `rhoT3w + PddLadder`,
  `SpecConeSound.scCapConeV3_15Full_sound` ∧ `GenumCapsDeg2Low.genumCaps15_deg2`),
  strictly `[propext, Classical.choice, Quot.sound]`.
* **Audited Prime + Prime-Power Certificate (`RustTrustV2.bundleCert_W17_k16`):**
  `61` audited mixed `TIGHT`/`EMPTY` primes `[23..509]` + `pp_gate 256` (`2^8`) from
  `proof_bundles/k16` (`D = Nat.lcm (2 ^ 8) (baseLcm 15) = 11531520`, `tree-pure` + `lr_hybrid` +
  `lr-solver`, `B_cert = 356.8299 < ln(D · ∏ Q) ≈ 359.9709`, `NO GAP`).
* **Trust Boundary:**
  - `lonelyRunnerPosInt_15_W17_of_prev` and `lonelyRunnerConjecture_16_W17_of_prev` take ONLY
    `hprev : ∀ m < 15, LonelyRunnerPosInt m (1 / (m + 1))` and
    `hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2`.
  - `#print axioms` is strictly
    `[propext, Classical.choice, Quot.sound, LonelyRunner.rustEmptyLogV2_sound, LonelyRunner.rustTightLiftLogV2_sound]`.
-/

namespace LonelyRunner

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.PddWaste
open LonelyRunner.FlagDispatch
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.StagedCellsW17Sound16

/-! ## §1  Pure-Kernel `N_Q` Monotonicity Lift for `GlobalIgnitionLadderValid` -/

section MonoNQ16

private theorem checkPddLogCertQ_mono_NQ {k N1 N2 : ℕ} {facs : List (ℕ × ℕ)} {gVal : ℕ}
    {bThresh : ℚ} {m_c k_c c_c d_c : ℕ} (hN : N1 ≤ N2)
    (h : checkPddLogCertQ k N1 facs gVal bThresh m_c k_c c_c d_c = true) :
    checkPddLogCertQ k N2 facs gVal bThresh m_c k_c c_c d_c = true := by
  unfold checkPddLogCertQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hk, hg, hd, hp1⟩, hB⟩, hpow⟩
  have hle : gVal ^ (k - 1) * N1 * pddBonusList facs k ≤ gVal ^ (k - 1) * N2 * pddBonusList facs k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  refine ⟨⟨⟨hk, hg, hd, lt_of_lt_of_le hp1 hle⟩, hB⟩, lt_of_lt_of_le hpow ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)

private theorem checkStage2LagrangePddRowEtaQ_mono_NQ {n k r j M N1 N2 : ℕ} {facs : List (ℕ × ℕ)}
    {W_lo W_hi Fj etaSq B0 B_lower : ℚ} {row : Stage2LagrangePddRow} (hN : N1 ≤ N2)
    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs W_lo W_hi Fj etaSq B0 B_lower row = true) :
    checkStage2LagrangePddRowEtaQ n k r j M N2 facs W_lo W_hi Fj etaSq B0 B_lower row = true := by
  unfold checkStage2LagrangePddRowEtaQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hk, hgp, hd, hp1, hth, hlag, hlam⟩, hB⟩, hpow⟩, hspl⟩, hcert⟩
  have hle : row.Gp ^ (k - 1) * N1 * pddBonusList facs k ≤ row.Gp ^ (k - 1) * N2 * pddBonusList facs k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  refine ⟨⟨⟨⟨⟨hk, hgp, hd, lt_of_lt_of_le hp1 hle, hth, hlag, hlam⟩, hB⟩, lt_of_lt_of_le hpow ?_⟩, hspl⟩, hcert⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)

private theorem checkPddLadderBucketsEtaQ_mono_NQ {n k r j M N1 N2 : ℕ} {facs : List (ℕ × ℕ)}
    {W_lo W_hi Fj etaSq B_lower : ℚ} (hN : N1 ≤ N2) :
    ∀ {buckets : List Stage2LagrangePddBucket} {curD gTop : ℕ},
      checkPddLadderBucketsEtaQ n k r j M N1 facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true →
      checkPddLadderBucketsEtaQ n k r j M N2 facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true
  | [], _, _, h => h
  | b :: rest, curD, gTop, h => by
    unfold checkPddLadderBucketsEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hspl⟩, hcert⟩, hrest⟩
    refine ⟨⟨⟨⟨h1, ?_⟩, hspl⟩, hcert⟩, checkPddLadderBucketsEtaQ_mono_NQ hN hrest⟩
    split_ifs at hpdd ⊢
    · exact hpdd
    · exact checkPddLogCertQ_mono_NQ hN hpdd

private theorem checkStage2WitnessIgnition_mono_NQ {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    {facs : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ} {w : QuarticStage2WitnessIgnition} (hN : N1 ≤ N2)
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) = true := by
  cases w with
  | dmax M_th2 row => exact h
  | rhoT3wDmax M_th2 => exact h
  | wComplDmax M_th2 => exact h
  | coloopComplement => exact h
  | pdd M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_NQ hN h.2⟩
  | rhoT3wPdd M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_NQ hN h.1.2⟩, h.2⟩
  | wComplPdd M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_NQ hN h.1.2⟩, h.2⟩
  | pddLadder M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, checkStage2LagrangePddLadderRowEtaQ, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ⟨⟨h.2.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_NQ hN h.2.2⟩⟩
    cases htp : row.topPdd with
    | none => simpa [htp] using h.2.1.2
    | some tc =>
      rcases tc with ⟨mT, kT, cT, dT⟩
      simp only [htp] at h ⊢
      exact checkPddLogCertQ_mono_NQ hN h.2.1.2

private theorem checkQuarticStageStepsIgnition_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} (hN : N1 ≤ N2) :
    ∀ {steps : List QuarticStageStepIgnition} {curr : QuarticStageRow},
      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N1, facs)) rppTable curr steps = true →
      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N2, facs)) rppTable curr steps = true
  | [], _, h => h
  | step :: rest, curr, h => by
    unfold checkQuarticStageStepsIgnition at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkQuarticStageStepsIgnition_mono_NQ hN h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepIgnition at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have hc := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with hmono | hadv
    · exact Or.inl hmono
    · right
      cases hf : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hf] at hadv
      | some adv =>
        simp only [hf, Bool.and_eq_true] at hadv ⊢
        refine ⟨hadv.1, ?_⟩
        have ha := hadv.2
        unfold checkQuarticLevelAdvanceIgnition at ha ⊢
        cases hr : rppTable[adv.rppIdx]? with
        | none => simp [hr] at ha
        | some rpp =>
          simp only [hr, Bool.and_eq_true, List.all_eq_true] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht3w | hs2
          · exact Or.inl ht3w
          · right
            cases hw : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hw] at hs2
            | some pw =>
              simp only [hw] at hs2 ⊢
              exact checkStage2WitnessIgnition_mono_NQ hN hs2

private theorem checkQuarticLadderRoundsIgnition_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_tgt : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepIgnition}
    (hN : N1 ≤ N2) :
    ∀ {rounds : List QuarticLadderRoundIgnition} {bPrior : ℚ},
      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_tgt
        (some (N1, facs)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_tgt
        (some (N2, facs)) rppTable initStage finalSteps bPrior rounds = true
  | [], _, h => checkQuarticStageStepsIgnition_mono_NQ hN h
  | rd :: rest, bPrior, h => by
    unfold checkQuarticLadderRoundsIgnition at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkQuarticStageStepsIgnition_mono_NQ hN h.1, checkQuarticLadderRoundsIgnition_mono_NQ hN h.2⟩

private theorem checkWIntervalChainIgnition_mono_NQ {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_tgt : ℚ} {tailLeCtx tailGeCtx : Option (ℕ × ℚ)}
    {facs : List (ℕ × ℕ)} {iv : WIntervalChainIgnition} (hN : N1 ≤ N2)
    (h : checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_tgt tailLeCtx tailGeCtx (some (N1, facs)) iv = true) :
    checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_tgt tailLeCtx tailGeCtx (some (N2, facs)) iv = true := by
  have hcell_mono : ∀ c : QuarticCellChainIgnitionCert,
      checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_tgt (some (N1, facs)) iv.hwTable iv.rppTable c = true →
      checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_tgt (some (N2, facs)) iv.hwTable iv.rppTable c = true := by
    intro c hc
    unfold checkQuarticCellChainIgnition at hc ⊢
    cases hhw : iv.hwTable[c.hwIdx]? with
    | none => simp [hhw] at hc
    | some hw =>
      simp only [hhw, Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, checkQuarticLadderRoundsIgnition_mono_NQ hN hc.2⟩
  unfold checkWIntervalChainIgnition at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => hcell_mono c (h.1.2 c hc)⟩, hcell_mono _ h.2⟩

private theorem checkWTailLayersIgnition_mono_NQ {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {facs : List (ℕ × ℕ)} {regLo regHi : ℚ} (hN : N1 ≤ N2) :
    ∀ {tailLeCtx : Option (ℕ × ℚ)} {layers : List WTailLayerIgnition},
      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N1, facs)) regLo regHi tailLeCtx layers = true →
      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N2, facs)) regLo regHi tailLeCtx layers = true
  | _, [], h => h
  | tailLeCtx, layer :: rest, h => by
    unfold checkWTailLayersIgnition at h ⊢
    split_ifs at h ⊢
    · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun iv hiv => checkWIntervalChainIgnition_mono_NQ hN (h.2 iv hiv)⟩
    · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, fun iv hiv => checkWIntervalChainIgnition_mono_NQ hN (h.1.2 iv hiv)⟩,
        checkWTailLayersIgnition_mono_NQ hN h.2⟩

private theorem checkWRegionIgnition_mono_NQ {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {facs : List (ℕ × ℕ)} {reg : WRegionIgnition} (hN : N1 ≤ N2)
    (h : checkWRegionIgnition n r_hi cap bPrior B_scen B_lower (some (N1, facs)) reg = true) :
    checkWRegionIgnition n r_hi cap bPrior B_scen B_lower (some (N2, facs)) reg = true :=
  checkWTailLayersIgnition_mono_NQ hN h

private theorem globalIgnitionLadderValid_mono_NQ {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {B_final : ℚ} (hN : N1 ≤ N2) :
    ∀ {bPrior : Option ℚ} {rounds : List GlobalIgnitionRound},
      GlobalIgnitionLadderValid n cap (some (N1, facs)) B_final bPrior rounds →
      GlobalIgnitionLadderValid n cap (some (N2, facs)) B_final bPrior rounds
  | _, [], h => h
  | _, _ :: _, ⟨h1, h2, h3, h4, hregs, hrest⟩ =>
    ⟨h1, h2, h3, h4, fun reg hreg => checkWRegionIgnition_mono_NQ hN (hregs reg hreg),
      globalIgnitionLadderValid_mono_NQ hN hrest⟩

private theorem bundleCert_W17_k16_NQ_le : NQ_15 ≤ bundleCert_W17_k16.primes.prod := by
  decide +kernel

end MonoNQ16

/-! ## §2  Standardized Top-Level `k = 16` Runner Theorems (ZERO `hcell`, ZERO `hcone`) -/

/-- **Standardized `k = 16` (`n = 15`) Positive-Integer Lonely Runner Theorem:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps15_deg2`,
`RustTrustV2.rustEmptyLogV2_sound`, and `RustTrustV2.rustTightLiftLogV2_sound`. -/
theorem lonelyRunnerPosInt_15_W17_of_prev
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound bundleCert_W17_k16.D bundleCert_W17_k16.B_cert
    bundleCert_W17_k16.primes bundleCert_W17_k16.m_c bundleCert_W17_k16.k_c
    bundleCert_W17_k16.c_c bundleCert_W17_k16.d_c bundleCert_W17_k16.modulus
    bundleCert_W17_k16_check
  refine lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (n := 15) (by omega) hprev
    capW17Sound_15 (hasCapSound_capW17Sound_15 hgen) rounds_15 B_target_15
    bundleCert_W17_k16 facs_15 bundleCert_W17_k16_check facs_15_ok bundleCert_W17_k16_B_le
    (globalIgnitionLadderValid_mono_NQ bundleCert_W17_k16_NQ_le rounds_15_valid) ?_ ?_
  · intro v hv _
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hbase : baseLcm 15 ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hv.2
    have h256 : 2 ^ 8 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k16_pp256_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    rw [← bundleCert_W17_k16_D_lcm]
    exact Nat.lcm_dvd h256 hbase
  · intro v hv _ q hq
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hq_mem : q ∈ bundleCert_W17_k16.primes := List.mem_toFinset.mp hq
    have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
    rcases bundleCert_W17_k16_mem_mixed q hq_mem with ⟨ell, hell_mem, hlog⟩ | ⟨ell, hell_mem, hlog, hQ0⟩
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_of_rustEmptyV2 hlog (by omega) hell hq_prime.pos hprev hinj hv.1 hv.2
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_sixteen_of_rustTightLiftV2 hlog hell hq_prime hQ0 hprev hinj hv.1 hv.2

/-- **Standardized `k = 16` Full Real-Speed Lonely Runner Conjecture:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps15_deg2`,
`RustTrustV2.rustEmptyLogV2_sound`, and `RustTrustV2.rustTightLiftLogV2_sound`. -/
theorem lonelyRunnerConjecture_16_W17_of_prev
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    LonelyRunnerConjecture 16 :=
  lonelyRunnerConjecture_of_posInt 15 fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m hlt
    · exact lonelyRunnerPosInt_15_W17_of_prev hprev hgen

end LonelyRunner
