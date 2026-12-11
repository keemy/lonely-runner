# Campaign D Wave D3 Results: Unified Pure-Kernel `QuarticColoopBridge.lean` (`Mix(.50, 1/4)` + `Coloop λ-Shift` + `2D-Block Voronoi` + Stage-2 `Lagrange-(C, E')`)

**Agent:** `d3-quartic-bridge-lean`  
**Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)  
**Strictly Owned New Files:**
- `LonelyRunner/Sieve/QuarticColoopBridge.lean` (2,971 lines, 49 public declarations)
- `ideas/RESULTS_d3_quartic_bridge.md`

**Hygiene & Audit Summary:**
- `lake build LonelyRunner.Sieve.QuarticColoopBridge`: **PASS** (`18388` jobs, `10s`, **`0` errors**, **`0` warnings**).
- `0` `sorry`, `0` `native_decide`, `0` `admit`, `0` custom `axiom`s.
- `#print axioms` on all **35 exported theorems** (29 bridge/soundness/endpoint theorems + 6 `decide +kernel` smoke tests): strictly `[propext, Classical.choice, Quot.sound]`.
- Zero edits to any existing Lean/Rust/`fleet.db` file.

---

## 1. Module Architecture & Exact Exported Signatures (`LonelyRunner.QuarticColoopBridge`)

Imports: `Mathlib`, `LonelyRunner.Sieve.ColoopLambdaShift`, `LonelyRunner.Sieve.QuarticSharpCore`, `LonelyRunner.Sieve.Voronoi2DPooling`, `LonelyRunner.Sieve.FlagDispatch`, `LonelyRunner.Sieve.PrimeGate` (deliberately avoids importing the 29k-line `StagedCells.lean`).

### §1  `ColoopLambdaShift` Instantiation for `QuarticSharpCore` (`Mix(.50, 1/4)`)

Instantiates `ColoopLambdaShift.MetricUpperQ` & `MetricUpperSound` with `Q_max = 2`, `w_max = 1/2`, and `qUp = qQuarticOfWUpQ M`, and adds a pure-rational `s = 0` unshifted R++ checker + unified all-`s` (`0 ≤ s < j`) level checker:

- `def quarticMetricUpperQ (M : ℕ) : MetricUpperQ` — `⟨2, 1 / 2, qQuarticOfWUpQ M⟩`.
- `theorem quarticMetricUpperSound {M : ℕ} (hM : 0 < M) : MetricUpperSound (quarticMetricUpperQ M) speedWeightQuartic`.
- `theorem coloopLambda_quartic_sound {n j s ρmin M_H M : ℕ} (hM : 0 < M) ...` — specializes `ColoopLambdaShift.checkColoopLambdaRowQ_sound` directly to `quarticMetricUpperQ M` and `speedWeightQuartic` under `W_lo ≤ totalWQuartic u ≤ W_hi`.
- `theorem rpp_closure_of_coloopLambda_quartic {n j M_H M : ℕ} (hM : 0 < M) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) ...` — specializes `ColoopLambdaShift.rpp_closure_of_checkColoopLambdaRowQ` to `Mix(.50, 1/4)` (`Q_max = 2`).
- `def checkRppS0QuarticQ (n j M_H M : ℕ) (g r W_lo W_hi : ℚ) : Bool` & `theorem checkRppS0QuarticQ_sound` — pure-rational `s = 0` (`coloopSet V = ∅`, unshifted `λ = 0`) R++ verifier checking both the full-rank `ρ = j + 1` (`∑ h_k = j`) bound and every proper-flat `(k, ρ)` pair (`2 ≤ ρ ≤ j`, `1 ≤ k ≤ min (n - 1) (n + ρ - (j + 2))`) across `M_H` uniform `W_G`-subcells.
- `structure ColoopQuarticLevelCert` + `def checkRppColoopQuarticLevelQ (n j M_H M : ℕ) (r W_lo W_hi : ℚ) (cert : ColoopQuarticLevelCert) : Bool` + `theorem rpp_closure_of_checkRppColoopQuarticLevelQ` — unified single-call all-`s` (`0 ≤ s < j`) R++ closure requiring zero manual `hs0` proof in Wave D4.

### §2  Exact 1-Variable Calculus `H_W` + `Voronoi2DPooling` + `RelationRankTierB` + Universal `cap` Interface

- `theorem theorem_G_T1_vor2d_quartic_of_gs` — specializes `Voronoi2DPooling.theorem_G_T1_voronoi2d_of_gs` to `speedWeightQuartic` (`0 < q_k ≤ 2`).
- `theorem sectionBoundHoldsVor2D_of_projected_covol_directWQuartic` — connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`, `Hkz3Pooling` (`3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`), 2D-Block Voronoi prefix covering (`tVor j ≤ dpVorPrefix t j`), and a `DirectW` shape bound (with `totalWQuartic u' = totalWQuartic u`) into `Voronoi2DPooling.SectionBoundHoldsVor2D v r m X tVor` (which feeds directly into `checkCellRowVor2D` and 7-candidate `ρ`-swept PAV lower envelopes via `log_speedProd_lt_of_checkCellRowVor2D`).
- `theorem sectionBoundHoldsVor2D_of_projected_covol_schurWQuartic` — Schur-W counterpart via `FlagGeometry.det_gram_schur_bound`.
- One-call exact 1-variable calculus wrappers wiring `QuarticSharpCore`'s `QuarticCalcPosCert`/`QuarticCalcNegCert`:
  - `sectionBoundHoldsVor2D_of_quarticCalcPos` (wires `direct_W_quartic_pos_of_calc`)
  - `sectionBoundHoldsVor2D_of_quarticCalcNeg` (wires `direct_W_quartic_neg_of_calc`)
  - `sectionBoundHoldsVor2D_of_schurQuarticCalcPos` (wires `schur_W_jensen_quartic_pos_of_calc`)
  - `sectionBoundHoldsVor2D_of_schurQuarticCalcNeg` (wires `schur_W_jensen_quartic_neg_of_calc`)
- Optional `RelationRankTierB` `w = 1/2` clearance (`n = 15, 16`):
  - `theorem half_mul_euclid_le_wNormSq_quartic` — exact `1/2 = 1/Q_max` Euclidean-to-quartic norm transfer `(1/2) ∑ x_k² ≤ wNormSq (speedWeightQuartic ∘ u) x`.
  - `theorem log_speedProd_lt_of_rank4_tierB_15` — wires `RankFourBounds.RankFourA56.rank4_tierB_bound_15` + `checkRatLogCert 15 (1 / cTB_15QP.toRat) B cert`.
  - `theorem log_speedProd_lt_of_rank4_tierB_16` — wires `RankFourBounds.RankFourA56.rank4_tierB_bound_16` + `checkRatLogCert 16 (1 / cTB_16QP.toRat) B cert`.
- Universal relation-cell cap interface (parameterized by ANY `cap : ℕ → ℕ → ℕ`):
  - `def HasCapSound (n : ℕ) (cap : ℕ → ℕ → ℕ) : Prop`
  - `def capFromList (caps : List CellCapEntry) (fallback : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ`
  - `theorem hasCapSound_of_hasRelationCellCaps {n : ℕ} {caps : List CellCapEntry} {fallback : ℕ → ℕ → ℕ} (hcaps : HasRelationCellCaps n caps) (hfb : HasCapSound n fallback) : HasCapSound n (capFromList caps fallback)`
  - `theorem hasCapSound_min {n : ℕ} {cap₁ cap₂ : ℕ → ℕ → ℕ} (h1 : HasCapSound n cap₁) (h2 : HasCapSound n cap₂) : HasCapSound n (fun r a => min (cap₁ r a) (cap₂ r a))`

### §3  Stage-2 Closure (`Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-Coupled `th2` + PDD)

- `theorem parallel_class_prod_le_of_rank_one_quartic` — rank-1 parallel-class Cauchy–Binet covolume inequality under `speedWeightQuartic` preserving the exact basis-column product `∏ k ∈ J, (q k)⁻¹` (no naive `2^(-j)` weakening!).
- `theorem classWeightShareQuartic_le_d_sq_th2_W` — combines `parallel_class_prod_le_of_rank_one_quartic` + `QuarticSharpCore.classWeightShareQuartic_le_th2_W` to yield `classWeightShareQuartic u C ≤ (C.gcd v : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj 1 : ℝ)`.
- `theorem speedProd_sq_le_lagrange_mul_lam_pow` — connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, and `det_gram_weighted_le` at the maximizing `r`-subset `J` to the exact LHS of `QuarticSharpCore.stage2_lagrange_of_split_cert`:
  `(speedProd v : ℝ) ^ 2 ≤ ((∏ j ∈ J, q j) ^ n * (∏ i, (u i) ^ 2) / ((∏ i, q i) ^ n * W ^ n)) * (D_cell / ∏ i, t i) ^ n`.
- `def checkStage2LagrangeSplitsQ (n k r : ℕ) (W_lo W_hi rho_hi : ℚ) (isSharp : Bool) (bound : ℚ) (splitCerts : List Stage2LagrangeSplitCert) : Bool` & `theorem stage2_lagrange_all_splits_le` — checks every feasible split `r_C ∈ [r - (n - k), min r k]` (`r_E = r - r_C`) via `QuarticSharpCore.checkStage2LagrangeSplitCert`.
- `structure Stage2LagrangeDmaxRow` + `def checkStage2LagrangeDmaxRowQ` + `theorem stage2_lagrange_dmax_closed` + `theorem stage2_lagrange_dmax_closed_n` — closes any rank-1 class `C` (`C.card = k`) directly from `QuarticSharpCore.gcd_le_subsetDmax_n` (`11 ≤ n ≤ 20`) + `th2QuarticW` + `checkStage2LagrangeSplitsQ` + `checkRatLogCert 1 xU B_tgt uCert`.
- `structure Stage2LagrangePddRow` + `def checkStage2LagrangePddRowQ` + `theorem stage2_lagrange_pdd_closed` — splits at integer `Gp ≥ 2`: closes `d ≥ Gp` via Silver Lemma 3.1 (`PddWaste.pdd_log_speedProd` + `checkDvdFacs` + `log_rat_gt_of_cert_sub_lin`) and closes `d < Gp` (`d ≤ Gp - 1`) via `stage2_lagrange_dmax_closed` at `rho_hi = (Gp - 1)² * th2QuarticW`.

### §4  `checkWCoverQuartic`, `log_bound_of_cert_sub`, & Flagship Endpoint Theorems

- `def checkWCoverQuartic (n : ℕ) (intervals : List (ℚ × ℚ)) : Bool` & `theorem exists_mem_of_checkWCoverQuartic` — certifies `[1/2, n/2]` coverage for `totalWQuartic`.
- `theorem log_bound_of_cert_sub (m k c d Nnum Nden : ℕ) (B : ℚ) ... : (B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ))` — clean wrapper around `LinearMetricW.log_rat_gt_of_cert_sub_lin`.
- `structure W17QuarticPrimeCert` + `def W17QuarticPrimeCert.check`.
- **`theorem lonelyRunnerPosInt_W17Quartic_of_table`** — universal (`∀ n`) pure-kernel `LonelyRunnerPosInt n (1 / (n + 1))` endpoint parameterized by ANY `cap : ℕ → ℕ → ℕ` (`HasCapSound n cap`), `tables : List WIntervalCellsLinHkz3`, `checkWCoverQuartic`, `checkCellRowVor2D`, and any `B_target ≤ Real.log (speedProd v)` lower bound.
- **`theorem lonelyRunnerPosInt_W17Quartic_of_primeCert`** — wires `W17QuarticPrimeCert.check` (`checkPrimeCert` / `log_bound_of_cert_sub`) + `hD` + `hq` directly into `lonelyRunnerPosInt_W17Quartic_of_table`.
- **`theorem lonelyRunnerPosInt_W17Quartic_of_primeCert_noImproper`** — convenience variant discharging `hq` automatically via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ` from `∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w`.

---

## 2. Record & Table Schemas for Wave D4 Emitters (`StagedCellsW17Quartic{12..21}.lean`)

```lean
-- 1. All-s R++ level certificate (Coloop λ-Shift for s = 1..j-1; s = 0 checked automatically)
structure ColoopQuarticLevelCert where
  coloopRows : List (List ColoopWfCell × List ColoopWfCell)
-- Checked by: checkRppColoopQuarticLevelQ n j M_H M r W_lo W_hi cert = true

-- 2. Stage-2 Dmax Lagrange row (uses subsetDmaxTable n & th2QuarticW M j W_hi Fj 1)
structure Stage2LagrangeDmaxRow where
  lagBound   : ℚ
  isSharp    : Bool
  splitCerts : List Stage2LagrangeSplitCert   -- indexed by r_C - (r - (n - k)) for r_C ∈ [r-(n-k), min r k]
  lamHi      : ℚ                              -- ≥ D_cell / ∏_{i < m} t_i
  uCert      : RatLogCert                     -- checkRatLogCert 1 (lagBound * lamHi ^ n) B_tgt uCert
-- Checked by: checkStage2LagrangeDmaxRowQ n k r j M dMax W_lo W_hi Fj B_tgt row = true

-- 3. Stage-2 PDD + Lagrange row (d ≥ Gp by Silver Lemma 3.1; d ≤ Gp - 1 by Lagrange-(C, E'))
structure Stage2LagrangePddRow where
  Gp         : ℕ                              -- integer split ≥ 2
  m_c k_c c_c d_c : ℕ                         -- log_rat_gt_of_cert_sub_lin params for Gp^(k-1)*N_Q*pddBonus
  lagBound   : ℚ
  isSharp    : Bool
  splitCerts : List Stage2LagrangeSplitCert
  lamHi      : ℚ
  uCert      : RatLogCert
-- Checked by: checkStage2LagrangePddRowQ n k r j M N_Q facs W_lo W_hi Fj B0 B_tgt row = true

-- 4. Prime-list threshold certificate
structure W17QuarticPrimeCert where
  D       : ℕ
  B_cert  : ℚ
  primes  : List ℕ
  m_c k_c c_c d_c modulus : ℕ
-- Checked by: pc.check = true

-- 5. Cell-table intervals (reuses GenumCapsExtra.WIntervalCellsLinHkz3 / CellRowHkz3)
--    Covered by: checkWCoverQuartic n (tables.map fun t => (t.lo, t.hi)) = true
--    Rows checked by: t.rows.all (checkCellRowVor2D n B_scen) = true
--    (7-candidate ρ-swept PAV lower envelope encoded directly into FsNat/PsNat)
```

---

## 3. Verification Transcript

### Build (`0` errors, `0` warnings)
```text
$ lake build LonelyRunner.Sieve.QuarticColoopBridge
Build completed successfully (18388 jobs).
```

### Pure-Kernel `decide +kernel` Smoke Tests (§5 — all 6 PASS)
- `smoke_quartic_coloopLambdaRow_ok`: `checkColoopLambdaRowQ (quarticMetricUpperQ 16) 17 6 5 2 4 (1 / 18) (1 / 22) 1 (3 / 2) ... = true`
- `smoke_quartic_rppS0_ok`: `checkRppS0QuarticQ 17 3 4 16 (1 / 18) (1 / 40) 1 (3 / 2) = true`
- `smoke_checkWCoverQuartic_ok`: `checkWCoverQuartic 17 [(1 / 2, 2), (2, 5), (5, 17 / 2)] = true`
- `smoke_checkStage2LagrangeSplitsQ_ok`: `checkStage2LagrangeSplitsQ 17 15 1 1 2 (1 / 20) false 1 [smokeSplitCert0, smokeSplitCert0] = true`
- `smoke_W17QuarticPrimeCert_ok`: `smokePrimeCert.check = true`
- `smoke_checkCellRowVor2D_ok`: `checkCellRowVor2D 5 20 smokeCellRowVor2D = true`

### Hygiene & Axiom Audit
```text
$ grep -nE "\b(sorry|native_decide|admit|axiom)\b" LonelyRunner/Sieve/QuarticColoopBridge.lean
34:All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
35:and zero `native_decide`.
(0 code matches; doc-comment only)

$ lake env lean --stdin   # #print axioms on all 35 exported theorems
'LonelyRunner.QuarticColoopBridge.quarticMetricUpperSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.coloopLambda_quartic_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.rpp_closure_of_coloopLambda_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.checkRppS0QuarticQ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.rpp_closure_of_checkRppColoopQuarticLevelQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.theorem_G_T1_vor2d_quartic_of_gs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.sectionBoundHoldsVor2D_of_projected_covol_directWQuartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.sectionBoundHoldsVor2D_of_projected_covol_schurWQuartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.sectionBoundHoldsVor2D_of_quarticCalcPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.sectionBoundHoldsVor2D_of_quarticCalcNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.sectionBoundHoldsVor2D_of_schurQuarticCalcPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.sectionBoundHoldsVor2D_of_schurQuarticCalcNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.half_mul_euclid_le_wNormSq_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.log_speedProd_lt_of_rank4_tierB_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.log_speedProd_lt_of_rank4_tierB_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.hasCapSound_of_hasRelationCellCaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.hasCapSound_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.parallel_class_prod_le_of_rank_one_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.classWeightShareQuartic_le_d_sq_th2_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.speedProd_sq_le_lagrange_mul_lam_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.stage2_lagrange_all_splits_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.stage2_lagrange_dmax_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.stage2_lagrange_dmax_closed_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.stage2_lagrange_pdd_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.exists_mem_of_checkWCoverQuartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.log_bound_of_cert_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_primeCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_primeCert_noImproper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.smoke_quartic_coloopLambdaRow_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.smoke_quartic_rppS0_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.smoke_checkWCoverQuartic_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.smoke_checkStage2LagrangeSplitsQ_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.smoke_W17QuarticPrimeCert_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticColoopBridge.smoke_checkCellRowVor2D_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
```
