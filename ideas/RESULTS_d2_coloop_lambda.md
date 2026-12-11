# Wave D2 Formalization Report: Universal `Coloop λ-Shift R++` (`LonelyRunner.Sieve.ColoopLambdaShift`)

**Agent:** `d2-coloop-lambda-lean`  
**Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)  
**Owned Files (Brand-New Additive Module Only — Zero Existing Lean Files Edited):**
- `LonelyRunner/Sieve/ColoopLambdaShift.lean`
- `ideas/RESULTS_d2_coloop_lambda.md`

**Build & Axiom Status:**
- `lake build LonelyRunner.Sieve.ColoopLambdaShift`: **PASS** (`0` errors, `0` warnings, `18320` jobs)
- `sorry` / `native_decide` / custom `axiom`: **`0`**
- `#print axioms` on all 27 exported flagship theorems: strictly **`[propext, Classical.choice, Quot.sound]`**

---

## 1. Summary of Formalized Theorems (`LonelyRunner.ColoopLambdaShift`)

`LonelyRunner/Sieve/ColoopLambdaShift.lean` formalizes **Breakthrough #1 (`Coloop λ-Shift R++`)** from `ideas/RESEARCH_d1_rpp_geometry_5nats.md` §3 completely generically for **any** positive speed-weight metric `q : Fin n → ℝ` (`0 < q k ≤ Q_max`, `w_k = v_k² / q_k`).

### §1. Linear Time-Shift `T_λ`, Shifted Leverage `h̃_k`, & Coordinate Rounding

- **Core definitions:**
  - `restrictVec (A : Finset (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ`
  - `coordWeight (q v : Fin n → ℝ) (k : Fin n) : ℝ := (v k) ^ 2 / q k`
  - `subsetWeight (q v : Fin n → ℝ) (A : Finset (Fin n)) : ℝ := ∑ k ∈ A, coordWeight q v k`
  - `coloopShiftTime (q v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) (y : Fin n → ℝ) : ℝ := lam * wInner q y (restrictVec F v) / subsetWeight q v F`
  - `coloopShiftMap (q v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` (`y ↦ y - coloopShiftTime q v F lam y • v`)
  - `shiftedDualVec (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) (k : Fin n) : EuclideanSpace ℝ (Fin n)`
  - `shiftedLeverage (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) (k : Fin n) : ℝ`
    defined basis-independently as `‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection (shiftedDualVec q hq v F lam k)‖ ^ 2`.
- **Key theorems:**
  - `shiftedLeverage_zero`: at `λ = 0`, `shiftedLeverage q hq V v F 0 k = leverageScore q hq (V ⊓ wOrthogonal q v) k`.
  - `shiftedLeverage_smul`: positive/nonzero scale invariance in `v` (`shiftedLeverage q hq V (c • v) F lam k = shiftedLeverage q hq V v F lam k` for `c ≠ 0`), enabling seamless switching between raw integer speeds `v_k` and normalized speeds `u_k = v_k / v_{k₀}`.
  - **`shiftedRounding_of_coloopSplit`**: for every `y ∈ V ⊓ wOrthogonal q v` and `k : Fin n`,
    `|coloopShiftMap q v F lam y k| ≤ Real.sqrt (wNormSq q y) * Real.sqrt (q k * shiftedLeverage q hq V v F lam k)`.
  - **`shiftedRounding_projOff`**: for `v, y ∈ V`, setting `y_perp = wProjOff q v y` and `τ' = wInner q y v / wNormSq q v + coloopShiftTime q v F lam y_perp`, gives `coloopShiftMap q v F lam y_perp = y - τ' • v` and `|y k - τ' * v k| ≤ Real.sqrt (wNormSq q y_perp) * Real.sqrt (q k * shiftedLeverage q hq V v F lam k)`.

### §2. Three-Piece Orthogonal Decomposition & Theorem 3.2 Exact Identities

- **Subspaces & cross-coupling vector:**
  - `coloopCoordSubspace (S : Finset (Fin n))` (`ℝ^S`)
  - `nonColoopOrthSubspace q V v S := contractSubspace V S ⊓ wOrthogonal q (restrictVec Sᶜ v)` (`L_F`)
  - `coloopOrthSubspace q v S := coloopCoordSubspace S ⊓ wOrthogonal q (restrictVec S v)` (`L_S`)
  - `crossCouplingVec q v S := √(W_F W_S / W) • ((1 / W_F) • v_F - (1 / W_S) • v_S)` (`u_*`)
- **Flagship theorems:**
  - **`coloopSplit_orthogonal_decomp`**: proves `L_F ≤ L_j`, `L_S ≤ L_j`, `u_* ∈ L_j`, `wNormSq q u_* = 1`, pairwise `wInner q`-orthogonality of `(L_F, L_S, u_*)`, and exact spanning `∀ y ∈ L_j, ∃ yF ∈ L_F, ∃ yS ∈ L_S, ∃ α : ℝ, y = yF + yS + α • u_*`.
  - **`shiftedLeverage_mem_compl`** & **`shiftedLeverage_mem_compl_eq_sub`**: for every `k ∈ F = Sᶜ`,
    `h̃_k = h_k(L_F) + (1 - λ)² (w_k / W_F) (1 - W_F / W) = h_k(V_F) - w_k / W - (1 - (1 - λ)²)(1 / W_F - 1 / W) w_k`.
  - **Theorem 3.2(1) — `sum_shiftedLeverage_subset_le`**: for every `H ⊆ F = Sᶜ`,
    `∑_{k ∈ H} h̃_k = ∑_{k ∈ H} h_k(L_F) + (1 - λ)² (W_H / W_F) (1 - W_F / W) ≤ min(matroidRank V H - W_H / W_F, j - s) + (1 - λ)² (W_H / W_F) (1 - W_F / W)`.
  - **Theorem 3.2(1') — `sum_shiftedLeverage_compl_eq`**: on the binding edge `H = F = Sᶜ`,
    `∑_{k ∈ F} h̃_k = (j - s) + (1 - λ)² (1 - W_F / W)`.
  - **Theorem 3.2(2) — `shiftedLeverage_le_one_sub_weight_div` & `shiftedLeverage_le_one_on_compl`**: for every `λ ∈ [0, 1]` and `k ∈ F = Sᶜ`,
    `h̃_k ≤ 1 - w_k / W ≤ 1` (preserving `L3+` parallel-partner contraction verbatim!).
  - **Theorem 3.2(3) — `shiftedLeverage_mem_coloop`**: for every coloop `i ∈ S`,
    `h̃_i = 1 + w_i * (λ² / W_F - (1 - λ)² / W)`.
  - **Theorem 3.2(4) — `coloop_leverage_mono_bound`**: single worst-case check at `w = w_cap` (`r² q_cap ≤ rhs` and `r² q_cap (1 + w_cap α_hi) ≤ rhs`) implies `r² q_i (1 + w_i (λ² / W_F - (1 - λ)² / W)) ≤ rhs` for all `w_i ∈ [0, w_cap]`, `q_i ≤ q_cap`, `W ∈ (0, W_hi]`, `W_F ≥ wfLo`.

### §3. `theorem_G_T3w_coloopLambda` & `rpp_closure_of_coloopLambda`

- `shiftedFlagMargin q hq V v S lam g R_δ k`: `1` on `S`, `2g + 2 R_δ √(q_k h̃_k)` outside `S`.
- **`theorem_G_T1_coloopLambda_at_point`**: pointwise shifted Theorem G (T1) for arbitrary positive `q` and arbitrary `λ`.
- **`theorem_G_T3w_coloopLambda`** & **`theorem_G_T3w_coloopLambda_of_L3_plus`**: generalizes `WeightedRounding.theorem_G_T3w` and `TorusRpp.theorem_G_T3w_of_L3_plus` to arbitrary `q` (`0 < q k ≤ Q_max`) and `λ ∈ [0, 1]` while preserving `L3+` contraction `√Q_max * R_δ ≤ ML - g` on any parallel class `C ⊆ Sᶜ`.
- **`rpp_closure_of_coloopLambda`**: full unconditional `R++` + `L3+` coloop closure for integer-spanned `(j + 1)`-dimensional subspaces `V ∋ v` (`1 ≤ j ≤ n - 2`, handling both `S.card = j` and `S.card < j`), accepting an existential `∃ λ ∈ [0, 1]` per `W_F` and outputting either `False` or a Stage-2-eligible rank-1 parallel class `C ⊆ Sᶜ` (`2 ≤ C.card ≤ n - j`, `matroidRank V C = 1`, `¬ (√Q_max * R_δ ≤ 1 / (C.card + 1) - 1 / (n + 1))`).

### §4. Zero-`Real.sqrt` Rational Per-Cell `λ_m` Checker & Pure-Kernel Soundness

- **Metric-agnostic rational interface (ready for BOTH `CubeSharpCore` and `QuarticSharpCore`):**
  - `structure MetricUpperQ` (`Q_max : ℚ`, `w_max : ℚ`, `qUp : ℚ → ℚ`)
  - `structure MetricUpperSound (M : MetricUpperQ) (q_fn : ℝ → ℝ)` (8 clean axioms satisfied directly by `CubeSharpCore.qCubeOfWUpQ` for `Mix(.60, 1/3)` and `QuarticSharpCore` for `Mix(.50, 1/4)`)
  - `structure ColoopWfCell` (`wfLo wfHi lam : ℚ`)
- **Computable `Bool` checkers (`decide +kernel` compatible, zero `Real.sqrt`, zero singularity at `wfLo = 0`):**
  - `coloopAlphaQ`, `qSumUpperQ`, `qHSubcellUpperQ`, `interLevUpperQ`
  - `checkColoopLambdaInterSubcellQ`, `checkColoopLambdaInterPairQ`
  - **`checkColoopLambdaCellQ`** (coloop monotonicity + edge `H = F` + uniform `M_H`-subcell interior `H ⊂ F`)
  - `checkCellsCoverAuxQ`, `checkCellsCoverQ`, `checkColoopLambdaCaseQ`, **`checkColoopLambdaRowQ`**
- **Soundness & end-to-end bridges:**
  - `exists_cell_of_checkCellsCoverQ`, `sum_q_le_qSumUpperQ`, `sum_q_le_qHSubcellUpperQ`, `sum_shiftedLeverage_le_interLevUpperQ`
  - `checkColoopLambdaInterPairQ_sound`
  - **`checkColoopLambdaCellQ_sound`**
  - **`checkColoopLambdaRowQ_sound`**
  - **`rpp_closure_of_checkColoopLambdaRowQ`**: connects `decide +kernel`-verified `checkColoopLambdaRowQ` tables (plus `s = 0` unshifted bound) directly into `rpp_closure_of_coloopLambda`.
- **Kernel `decide +kernel` smoke tests included in module:**
  - `smoke_checkColoopLambdaCellQ_cube` (`Mix(.60, 1/3)`, `n = 17, j = 6, s = 5, r = 1/15, λ = 3/4` → `true`)
  - `smoke_checkColoopLambdaCellQ_cube_unshifted_fails` (same cell at `λ = 0` → `false`, kernel proof of strict gain!)
  - `smoke_checkColoopLambdaCellQ_quartic` (`Mix(.50, 1/4)`, `n = 17, j = 6, s = 5, r = 1/16, λ = 3/4` → `true`)
  - `smoke_checkColoopLambdaRowQ_quartic` (complete 2-case Case A + Case B row on `Mix(.50, 1/4)`, including `wfLo = 0, λ = 0` cell and positive `W_F` cells with `λ = 1/2, 3/4` → `true`).

---

## 2. Wave D3 Instantiation Guide (`Mix(.60, 1/3)` & `Mix(.50, 1/4)`)

To instantiate `ColoopLambdaShift` for either metric in Wave D3, supply one `MetricUpperQ` + `MetricUpperSound` pair:

1. **`Mix(.60, 1/3)` (`CubeSharpCore`):**
   - `Q_max := 5 / 3`, `w_max := 3 / 5`, `qUp := CubeSharpCore.qCubeOfWUpQ M_grid`
   - `q_fn := CubeRootMetricW.speedWeightCube`
   - All 8 fields of `MetricUpperSound` discharge immediately from `speedWeightCube_pos`, `speedWeightCube_le_qMax`, `rppWCube_bounds`, `speedWeightCube_one`, `rppWCube_one`, `speedWeightCubeT_le_qCubeOfWUpQ`, and `sum_speedWeightCube_le_card_mul_of_avg`.
2. **`Mix(.50, 1/4)` (`QuarticSharpCore`):**
   - `Q_max := 2`, `w_max := 1 / 2`, `qUp := qQuarticOfWUpQ M_grid` (`q(t) = 1 + t`, `w(t) = t^8 / (1 + t)`)
   - `q_fn := speedWeightQuartic`
   - Same 8 fields of `MetricUpperSound` plug verbatim into `checkColoopLambdaRowQ_sound` and `rpp_closure_of_checkColoopLambdaRowQ`.

---

## 3. Exact Verification Transcript

### Build (`lake build LonelyRunner.Sieve.ColoopLambdaShift`)
```text
$ lake build LonelyRunner.Sieve.ColoopLambdaShift
Build completed successfully (18320 jobs).
```
- Exit code: `0`
- Warnings / errors: `0`

### Axiom Audit (`#print axioms`)
```text
'LonelyRunner.ColoopLambdaShift.shiftedRounding_of_coloopSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.shiftedRounding_projOff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.coloopSplit_orthogonal_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.shiftedLeverage_mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.shiftedLeverage_mem_compl_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.shiftedLeverage_le_one_sub_weight_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.shiftedLeverage_le_one_on_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.shiftedLeverage_mem_coloop' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.sum_shiftedLeverage_subset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.sum_shiftedLeverage_compl_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.coloop_leverage_mono_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.theorem_G_T1_coloopLambda_at_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.theorem_G_T3w_coloopLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.theorem_G_T3w_coloopLambda_of_L3_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.rpp_closure_of_coloopLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.exists_cell_of_checkCellsCoverQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.sum_q_le_qSumUpperQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.sum_q_le_qHSubcellUpperQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.sum_shiftedLeverage_le_interLevUpperQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.checkColoopLambdaInterPairQ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.checkColoopLambdaCellQ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.checkColoopLambdaRowQ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.rpp_closure_of_checkColoopLambdaRowQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.smoke_checkColoopLambdaCellQ_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.smoke_checkColoopLambdaCellQ_cube_unshifted_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.smoke_checkColoopLambdaCellQ_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.ColoopLambdaShift.smoke_checkColoopLambdaRowQ_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
