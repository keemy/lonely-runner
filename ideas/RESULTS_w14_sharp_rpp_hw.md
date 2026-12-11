# Campaign A Wave 14 (W14-A): Universal (`∀ n`) Lever 2A/2B/2C/2D + Lever 5C Formalization & Audit

## 1. Executive Summary

Workstream **W14-A (`w14-sharp-rpp-hw`)** formalized and audited the three zero-enumeration universal (`∀ n`) upgrades to the `Mix(.60, 1/3)` cube-root metric pipeline (`ideas/AUDIT_campaign_a_5_10_nats.md` §3.2, §3.5, §5.1) stacked cleanly with `Voronoi2DPooling` (`ρ = 1`):

1. **Lever 2B — `R++` `k = n` Concavity Fix:** Replaced the loose `if k = n then (5/3) * n * min ρ j` fallback (`CubeRootMetricW.lean:644`) with the exact concave `W_hi`-coupled bound `min cap (phiUpNWCubeQ n ρ j M W_hi)`, proved universally for all `n` via `sum_speedWeightCube_le_card_mul_of_avg` on `Finset.univ.erase k₀`.
2. **Lever 2A — Exact 1-Variable Calculus `H_W`:** Replaced the 40-point piecewise grid (`checkBotGridOkCubePos/Neg`, `g = 40`) with `O(1)` exact 1-variable calculus certificates (`CubeCalcNegCert` / `CubeCalcPosCert`, `checkCubeBotCalculusNeg/Pos`), proving both `cb` and `ci` bounds directly via monotonicity left/right of the unique stationary point `t*` (and unimodality of the derivative `Φ` in the `λ ≥ 0` case). Eliminates `g = 40` box slack (`+0.41%..+0.43%` per coordinate) while checking in **milliseconds** (`107 ms` combined kernel type-checking for all 6 smoke proofs).
3. **Lever 5C — `W`-Coupled `PddWaste`:** Replaced the naive `(5/3)^r` `q`-product bound in `rankPrefPowNCube` with the `W_hi`-coupled bound `qProdCapW M W_hi r = (5/3) · q_cube(w⁻¹((W_hi - 3/5)/(r - 1)))^{r-1}` (AM-GM branch) and `(1/W_lo)^e · qProdNoK0CapW M W_hi (r - a) · M_n^{e-a}` (sharp branch, using `k₀ ∉ C` when `ρ_hi < 3 / (5 W_hi)`).
4. **Lever 2C/D — High-Resolution Emitter (`M = 2048, Q = 1024`, adaptive `1/80` `W`-slices):** Implemented deterministic certificate synthesis and `k = 12..21` audit in `scripts/emit_cube_sharp.py`.

### Headline Gains (Zero New Enumeration)
- **`k = 18..21` (Campaign A Frontier):** **`-1.439 / -1.554 / -1.725 / -1.931` FREE universal nats**, matching the audit forecast (`-1.45 / -1.56 / -1.73 / -1.93`) within `0.001..0.01` nats.
- **`k = 12..17` (Back-Port):** **`-0.730 / -0.812 / -0.972 / -1.073 / -1.189 / -1.302` FREE universal nats** (all 10 dimensions `k = 12..21` Stage-2 **CLOSED** with `FP_mgn < 0`).
- **Stage-2 `FP_mgn` Safety (Lever 5C):** Adds **`+0.12..+0.46` nats** of Stage-2 safety on `k = 18..21` (`FP_mgn = -5.00 / -5.36 / -4.93 / -2.92` across all `126..127` slices).

---

## 2. Owned Deliverables & Verification Status

| Artifact | Lines | Status | Verification |
|---|---:|---|---|
| `LonelyRunner/Sieve/CubeSharpCore.lean` | 4,024 | **PASS** | `lake build LonelyRunner.Sieve.CubeSharpCore`: `0` errors, `0` warnings (15s), `0` `sorry`, `0` `admit`, `0` `native_decide` |
| `scripts/emit_cube_sharp.py` | 1,115 | **PASS** | `python3 -m py_compile scripts/emit_cube_sharp.py` PASS (Python 3.9 clean); full `k = 12..21` audit + Lean smoke emitter PASS |
| `ideas/RESULTS_w14_sharp_rpp_hw.md` | — | **DONE** | Complete architecture, waterfall table, and kernel benchmark report |

### Lean 4 Architecture (`LonelyRunner/Sieve/CubeSharpCore.lean`)
Imports **only** already-landed `LonelyRunner.Sieve.CubeRootMetricW` and `LonelyRunner.Sieve.Voronoi2DPooling` (`module` + `public import` + `@[expose] public section` for Lean `v4.37.0-rc1`):

- **§1 Pure-`ℕ` `w_cube⁻¹` Grid Ceiling (`findTCeilWCube` / `qCubeOfWUpQ`):**
  - `findTCeilWCube M wNum wDen` (15-step binary search, exact for all `M ≤ 32768`), proved scale-invariant (`findTCeilWCube_congr_rat`) and unconditionally sound (`speedWeightCubeT_le_qCubeOfWUpQ`).
- **§2 Lever 2B — `R++` `k = n` Concavity Fix:**
  - `phiUpNWCubeQ`, `rppRadWCubeSharpQ`, `checkWithinNatWCubeSharp` (uses `fuel = 14` on `checkCellDyadicWCube`, supporting `M = 2048, 4096`), `rppAllOKWCubeSharpNat`, `rppPassTableFastWCubeSharpQ`.
  - Core soundness theorems: `rppPassTableFastWCubeSharpQ_sound`, `sum_sqrt_cost_sq_le_rppWCubeSharp`.
- **§3 Lever 2A — Exact 1-Variable Calculus `H_W`:**
  - `CubeCalcNegCert` / `checkCubeBotCalculusNeg` (`λ < 0`, `D ≥ 1`, `μ = ln D`):
    - `f_b'(t)` has sign `(n t)/(3 + 2t) + 3 n μ h_i(t) - 3` and `f_i'(t)` has sign `n μ h_i(t) - 1`, where `h_i(t) = t^6 (9 + 5t) / (3 + 2t)^2` is strictly increasing on `(0, ∞)` (`hiCubeR_strictMono`).
    - Degree-4/5 rational Taylor brackets (`taylorExpLoQ_le_exp`, `taylorExpNegLo_pow_le_exp_neg`) verify `μ ∈ [muLo, muHi]` and the stationary bracket `[tL, tR]`.
  - `CubeCalcPosCert` / `checkCubeBotCalculusPos` (`λ ≥ 0`, `C ≥ 1`, `λ = ln C`):
    - `ci` is exact at `t = 1` (`ci^5 C^3 ≤ 1`).
    - `f_p'(t)` has sign `Φ(t) = (n t)/(3 + 2t) - 3 - 3 n λ h_i(t)` whose derivative `Φ'(t)` has sign `1 - λ ψ(t)`, with `ψ(t) = t^5 (162 + 177t + 50t^2)/(3 + 2t)` strictly increasing on `(0, ∞)` (`psiCubeR_strictMono`).
    - Supports both **Mode 1 (`isMonoDec = true`)** (`Φ ≤ 0` on `(0, 1]`, minimum at `t = 1`) and **Mode 2 (`isMonoDec = false`)** (unique interior minimizer in `[tL, tR]` plus right endpoint `t = 1`).
  - Core theorems: `botCoordCubeCalcNeg_ge`, `botCoordCubeCalcPos_ge`, `direct_W_cube_pos_of_calc`, `direct_W_cube_neg_of_calc`, `schur_W_jensen_cube_pos_of_calc`, `schur_W_jensen_cube_neg_of_calc`.
- **§4 Lever 5C (`W`-Coupled `PddWaste`) & Unified `Mix(.60, 1/3) + Vor2D` Closure:**
  - `qProdNoK0CapW`, `qProdCapW`, `rankPrefPowN_W`, `maxCellPrefPowN_W`, `checkDmaxWitnessCellRowCubeSharpQ`, `checkPddWitnessRowCubeSharpQ`.
  - Core theorems: `prod_qCube_subset_not_mem_le_of_totalW`, `prod_qCube_subset_le_of_totalW`, `prod_u_sq_div_q_W_le_cell_amgm_cube_W`, `prod_u_sq_div_q_W_le_cell_sharp_cube_W`, `prod_u_sq_div_q_W_le_cell_r0_sharp_cube_W`.
  - **Unified Wave-15 Drop-In Endpoint:** `sectionBoundHoldsVor2D_of_projected_covol_directWCube` and `lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables` — parameterized over arbitrary `n` and any sound `RelationCap` / `Vor2D` / sharp `R++` / calculus `H_W` / `W`-coupled `PddWaste` tables so Wave 15 can plug `RelationCapsSpecCone` + deep `GenumCaps` directly into it with zero core modifications.

---

## 3. Exact `k = 12..21` Audit Waterfall (`scripts/emit_cube_sharp.py`)

Evaluated with `Mix(.60, 1/3)` + `Vor2D` (`ρ = 1`, Track `G` for `k ≥ 13`, Track `C` for `k = 12`) using existing landed caps (`caps_k12..21`, zero new enumeration):
- **S0 (Baseline):** `M = 512, Q = 256`, `1/40` fine `W`-slices, `g = 40` piecewise `H_W`, legacy `k = n` `R++` cap, legacy `PddWaste`.
- **S1 (+Lever 2A):** Exact 1-variable calculus `H_W` (eliminating `g = 40` box slack).
- **S2 (+Lever 2B + Lever 5C):** Adds `R++` `k = n` concavity fix + `W`-coupled `PddWaste`.
- **S3 (+Lever 2C/D Full W14-A):** Upgrades to `M = 2048, Q = 1024` and adaptive `1/80` fine `W`-slices (`124..127` slices).

| `k (n)` | `S0 Base` | `S1 (+2A)` | `Δ2A` | `S2 (+2B)` | `Δ2B` | `S3 (+2CD)` | `Δ2CD` | **Total `Δ`** | `FP_leg → FP_5C` | `ΔFP_5C` | Peak Slice `FP` (`5C`) | Peak Cell @ `W` | Slices | Stage-2 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|:---:|
| `12 (11)` | `176.470` | `176.248` | `-0.222` | `175.897` | `-0.350` | **`175.740`** | `-0.157` | **`-0.730`** | `-1.874 → -2.002` | `-0.129` | `-2.014` | `[2, 4]` @ `[1.4000, 1.4125]` | `72 → 124` | **CLOSED** |
| `13 (12)` | `217.181` | `216.924` | `-0.258` | `216.516` | `-0.408` | **`216.370`** | `-0.146` | **`-0.812`** | `-1.623 → -1.643` | `-0.020` | `-1.652` | `[4, 10]` @ `[1.4000, 1.4125]` | `73 → 125` | **CLOSED** |
| `14 (13)` | `266.653` | `266.338` | `-0.315` | `265.875` | `-0.463` | **`265.681`** | `-0.195` | **`-0.972`** | `-0.856 → -0.873` | `-0.017` | `-0.896` | `[3, 5]` @ `[1.4125, 1.4250]` | `73 → 125` | **CLOSED** |
| `15 (14)` | `317.568` | `317.213` | `-0.355` | `316.709` | `-0.504` | **`316.495`** | `-0.214` | **`-1.073`** | `-0.901 → -0.921` | `-0.020` | `-0.928` | `[3, 6]` @ `[1.4375, 1.4500]` | `73 → 125` | **CLOSED** |
| `16 (15)` | `374.359` | `373.948` | `-0.411` | `373.389` | `-0.559` | **`373.170`** | `-0.219` | **`-1.189`** | `-2.473 → -2.538` | `-0.065` | `-2.602` | `[4, 6]` @ `[1.3750, 1.3875]` | `73 → 125` | **CLOSED** |
| `17 (16)` | `435.604` | `435.131` | `-0.473` | `434.531` | `-0.600` | **`434.302`** | `-0.229` | **`-1.302`** | `-2.415 → -2.481` | `-0.067` | `-2.553` | `[4, 6]` @ `[1.3875, 1.4000]` | `74 → 126` | **CLOSED** |
| `18 (17)` | `502.844` | `502.314` | `-0.530` | `501.637` | `-0.677` | **`501.405`** | `-0.232` | **`-1.439`** | `-4.883 → -5.004` | `-0.121` | `-5.069` | `[5, 7]` @ `[1.4125, 1.4250]` | `74 → 126` | **CLOSED** |
| `19 (18)` | `577.968` | `577.392` | `-0.577` | `576.663` | `-0.729` | **`576.414`** | `-0.248` | **`-1.554`** | `-5.246 → -5.365` | `-0.118` | `-5.443` | `[6, 10]` @ `[1.4500, 1.4625]` | `74 → 126` | **CLOSED** |
| `20 (19)` | `663.799` | `663.143` | `-0.656` | `662.354` | `-0.789` | **`662.074`** | `-0.280` | **`-1.725`** | `-4.470 → -4.934` | `-0.463` | `-7.607` | `[6, 11]` @ `[1.4250, 1.4375]` | `75 → 127` | **CLOSED** |
| `21 (20)` | `756.777` | `756.039` | `-0.738` | `755.217` | `-0.823` | **`754.846`** | `-0.370` | **`-1.931`** | `-2.737 → -2.925` | `-0.187` | `-3.046` | `[6, 10]` @ `[1.4125, 1.4250]` | `75 → 127` | **CLOSED** |

---

## 4. Exact-Calculus Kernel Benchmark & Axiom Audit

### 4.1 Exact Calculus vs `g = 40` Grid Factor Comparison (`n = 18`, `k = 19`)
| Base `D` | `g = 40` Grid (`StagedCellsWCube19.lean`) | Exact Calculus (`checkCubeBotCalculusNeg`) | Relative Gain | Certificate Size |
|---:|---|---|---:|---|
| `13 / 10` | `cb = 83363/50000 = 1.66726`, `ci = 2799/2500 = 1.11960` | `cb = 167441/100000 = 1.67441`, `ci = 7027/6250 = 1.12432` | **`+0.429%` / `+0.422%`** | `1` tuple vs `40` grid pts (`40x` smaller) |
| `3 / 2` | `cb = 83713/50000 = 1.67426`, `ci = 57443/50000 = 1.14886` | `cb = 84061/50000 = 1.68122`, `ci = 115357/100000 = 1.15357` | **`+0.416%` / `+0.410%`** | `1` tuple vs `40` grid pts (`40x` smaller) |

### 4.2 Lean 4 Kernel `decide +kernel` Smoke Benchmark (`-Dprofiler=true`)
Generated via `python3 scripts/emit_cube_sharp.py --emit-lean-smoke <path>` (`n = 18, k = 19`) and verified with `lake env lean -Dprofiler=true`:
1. `smoke_rpp_sharp_k19`: `rppPassTableFastWCubeSharpQ 1024 2 2048 57 40 29 20` on all 10 `(n=18, j=1..4, s)` rows (with sharp `a_1 = 2167` at `k = n`).
2. `smoke_calc_neg_130`: `checkCubeBotCalculusNeg 18 13 10 167441 100000 7027 6250 ...`.
3. `smoke_calc_neg_150`: `checkCubeBotCalculusNeg 18 3 2 84061 50000 115357 100000 ...`.
4. `smoke_calc_pos_100`: `checkCubeBotCalculusPos 18 1 1 82547 50000 1 1 ...` (Mode 2 interior minimum).
5. `smoke_calc_pos_350`: `checkCubeBotCalculusPos 18 7 2 78597 100000 23579 50000 ...` (Mode 1 monotone decreasing).
6. `smoke_pdd_w_beats_legacy`: `rankPrefPowN_W 18 15 2048 (57/40) (29/20) (64/531441) true 6 10 < rankPrefPowNCube 18 15 (64/531441) true 6 10`.

- **Result:** All 6 `decide +kernel` theorems **PASS**.
- **Kernel Profiling:** **`107 ms`** total kernel type-checking across all 6 proofs combined (`276 ms` interpretation, `2.31 s` import, `3.67 s` total wall clock). Exact calculus `H_W` is both strictly sharper (`+0.42%`) and dramatically faster/smaller in Lean than `g = 160` grids.

### 4.3 `#print axioms` Audit (13/13 Strictly Standard)
Verified via `#print axioms` on all 13 core theorems:
- `rppPassTableFastWCubeSharpQ_sound`
- `sum_sqrt_cost_sq_le_rppWCubeSharp`
- `botCoordCubeCalcNeg_ge`, `botCoordCubeCalcPos_ge`
- `direct_W_cube_pos_of_calc`, `direct_W_cube_neg_of_calc`
- `schur_W_jensen_cube_pos_of_calc`, `schur_W_jensen_cube_neg_of_calc`
- `prod_qCube_subset_le_of_totalW`
- `prod_u_sq_div_q_W_le_cell_amgm_cube_W`, `prod_u_sq_div_q_W_le_cell_sharp_cube_W`
- `sectionBoundHoldsVor2D_of_projected_covol_directWCube`
- `lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables`

Every theorem depends strictly on **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
