# Campaign D Wave D4 Pure-Kernel Certificates (`k = 20, 21`, `n = 19, 20`)

## Executive Summary

Wave D4 (`d4-cert-k20-k21`) emits and pure-kernel verifies two new Track `G` (`baseLcm`, `D = 232,792,560`, analytic `log B` ONLY, zero `+PP`/`+Cherry`, 100% Stage-2 CLOSED) Lean 4 (`v4.37.0-rc1`) certificate modules on top of `QuarticColoopBridge.lean` (`aea4b19`), `RelationCapsSpecConeV3.lean` (`49b1c95`), and `GenumCapsW16HighR6.lean` (`f347414`):

| Module | `k` (`n`) | W16 `B_scen` | W16 `B_target` | **W17 `B_scen`** | **W17 `B_target`** | **Δ vs W16 (`B_scen` / `B_target`)** | Theorems (`bad`) | Build |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `StagedCellsW17Quartic20.lean` | `20` (`19`) | `658.4070` (`56623/86`) | `658.4276` (`1646069/2500`) | **`623.3526`** (`3116763/5000`) | **`623.3626`** (`3116813/5000`) | **`-35.0544` / `-35.0650` nats** | `3,706` (`0`) | PASS (`56m55s`, `0` warn) |
| `StagedCellsW17Quartic21.lean` | `21` (`20`) | `751.6094` (`48103/64`) | `751.6300` (`75163/100`) | **`712.6069`** (`7126069/10000`) | **`712.6169`** (`7126169/10000`) | **`-39.0025` / `-39.0131` nats** | `5,182` (`0`) | PASS (`84m57s`, `0` warn) |

**All 6 Track `G` `baseLcm` DP prime-drop milestones are cleared simultaneously:**
- **`k = 20` (`B_target = 623.3626 < 623.3698`):**
  - `p_gt_20` (`p ≥ 23`): DP `115 → 110` (**`-5` primes**, `p_max 719 → 677`, **`-44.87%`** model cost); Consec `116 → 110` (**`-6` primes**, `p_max 683 → 647`, **`-39.99%`**)
  - `p_ge_211` (`p ≥ 211`): DP `103 → 98` (**`-5` primes**, `p_max 877 → 859`, **`-37.33%`** model cost); Consec `104 → 99` (**`-5` primes**, `p_max 863 → 829`, **`-28.10%`**)
  - `p_ge_347` (`p ≥ 347`): DP `100 → 94` (**`-6` primes**, `p_max 1019 → 997`, **`-29.46%`** model cost); Consec `100 → 95` (**`-5` primes**, `p_max 997 → 967`, **`-28.50%`**)
- **`k = 21` (`B_target = 712.6169 < 712.6351`):**
  - `p_gt_21` (`p ≥ 23`): DP `129 → 123` (**`-6` primes**, `p_max 797 → 773`, **`-42.89%`** model cost); Consec `130 → 124` (**`-6` primes**, `p_max 787 → 743`, **`-41.84%`**)
  - `p_ge_211` (`p ≥ 211`): DP `117 → 111` (**`-6` primes**, `p_max 983 → 941`, **`-34.58%`** model cost); Consec `117 → 112` (**`-5` primes**, `p_max 967 → 929`, **`-35.48%`**)
  - `p_ge_401` (`p ≥ 401`): DP `111 → 106` (**`-5` primes**, `p_max 1153 → 1109`, **`-30.18%`** model cost); Consec `112 → 106` (**`-6` primes**, `p_max 1151 → 1097`, **`-28.24%`**)

---

## Strictly Owned Files

| File | Lines | Purpose |
| :--- | ---: | :--- |
| `scripts/emit_w17_quartic_k20_21.py` | `4,595` | Deterministic pure-kernel certificate synthesizer & emitter (`<= 4` workers) |
| `LonelyRunner/Sieve/StagedCellsW17Quartic20.lean` | `26,637` | Pure-kernel `k = 20` (`n = 19`) Track `G` certificates & 3 flagship endpoints |
| `LonelyRunner/Sieve/StagedCellsW17Quartic21.lean` | `36,924` | Pure-kernel `k = 21` (`n = 20`) Track `G` certificates & 3 flagship endpoints |
| `ideas/RESULTS_d4_cert_k20_21.md` | — | This report |

Zero existing Lean files, zero `tools/**` files, zero frozen files, and zero `tools/fleet/fleet.db` files were touched.

---

## Architecture & Mathematical Innovations

1. **Combined Relation-Cell Cap (`w17Cap_{19,20}`):**
   Pointwise `min(RelationCapsSpecConeV3.scCapConeV3_{19,20}, GenumCapsW16HighR6.genumCaps{19,20}_w16)`, proved sound via `hasCapSound_w17Cap_{19,20}` with exact kernel audits (`capAudit_*` and `scCapConeV3_{19,20}_audit`):
   - `k = 20` (`n = 19`): `35` `GenumCapsW16HighR6` entries + `92` `SpecConeV3` entries → `48` active `(r, a)` cells (`r ∈ {5, 6, 7, 8}`).
   - `k = 21` (`n = 20`): `40` `GenumCapsW16HighR6` entries + `100` `SpecConeV3` entries → `52` active `(r, a)` cells (`r ∈ {5, 6, 7, 8}`).

2. **Fast Pure-Kernel `O(1)` Tangent-Quadratic `Coloop λ-Shift` R++ Verifier (§2 & §4):**
   - Replaces `M_H`-subcell interior scans and `findTCeilWQuartic` calls with `30` pure-`ℕ` concave upper tangents to `q(w) = 1 + t(w)` (`quarticTangentSpecs`, dense `@ 0.02` across peak-active `t_0 ∈ [0.58, 0.90]`, `quarticTangentSpecs_ok` checked by `decide +kernel`, `[propext]` only).
   - Division-free quadratic vertex check (`checkQuadLeQ`) + `O(1)` `q ≤ 2` short-circuit (`checkTangQuadPairQ`, `checkTangEdgeQ`), proved sound into `rpp_closure_of_checkRppColoopTangLevelQ` (`[propext, Classical.choice, Quot.sound]`).
   - Adaptive `r_j` rational denominators (`50000` for `j ≤ 2`, `20000` for `j ≤ 4`, `10000` for `j ≤ 8` and peak `j ≥ 9`, `4000` off-peak `j ≥ 9`) recover `~1.5–1.7` analytic nats on low-index `F_1..F_4` with negligible kernel cost.

3. **Eliminating the Continuous `W_F → 0+` Case-B Spike via Telescoping Unmixed `LagrangeTailCut2` Cascade (§2 & §3):**
   - On `Mix(.50, 1/4)`, `q(W_F / k_F) ~ 1 + (2 W_F / k_F)^{1/8}` has infinite derivative at `0+` while `λ_max ~ W_F^{1/2}`, creating a genuine 3–14% Case-B dip in `r_j` whenever `W_F → 0+` is permitted.
   - We prove the exact unmixed two-parameter `LagrangeTailCut2` theorem (`direct_W_quartic_tailCut2_of_check`, backed by `exp_div_pow_le_max_endpoints` and `checkTailCutDirectW2Q`), which applies separate Lagrange multipliers `μ_1` on `Top = (univ \ T) \ {k_0}` (`∑_{Top} w ≤ W - 1/2`) and `μ_2` on `T` (`|T| = n - s`, `k_0 ∉ T`, `∑_T w ≤ W_cut`), avoiding the `(W_lo / W_hi)^n` mixed-endpoint loss.
   - Across `[0.50, 4.25]` (`77` Main `W`-intervals, including exact mid-`W` `[2.25, 4.25]` `@ 1/20` and `[0.90, 2.25]` `@ 1/20`), Main intervals assume `tailGe` (`s_cut = n - 7`, i.e., `s = 12` for `k = 20`, `s = 13` for `k = 21`), and complementary tail-cut cascades telescope down to `s = 0` (`26` branches for `k = 20`, `B_tail_max = 623.0456 < 623.3526`; `62` branches for `k = 21`, `B_tail_max = 712.6068`), closing the Case-B spike completely.

4. **100% Stage-2 Closure (`Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-Coupled `th2` + `PddWaste`, §5):**
   - Audited exhaustively across **every** Main interval AND **every** tail-cut branch, every `j ∈ [1, n - 5]`, every `T3w`-failing `k ∈ [2, n - j]`, and every active rank `r ∈ {5, 6, 7, 8}`:
     - **`k = 20` (`30,520` total failing `(src, j, k, r)` tuples):**
       - Step 1 (`B = 660.0 → 633.0`, from W16 `658.43`): `7,460` Dmax-closed (`min +1.37` nats) + `23,060` PDD-closed (`min +11.41` nats), **`0` failures**.
       - Step 2 (`B = 633.0 → 623.3626`): `7,392` Dmax-closed (`min +0.58` nats) + `23,128` PDD-closed (`min +0.64` nats), **`0` failures**.
       - Pure-kernel witnesses emitted and verified in Lean: `16` tightest `Stage2LagrangeDmaxRow` (`min exact +0.68` nats) + `16` tightest `Stage2LagrangePddRow` (`min exact +1.24` nats) + `baseLcmFacs_19_dvd`.
     - **`k = 21` (`46,320` total failing `(src, j, k, r)` tuples):**
       - Step 1 (`B = 755.0 → 725.0`, from W16 `751.63`): `10,312` Dmax-closed (`min +2.86` nats) + `36,008` PDD-closed (`min +6.99` nats), **`0` failures**.
       - Step 2 (`B = 725.0 → 718.0`): `10,298` Dmax-closed (`min +0.58` nats) + `36,022` PDD-closed (`min +5.16` nats), **`0` failures**.
       - Step 3 (`B = 718.0 → 712.6169`): `10,201` Dmax-closed (`min +0.53` nats) + `36,119` PDD-closed (`min +5.95` nats), **`0` failures**.
       - Pure-kernel witnesses emitted and verified in Lean: `16` tightest `Stage2LagrangeDmaxRow` (`min exact +0.58` nats) + `16` tightest `Stage2LagrangePddRow` (`min exact +5.97` nats) + `baseLcmFacs_20_dvd`.

5. **Peak Structure:**
   - `k = 20`: `B_main_max = 623.3526` at `i43 [2.850, 2.900]`, argmax `(r, a) = (7, 9)`; `B_tail_max = 623.0456`; `30,036` total R++ cells (`77` Main + `26` Tail).
   - `k = 21`: `B_main_max = 712.5920` at `i49 [3.150, 3.200]`, argmax `(r, a) = (6, 10)`; `B_tail_max = 712.6068`; `44,238` total R++ cells (`77` Main + `62` Tail).

---

## Exact `lr-wbounds pick-primes` Comparison: W16 vs W17 (`D = 232,792,560`)

### `k = 20` (`n = 19`): W16 (`B = 658.4276`) vs W17 (`B = 623.3626`, `Δ = -35.0650` nats)

| Endpoint | Mode | W16 Count | W17 Count | **Δ Primes** | W16 `p_max` | W17 `p_max` | W17 `log N` | W16 Model Cost | W17 Model Cost | **Cost Δ** |
| :--- | :--- | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `p_gt_20` (`p ≥ 23`) | Knapsack DP | `115` | **`110`** | **`-5`** | `719` | **`677`** | `624.1749` | `134.95M` | **`74.40M`** | **`-44.87%`** |
| `p_gt_20` (`p ≥ 23`) | Consecutive | `116` | **`110`** | **`-6`** | `683` | **`647`** | `624.0865` | `144.41M` | **`86.66M`** | **`-39.99%`** |
| `p_ge_211` (`p ≥ 211`) | Knapsack DP | `103` | **`98`** | **`-5`** | `877` | **`859`** | `623.4323` | `1,323.64M` | **`829.46M`** | **`-37.33%`** |
| `p_ge_211` (`p ≥ 211`) | Consecutive | `104` | **`99`** | **`-5`** | `863` | **`829`** | `630.0524` | `1,379.91M` | **`992.16M`** | **`-28.10%`** |
| `p_ge_347` (`p ≥ 347`) | Knapsack DP | `100` | **`94`** | **`-6`** | `1019` | **`997`** | `623.3698` | `5,288.99M` | **`3,730.84M`** | **`-29.46%`** |
| `p_ge_347` (`p ≥ 347`) | Consecutive | `100` | **`95`** | **`-5`** | `997` | **`967`** | `629.4351` | `5,414.09M` | **`3,871.09M`** | **`-28.50%`** |

### `k = 21` (`n = 20`): W16 (`B = 751.6300`) vs W17 (`B = 712.6169`, `Δ = -39.0131` nats)

| Endpoint | Mode | W16 Count | W17 Count | **Δ Primes** | W16 `p_max` | W17 `p_max` | W17 `log N` | W16 Model Cost | W17 Model Cost | **Cost Δ** |
| :--- | :--- | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `p_gt_21` (`p ≥ 23`) | Knapsack DP | `129` | **`123`** | **`-6`** | `797` | **`773`** | `712.6631` | `1,160.17M` | **`662.62M`** | **`-42.89%`** |
| `p_gt_21` (`p ≥ 23`) | Consecutive | `130` | **`124`** | **`-6`** | `787` | **`743`** | `715.7429` | `1,213.78M` | **`705.91M`** | **`-41.84%`** |
| `p_ge_211` (`p ≥ 211`) | Knapsack DP | `117` | **`111`** | **`-6`** | `983` | **`941`** | `712.6351` | `9,938.49M` | **`6,502.00M`** | **`-34.58%`** |
| `p_ge_211` (`p ≥ 211`) | Consecutive | `117` | **`112`** | **`-5`** | `967` | **`929`** | `718.2138` | `10,543.03M` | **`6,802.17M`** | **`-35.48%`** |
| `p_ge_401` (`p ≥ 401`) | Knapsack DP | `111` | **`106`** | **`-5`** | `1153` | **`1109`** | `716.1212` | `61,806.69M` | **`43,154.20M`** | **`-30.18%`** |
| `p_ge_401` (`p ≥ 401`) | Consecutive | `112` | **`106`** | **`-6`** | `1151` | **`1097`** | `716.1012` | `62,873.05M` | **`45,114.60M`** | **`-28.24%`** |

---

## Verification Transcript

```text
$ python3 -m py_compile scripts/emit_w17_quartic_k20_21.py
py_compile PASS

$ lake build LonelyRunner.Sieve.StagedCellsW17Quartic20 LonelyRunner.Sieve.StagedCellsW17Quartic21
Build completed successfully (18412 jobs).
  StagedCellsW17Quartic20.lean: 0 errors, 0 warnings (56m55s)
  StagedCellsW17Quartic21.lean: 0 errors, 0 warnings (1h24m57s)

$ grep -En '\b(sorry|native_decide|admit|axiom)\b' LonelyRunner/Sieve/StagedCellsW17Quartic20.lean LonelyRunner/Sieve/StagedCellsW17Quartic21.lean
  0 code hits (only module docstring line 15)

$ lake env lean --stdin  # #print axioms + exhaustive Lean.collectAxioms
'LonelyRunner.StagedCellsW17Quartic20.lonelyRunnerPosInt_W17Quartic_19_baseLcm_p_gt_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Quartic20.lonelyRunnerPosInt_W17Quartic_19_baseLcm_p_ge_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Quartic20.lonelyRunnerPosInt_W17Quartic_19_baseLcm_p_ge_347' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Quartic21.lonelyRunnerPosInt_W17Quartic_20_baseLcm_p_gt_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Quartic21.lonelyRunnerPosInt_W17Quartic_20_baseLcm_p_ge_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Quartic21.lonelyRunnerPosInt_W17Quartic_20_baseLcm_p_ge_401' depends on axioms: [propext, Classical.choice, Quot.sound]
EXHAUSTIVE LonelyRunner.StagedCellsW17Quartic20.: total_theorems=3706, bad=0
EXHAUSTIVE LonelyRunner.StagedCellsW17Quartic21.: total_theorems=5182, bad=0
```
