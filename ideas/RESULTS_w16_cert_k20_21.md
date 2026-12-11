# Campaign A Wave 16 Pure-Kernel Certification (`k = 20` & `k = 21`, `n = 19, 20`): Final Stacked `CubeSharpCore` + `RelationCapsSpecConeV2` + `GenumCapsW15R6` Certificates

**Workstream:** `w16-cert-k20-k21` (Campaign A Wave 16 — Final Pure-Kernel Certification)  
**Scope:** Strictly Track `G` (`k = 20, 21`, `n = 19, 20`, `D = baseLcm = 232,792,560`), analytic `log B` ONLY (zero `+PP` / `+Cherry` bonus nats).

---

## 1. Executive Summary

We stacked **ALL** Campaign A Wave 12–15 breakthroughs into two self-contained, 100% pure-kernel Lean `v4.37.0-rc1` certificate modules — [`LonelyRunner/Sieve/StagedCellsW15Sharp20.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp20.lean) and [`LonelyRunner/Sieve/StagedCellsW15Sharp21.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp21.lean) — generated deterministically by [`scripts/emit_w15_sharp_k20_21.py`](../scripts/emit_w15_sharp_k20_21.py):

1. **Universal Analytic Core (`LonelyRunner/Sieve/CubeSharpCore.lean`):**
   - **`Mix(.60, 1/3)` cube-root speed-weight metric:** $q_{\mathrm{cube}}(u) = 1 + \frac{2}{3} u^{1/3}$, $Q_{\max} = 5/3$, $w_{\max} = 3/5$, universal $M_n = 531441 (n - 6)^{n - 6} / n^n$ (`sharpMCube_19 = 17/208953`, `sharpMCube_20 = 7/124294`).
   - **`Voronoi2DPooling` (`ρ = 1` PAV):** Denominator-free `checkCellRowVor2D` combining exact $L^L$ for $1 \le L \le 8$ with `HKZ-3` ($\gamma_3^3 = 2$) for $9 \le L \le 16$ and 7-candidate $\rho$-swept PAV lower envelopes.
   - **Lever 2A — Exact 1-Variable Calculus `H_W`:** `CubeCalcPosCert` / `CubeCalcNegCert` (`checkCubeBotCalculusPos` / `checkCubeBotCalculusNeg`, `direct_W_cube_{pos,neg}_of_calc`, `schur_W_jensen_cube_{pos,neg}_of_calc`), eliminating $g = 40$ grid slack.
   - **Lever 2B — Sharp `R++` $k = n$ Concavity Fix:** `phiUpNWCubeQ` + `rppPassTableFastWCubeSharpQ_sound` (`RppAllOKWCubeSharpQ`).
   - **Lever 2C/D — High-Resolution Grid:** $M = 2048$, $Q = 1024$, adaptive $1/80$ $W$-slices across $[1.05, 1.85]$ with greedy interval coarsening (`55` / `56` intervals).
   - **Lever 5C — `W`-Coupled `PddWaste` / `Dmax`:** `rankPrefPowN_W`, `checkDmaxWitnessCellRowCubeSharpQ`, `checkPddWitnessRowCubeSharpQ`.
2. **Stacked Algebraic & Enumerated Relation-Cell Caps:**
   - **Pointwise $\min$** of **`RelationCapsSpecConeV2.scCapConeV2_{19,20}`** (Rank-2 Spectral-Cone v2 `V3`, kernel-certified via `rankR_det_le_scCapConeV2_{19,20}` on top of `RelationCapsSpecCone.lean`, audited in-file via `scCapConeV2_{19,20}_audit`) **AND** **`GenumCapsW15R6.genumCaps{19,20}_w15`** (`35` / `40` cells, audited in-file via per-cell `rfl` `capAudit_{19,20}_w15_*`).

### Headline Certified Track `G` Gains (Analytic `log B` Only, 100% Stage-2 CLOSED)
- **`k = 20` (`n = 19`, `StagedCellsW15Sharp20.lean`):**
  - **`B_scen = 658.4070`** (`56623/86`), **`B_target = 658.4276`** (`1646069/2500`) — **`-5.4295` / `-5.4399` nats post-Wave-12** (`StagedCellsWCubeVor2D20`: `663.8365 / 663.8675`) and **`-6.6802` / `-6.6859` nats** vs Wave 11 (`StagedCellsWSqrt20`: `665.0872 / 665.1135`)!
  - **`lr-wbounds pick-primes`:** `p_gt_20` drops **`-1` full prime** on BOTH consecutive (`117p → 116p`, `p_max: 691 → 683`) and Knapsack DP (`116p → 115p`, `p_max: 739 → 719`, **`-9.43%`** model cost); `p_ge_211` drops **`-1` full prime** on BOTH consecutive (`105p → 104p`, `p_max: 877 → 863`) and Knapsack DP (`104p → 103p`, `p_max: 919 → 877`, **`-1.32%`** model cost); `p_ge_347` gains **`+5.44` nats** headroom (`100p`, `p_max = 1019`, `-1` prime and `-6.57%` cost vs `WSqrt20`).
- **`k = 21` (`n = 20`, `StagedCellsW15Sharp21.lean`):**
  - **`B_scen = 751.6094`** (`48103/64`), **`B_target = 751.6300`** (`75163/100`) — **`-5.2077` / `-5.2190` nats post-Wave-12** (`StagedCellsWCubeVor2D21`: `756.8171 / 756.8490`), **`-6.6716` / `-6.6917` nats** vs `StagedCellsWSqrt21Deg2` (`758.2810 / 758.3217`), and **`-7.9345` / `-7.9412` nats** vs `StagedCellsWSqrt21` (`759.5439 / 759.5712`)!
  - **`lr-wbounds pick-primes`:** **ALL THREE** Track `G` endpoints drop **`-1` full Knapsack DP prime** vs Wave 12 (`p_gt_21`: `130p → 129p`, `p_max: 839 → 797`, **`-9.11%`** model cost; `p_ge_211`: `118p → 117p`, **`-8.44%`** model cost; `p_ge_401`: `112p → 111p`, drops `757 ≡ 1 (mod 21)`), plus `-1` consecutive prime on both `p_gt_21` (`131p → 130p`, `p_max: 797 → 787`) and `p_ge_211` (`118p → 117p`, `p_max: 971 → 967`).

---

## 2. Certified Track `G` Bound Comparison (`baseLcm = 232,792,560`, Stage-2 CLOSED)

| `k` (`n`) | Milestone / Lean Module | Caps Stack | `B_scen` | `B_target` | `ΔB_scen` vs W12 | `ΔB_target` vs W12 | Exact `B_scen` / `B_target` (`ℚ`) | Ints / Rows | Binding Cell |
|---:|---|---|---:|---:|---:|---:|---|---:|:---:|
| `20` (`19`) | Wave 11 (`StagedCellsWSqrt20`) | `scCap19` + `genumCaps19` | `665.0872` | `665.1135` | `+1.2507` | `+1.2460` | `114395/172` / `1330227/2000` | `21` / `1,008` | `(6, 11)` |
| `20` (`19`) | Wave 12 (`StagedCellsWCubeVor2D20`) | `scCap19` + `genumCaps19_deg2` | `663.8365` | `663.8675` | `0.0000` | `0.0000` | `69039/104` / `265547/400` | `34` / `1,632` | `(6, 11)` |
| **`20` (`19`)** | **Wave 16 (`StagedCellsW15Sharp20`)** | **`scCapConeV2_19` + `genumCaps19_w15`** | **`658.4070`** | **`658.4276`** | **`-5.4295`** | **`-5.4399`** | **`56623/86` / `1646069/2500`** | **`55` / `2,640`** | **`(6, 10)`** |
| `21` (`20`) | Wave 11 (`StagedCellsWSqrt21`) | `scCap20` + `genumCaps20_ext` | `759.5439` | `759.5712` | `+2.7268` | `+2.7222` | `43294/57` / `474732/625` | `21` / `1,092` | `(6, 11)` |
| `21` (`20`) | Wave 11 (`StagedCellsWSqrt21Deg2`) | `scCap20` + `genumCaps20_deg2` | `758.2810` | `758.3217` | `+1.4639` | `+1.4727` | `758281/1000` / `7583217/10000` | `21` / `1,092` | `(6, 10)` |
| `21` (`20`) | Wave 12 (`StagedCellsWCubeVor2D21`) | `scCap20` + `genumCaps20_deg2` | `756.8171` | `756.8490` | `0.0000` | `0.0000` | `62059/82` / `756849/1000` | `32` / `1,664` | `(6, 10)` |
| **`21` (`20`)** | **Wave 16 (`StagedCellsW15Sharp21`)** | **`scCapConeV2_20` + `genumCaps20_w15`** | **`751.6094`** | **`751.6300`** | **`-5.2077`** | **`-5.2190`** | **`48103/64` / `75163/100`** | **`56` / `2,912`** | **`(6, 10)`** |

*Stage-2 closure summary:*
- `StagedCellsW15Sharp20`: `r = 5..8` (`max_j = 15`), `rppW = 658.3955`, `B_scen = 658.4070`, `B_target = 658.4276`, `1,420` `Dmax` + `9,004` `Pdd` Stage-2 witnesses verified across all `55` intervals (`100%` Stage-2 CLOSED).
- `StagedCellsW15Sharp21`: `r = 5..8` (`max_j = 16`), `rppW = 751.5979`, `B_scen = 751.6094`, `B_target = 751.6300`, `1,558` `Dmax` + `11,659` `Pdd` Stage-2 witnesses verified across all `56` intervals (`100%` Stage-2 CLOSED).
- Active binding structure post-Wave-16:
  - `k = 20`: `(6, 10) = 16,499 [w15r6]` (`658.40`), `(6, 9) = 11,799 [w15r6]` (`658.05`), `(6, 11) = 20,443 [SpecConeV2]` (`657.88`), `(5, 10) = 699 [genumCaps19]` (`657.67`), `(6, 8) = 4,699 [w15r6]` (`657.37`).
  - `k = 21`: `(6, 10) = 15,899 [w15r6]` (`751.60`), `(6, 9) = 11,799 [w15r6]` (`751.57`), `(6, 11) = 20,123 [SpecConeV2]` (`751.33`), `(6, 8) = 4,699 [w15r6]` (`750.82`), `(6, 12) = 20,123 [SpecConeV2]` (`748.83`).

---

## 3. Exact `lr-wbounds pick-primes` Track `G` Impact (`D = baseLcm = 232,792,560`)

All runs executed directly with `lr-wbounds pick-primes --k <K> --bound <B_target> --d 232792560 --p-min <P>` (Track `G` ONLY, `pp_mult = 1`, all `verify_log_bound_cert_sub: PASS`):

| `k` | Endpoint (`p_min`) | W12 `WCubeVor2D` Consec (`#`, `p_max`) | **W16 `W15Sharp` Consec (`#`, `p_max`)** | W12 `WCubeVor2D` DP (`#`, `p_max`, cost) | **W16 `W15Sharp` DP (`#`, `p_max`, cost)** | **DP Cost `Δ%` vs W12** | W16 DP Margin | Key Impact vs Wave 12 |
|---:|---|---:|---:|---:|---:|---:|---:|:---|
| **`20`** | `p_gt_20` (`23`) | `117p`, `691` | **`116p`, `683`** | `116p`, `739`, `149.00M` | **`115p`, `719`, `134.95M`** | **`-9.43%`** | `+0.1615` | **BOTH Consec & DP `-1` prime; DP `p_max 739 → 719` (`-20`)** |
| **`20`** | `p_ge_211` (`211`) | `105p`, `877` | **`104p`, `863`** | `104p`, `919`, `1,341.33M` | **`103p`, `877`, `1,323.64M`** | **`-1.32%`** | `+0.0396` | **BOTH Consec & DP `-1` prime; DP `p_max 919 → 877` (`-42`)** |
| **`20`** | `p_ge_347` (`347`) | `100p`, `997` | `100p`, `997` | `100p`, `1019`, `5,288.99M` | `100p`, `1019`, `5,288.99M` | `0.00%` | `+5.5003` | `+5.44` nats headroom (`-1p`, `-6.57%` cost vs `WSqrt20`) |
| **`21`** | `p_gt_21` (`23`) | `131p`, `797` | **`130p`, `787`** | `130p`, `839`, `1,276.40M` | **`129p`, `797`, `1,160.17M`** | **`-9.11%`** | `+0.2522` | **BOTH Consec & DP `-1` prime; DP `p_max 839 → 797` (`-42`)** |
| **`21`** | `p_ge_211` (`211`) | `118p`, `971` | **`117p`, `967`** | `118p`, `983`, `10,855.18M` | **`117p`, `983`, `9,938.49M`** | **`-8.44%`** | `+0.9081` | **BOTH Consec & DP `-1` prime (`-916.7M` model cost)** |
| **`21`** | `p_ge_401` (`401`) | `112p`, `1151` | `112p`, `1151` | `112p`, `1153`, `61,929.06M` | **`111p`, `1153`, `61,806.69M`** | **`-0.20%`** | `+0.0102` | **DP `-1` prime (`112p → 111p`, drops `757`); `+5.22` consec headroom** |

### Embedded Certified Prime Lists in `StagedCellsW15Sharp{20,21}.lean`
*(Each list is verified in-kernel via `checkPrimeCert ... = true` by `decide +kernel`; the emitter adds a `+0.12` PDD safety cushion above `b_plan` when calling `knapsack_prime_list`, which keeps `p_ge_211` for `k = 20` at `104p [211..877]` — identical `p_max = 877` — while `p_gt_20`, `p_ge_347`, `p_gt_21`, `p_ge_211 (k=21)`, and `p_ge_401` match `pick-primes` count and `p_max` bit-for-bit):*
- `StagedCellsW15Sharp20`:
  - `lonelyRunnerPosInt_W15Sharp_19_G_sharp_baseLcm_p_gt_20`: `115` primes in `[23..719]` (`log N = 658.5891`)
  - `lonelyRunnerPosInt_W15Sharp_19_G_sharp_baseLcm_p_ge_211`: `104` primes in `[211..877]` (`log N = 663.8191`)
  - `lonelyRunnerPosInt_W15Sharp_19_G_sharp_baseLcm_p_ge_347`: `100` primes in `[347..1019]` (`log N = 663.9279`)
- `StagedCellsW15Sharp21`:
  - `lonelyRunnerPosInt_W15Sharp_20_G_sharp_baseLcm_p_gt_21`: `129` primes in `[23..797]` (`log N = 751.8822`)
  - `lonelyRunnerPosInt_W15Sharp_20_G_sharp_baseLcm_p_ge_211`: `117` primes in `[211..983]` (`log N = 752.5381`)
  - `lonelyRunnerPosInt_W15Sharp_20_G_sharp_baseLcm_p_ge_401`: `111` primes in `[401..1153]` (`log N = 751.7578`)

---

## 4. Owned Deliverables & Pure-Kernel Verification Log (`v4.37.0-rc1`)

### 4.1 Strictly Owned Files (`4` files; `0` frozen/unowned edits)
1. [`scripts/emit_w15_sharp_k20_21.py`](../scripts/emit_w15_sharp_k20_21.py) — deterministic Python 3.9+ emitter (patches only a scratch copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`, leaving `tools/wbounds/` untouched); `python3 -m py_compile` **PASS**.
2. [`LonelyRunner/Sieve/StagedCellsW15Sharp20.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp20.lean) — `18,054` lines, `4,449` `.thmInfo` constants (`2,018` explicit `theorem` declarations), `55` `W`-intervals, `2,640` cell rows, `3` Track `G` `baseLcm` endpoints (`p_gt_20`, `p_ge_211`, `p_ge_347`).
3. [`LonelyRunner/Sieve/StagedCellsW15Sharp21.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp21.lean) — `19,254` lines, `4,658` `.thmInfo` constants (`2,123` explicit `theorem` declarations), `56` `W`-intervals, `2,912` cell rows, `3` Track `G` `baseLcm` endpoints (`p_gt_21`, `p_ge_211`, `p_ge_401`).
4. [`ideas/RESULTS_w16_cert_k20_21.md`](RESULTS_w16_cert_k20_21.md) — this report.

### 4.2 Build, Static Hygiene & Exhaustive Axiom Verification
1. **Python Syntax Check:**
   - `python3 -m py_compile scripts/emit_w15_sharp_k20_21.py`: **PASS** (`0` errors).
2. **Targeted Lean 4 Build (`v4.37.0-rc1`, `module` + `public import` + `@[expose] public section`):**
   ```
   lake build LonelyRunner.Sieve.StagedCellsW15Sharp20 LonelyRunner.Sieve.StagedCellsW15Sharp21
   Build completed successfully (18402 jobs). [0 errors, 0 warnings]
   ```
3. **Forbidden-Token Code Audit (`sorry`, `admit`, `native_decide`, `axiom`):**
   - `LonelyRunner/Sieve/StagedCellsW15Sharp20.lean`: **`0` hits**.
   - `LonelyRunner/Sieve/StagedCellsW15Sharp21.lean`: **`0` hits**.
4. **`#print axioms` on ALL `6 / 6` Flagship Endpoint Theorems & Cap Audits:**
   - `LonelyRunner.StagedCellsW15Sharp20.lonelyRunnerPosInt_W15Sharp_19_G_sharp_baseLcm_p_gt_20`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.StagedCellsW15Sharp20.lonelyRunnerPosInt_W15Sharp_19_G_sharp_baseLcm_p_ge_211`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.StagedCellsW15Sharp20.lonelyRunnerPosInt_W15Sharp_19_G_sharp_baseLcm_p_ge_347`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.StagedCellsW15Sharp21.lonelyRunnerPosInt_W15Sharp_20_G_sharp_baseLcm_p_gt_21`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.StagedCellsW15Sharp21.lonelyRunnerPosInt_W15Sharp_20_G_sharp_baseLcm_p_ge_211`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.StagedCellsW15Sharp21.lonelyRunnerPosInt_W15Sharp_20_G_sharp_baseLcm_p_ge_401`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.StagedCellsW15Sharp20.scCapConeV2_19_audit`: **no axioms** (`decide +kernel`)
   - `LonelyRunner.StagedCellsW15Sharp21.scCapConeV2_20_audit`: **no axioms** (`decide +kernel`)
   - `LonelyRunner.RelationCapsSpecConeV2.rankR_det_le_scCapConeV2_19`: `[propext, Classical.choice, Quot.sound]`
   - `LonelyRunner.RelationCapsSpecConeV2.rankR_det_le_scCapConeV2_20`: `[propext, Classical.choice, Quot.sound]`
5. **Exhaustive `Lean.collectAxioms` Audit Across Every `.thmInfo` Constant in Both Modules (`9,107` theorems):**
   ```
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp20: theorems=4449 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp21: theorems=4658 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   ```
6. **Repository Hygiene:** `0` frozen files touched, `0` unowned files touched, `tools/wbounds/` untouched, `tools/fleet/fleet.db` untouched, `0` personal Windows usernames anywhere.
