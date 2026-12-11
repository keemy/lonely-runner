# Wave 12 Lever A Results: Deep `lr-genum` Push on Binding `k = 19` (`n = 18`) `r = 5, 6` Cells & Pure-Kernel `WSqrt + HKZ-3` Bounds

**Worker:** `w12-k19-deep-genum`  
**Strictly Owned Files Created (4 files; `0` edits to `tools/genum/src/*`, `0` frozen files touched):**
- [`LonelyRunner/Sieve/GenumCapsK19Deep.lean`](../LonelyRunner/Sieve/GenumCapsK19Deep.lean) (`83` lines; `genumCaps18_deep` (`35` cells), `genumCaps19_deep` (`35` cells, `0`-orbit carryover), `genumCaps20_deep` (`40` cells), `genumCapsK19Deep_checks`)
- [`LonelyRunner/Sieve/StagedCellsWSqrt19Deep.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt19Deep.lean) (`1,833` lines; pure-kernel `k = 19` Track `G` `Mix(.70, .50) + HKZ-3 + GenumCapsK19Deep`: **`B_scen = 577.6651` (`125931 / 218`)**, **`B_target = 577.7050` (`115541 / 200`)**, **`-1.2801` nats** vs Wave 9 `StagedCellsWSqrt19Deg2`)
- [`scripts/push_k19_deep_genum.py`](../scripts/push_k19_deep_genum.py) (reproducible `--run-genum` / `--emit-lean` / `--pick-primes` driver; Python 3.9 clean, `--threads 6` default, never edits repo `tools/wbounds/`)
- `ideas/RESULTS_w12_k19_deep_genum.md` *(this report)*

---

## 1. Per-Cell Deep `lr-genum` Results (`n = 18`, `k = 19`, `--threads 6`)

All `lr-genum` runs were capped at `--threads 6`. Notably, the Wave 10 `thmk_deg2` improvements certified the lone previously uncertified `(18, 5, 8)` orbit `g = 645` (`mOut = 10`, `fg = 775`, `sosF = 1,020`, `sosG = 1,061`, exact rational `mainObj = -2,252,539 / 1,084,000 ≈ -2.0780`) with zero Rust code edits, dropping `(5, 8)` by **`-3.9067` nats** all the way below the `574.33` `r = 7` floor.

### 1A. Tightened Binding `r = 5, 6` Cells (`8` cells tightened; `2` cells already `< 576.76` retained)

| Cell `(r, a)` | Prior Cap (`GenumCapsDeg2High`) | **New Deep Cap (`GenumCapsK19Deep`)** | `g_min` | Profiles | Leaves Explored | Admitted / Orbits | Time (`6T`) | Prior `maxB` (`WSqrt19Deg2`) | **New `maxB` (`WSqrt19Deep`)** | Cell Δ (nats) | SHA-256 Prefix |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| **`(5, 8)`** | `645` | **`418`** | `419` | `10` | `35,273,107` | `132` / `3` (`3/3` SOS OK) | `10.23s` *(+~95s SOS)* | `578.1884` | **`574.2817`** *(below `r=7`!)* | **`-3.9067`** | `9d5802d89dc354bb` |
| **`(5, 9)`** | `849` | **`725`** | `726` | `16` | `164,594,454` | `0` / `0` | `62.80s` | `577.9756` | **`576.5547`** | **`-1.4209`** | `37016592c3900731` |
| **`(5, 10)`** | `1,099` | **`945`** | `946` | `14` | `285,538,532` | `0` / `0` | `167.23s` | `577.8704` | **`576.5116`** | **`-1.3588`** | `724dad6f5b1646bf` |
| `(5, 11)` | `1,199` | `1,199` *(retained)* | — | — | — | `0` / `0` | — | `576.2958` | `576.2958` | `0.0000` | *(in `GenumCaps`)* |
| **`(6, 8)`** | `8,499` | **`7,499`** | `7,500` | `8` | `422,277,413` | `0` / `0` | `295.52s` | `578.4091` | **`577.2797`** | **`-1.1294`** | `8415563e23f1d2ad` |
| **`(6, 9)`** | `17,999` | **`16,950`** | `16,951` | `9` | `105,742,908` | `0` / `0` | `167.84s` | `577.4554` | **`576.9122`** | **`-0.5432`** | `be58b8225f0e8d70` |
| **`(6, 10)`** | `28,149` | **`23,999`** | `24,000` | `4` | `422,417,065` | `0` / `0` | `448.58s` | `578.9041` | **`577.4658`** | **`-1.4383`** | `1cda06d87e02ef96` |
| **`(6, 11)`** | `36,249` | **`31,499`** | `31,500` | `2` | `607,598,632` | `0` / `0` | `1,867.00s` | `578.9294` | **`577.6651`** *(`#1` binding)* | **`-1.2643`** | `20a4df17bd785b68` |
| `(6, 12)` | `36,249` | `36,249` *(retained)* | — | — | — | `0` / `0` | — | `576.7558` | `576.7558` | `0.0000` | *(in `GenumCapsExtra`)* |
| **`(6, 13)`** | `40,127` *(raw `scCap`)* | **`38,999`** | `39,000` | `1` | `20,738,497` | `0` / `0` | `42.96s` | `575.2786` | **`575.0221`** | **`-0.2565`** | `66430f28c186cb1d` |

*(Note: `(6, 12)` was already tightened to `36,249` [`576.76`] in `GenumCapsExtra.genumCapsExtra18`; raw `scCap18 6 13 = 40,127` [`575.28`] was the unenumerated `40,127` cell and is now explicitly added to `genumCaps18_deep` at `38,999` [`575.02`].)*

### 1B. Sound `mOut = 10` SOS Certificates for `(18, 5, 8)` (`g_min = 419`, `3/3` Refuted)

| Orbit `g_sat` | `mOut` | `fgTerms` | `sosFTerms` | `sosGTerms` | Exact Rational `mainObj` | Decimal `mainObj` |
|---:|---:|---:|---:|---:|---:|---:|
| `591` | `10` | `732` | `891` | `962` | `-33,691,609 / 16,260,000` | `-2.07205` |
| `642` | `10` | `748` | `956` | `958` | `-2,807,747 / 1,355,000` | `-2.07214` |
| **`645`** | `10` | `775` | `1,020` | `1,061` | **`-2,252,539 / 1,084,000`** | **`-2.07799`** |

### 1C. Remaining Top-12 Binding Cell Hierarchy (`StagedCellsWSqrt19Deep.lean`)

1. `(6, 11) ≤ 31,499`: **`577.6651`** (`i18`) — new `#1` binding cell (next cliff: `[5,5,5,7,7,7]` enters at `30,750`)
2. `(6, 10) ≤ 23,999`: `577.4658` (`i13`) — `#2` binding cell (next cliff: `[5,5,5,5,7,9]` enters at `23,950`)
3. `(6, 8)  ≤ 7,499`: `577.2797` (`i13`)
4. `(6, 9)  ≤ 16,950`: `576.9122` (`i18`)
5. `(6, 12) ≤ 36,249`: `576.7558` (`i13`)
6. `(5, 9)  ≤ 725`: `576.5547` (`i1`)
7. `(5, 10) ≤ 945`: `576.5116` (`i1`)
8. `(5, 11) ≤ 1,199`: `576.2958` (`i1`)
9. `(6, 13) ≤ 38,999`: `575.0221` (`i15`)
10. `(7, 10) ≤ 517,270`: `574.3342` (`i18`) — `r = 7` floor
11. `(5, 8)  ≤ 418`: `574.2817` (`i1`) — strictly below the `r = 7` floor
12. `(7, 11) ≤ 660,861`: `574.0490` (`i18`)

---

## 2. Exact `WSqrt + HKZ-3` Track `G` Bounds & Orthogonal Wave 12 Stacking (`k = 19`)

Track `G` ONLY (`k ≥ 13`, `D = baseLcm = 232,792,560`, `20` `W`-intervals reusing all `sqrtGridOk_18_*`, `rppWSqrt_18_s*`, and `schurSqrt_18_G_SetII_baseLcm_*` from `StagedCellsWSqrt19.lean`):

| Track `G` Module (`k = 19`, `n = 18`) | `B_scen` | `B_target` | Δ `B_scen` vs W9 `Deg2` | Δ `B_scen` vs W8 `WSqrt19` | `#1` Binding Cell |
|---|---:|---:|---:|---:|---|
| Wave 8 `StagedCellsWSqrt19` | `579.7692` | `579.7945` | `+0.8240` | `0.0000` | `(6, 10) ≤ 30,999` |
| Wave 9 `StagedCellsWSqrt19Deg2` | `578.9452` | `578.9772` | `0.0000` | `-0.8240` | `(6, 11) ≤ 36,249` |
| Wave 12 Lever B `StagedCellsWCube19` (`Mix(.60, 1/3)`) | `578.2923` | `578.3225` | `-0.6529` | `-1.4769` | `(6, 11) ≤ 36,249` |
| Wave 12 Lever C `StagedCellsWVor2D19` (`ρ = 1` Voronoi) | `578.6800` | `578.7100` | `-0.2652` | `-1.0892` | `(6, 11) ≤ 36,249` |
| **Wave 12 Lever A `StagedCellsWSqrt19Deep` (THIS WORK)** | **`577.6651`** (`125931/218`) | **`577.7050`** (`115541/200`) | **`-1.2801`** | **`-2.1041`** | **`(6, 11) ≤ 31,499`** |
| *Projected Wave 12 Full Stack (`Lever A + B + C`)* | *`~576.76`* | *`~576.79`* | *`~-2.19`* | *`~-3.01`* | `(6, 11) ≤ 31,499` |

*(Lever A lowers the `r = 5, 6` Gram-determinant caps directly, so it stacks 100% orthogonally with Lever B `CubeRootMetricW` [`-0.65` nats] and Lever C `Voronoi2DPooling` [`-0.26` nats] via `CubeVor2DBridge`.)*

---

## 3. `lr-wbounds pick-primes` `k = 19` Track `G` Prime Impact (`D = 232,792,560`)

| Scenario (`k = 19`, Track `G`) | Wave 9 `WSqrt19Deg2` (`578.9772`) | **Wave 12 `WSqrt19Deep` (`577.7050`)** | *Projected `A + B + C` (`576.79`)* | Immediate Prime Impact (`Deep` vs `Deg2`) |
|---|---|---|---|---|
| `baseLcm`, `p_min = 23` (Consecutive) | `104p [23..613]` (`ln N = 585.38`, cost `20.65M`) | **`103p [23..607]`** (`ln N = 578.97`, cost `18.09M`) | `103p [23..607]` (`+2.18` mgn) | **Drops top prime `p = 613` (`-1` prime, `-12.38%` model cost)** |
| `baseLcm`, `p_min = 23` (Knapsack DP) | `103p [23..619]\{593,613}` (`+0.03` mgn) | **`103p [23..619]\{593,613}`** (`+1.30` mgn) | `103p [23..619]\{593,613}` (`+2.22` mgn) | `+1.27` nats extra margin (`1.30` total) |
| `baseLcm`, `p_min = 211` (Knapsack DP) | `92p [211..797]\{761}` (`+4.19` mgn) | **`91p [211..797]\{229,761}`** *(materialized: `91p [223..797]`)* | `91p [211..811]` (`+0.01` mgn) | **Drops `-1` full prime (`92p → 91p`)** |
| `baseLcm`, `p_min = 331` (Knapsack DP) | `88p [331..911]\{877,881}` (`+0.59` mgn) | **`88p [331..911]\{877,881}`** (`+1.86` mgn) | `88p [331..911]\{877,881}` (`+2.78` mgn) | `+1.27` nats extra margin (`1.86` total) |
| `baseLcm + PP` (`125,243,361,512`, `+12.92`), `p_min = 211` | `90p [211..797]` (`+3.83` mgn) | **`90p [211..797]`** (`+5.10` mgn) | **`89p [211..797]`** (`-1` prime!) | `+1.27` nats margin; stacks with B+C to drop `-1` prime |
| `baseLcm + PP + {31,37}` (`+19.96`), `p_min = 211` | `91p [211..797]` (`+4.23` mgn) | **`90p [211..797]`** (`+0.07` mgn) | `90p [211..797]` (`-1.78M` cost) | **Drops `-1` full prime (`91p → 90p`) immediately!** |
| `baseLcm + PP + {31,37,53,71,73}`, `p_min = 211` | `92p [211..757]` (`+3.42` mgn) | **`92p [211..757]`** (`+4.70` mgn) | **`91p [211..757]`** (`-1` prime!) | `+1.27` nats margin; stacks with B+C to drop `-1` prime |

---

## 4. Dimension-Independent `0`-Orbit Carryover to `k = 20` (`n = 19`) and `k = 21` (`n = 20`)

Because `riesz_delta_thresh(n)` is strictly increasing in `n` (`8.956 → 10.431 → 12.008`), every `0`-admitted-basis `(r, a)` enumeration at `n = 18` whose surviving profile set contains the `n > 18` surviving profiles carries over verbatim with zero additional enumeration:

- **`k = 20` (`n = 19`, `GenumCapsK19Deep.genumCaps19_deep`):**
  - **`(6, 11): 31,799 → 31,499`** (`surviving_profiles(19, 6, 11, 31500) = {[3,7,7,7,7,7]} ⊂ surviving_profiles(18, 6, 11, 31500) = {[3,7,7,7,7,7], [5,5,7,7,7,7]}`).
  - Directly tightens `k = 20`'s `#1` binding cell by **`(19 / 2) · ln(31499 / 31799) = -0.0900` nats** (`665.09 → 665.00` on `WSqrt20`, and stacks on `CubeVor2D20`).
  - Other `n = 18` `0`-orbit caps (`(6, 8) ≤ 7,499`, `(6, 9) ≤ 16,950`, `(6, 10) ≤ 23,999`, `(6, 13) ≤ 38,999`) are already dominated by existing `n = 19` caps (`5,749`, `14,799`, `22,499`, and `scCap19 6 13 = 36,220`).
- **`k = 21` (`n = 20`, `GenumCapsK19Deep.genumCaps20_deep`):**
  - Unchanged from `GenumCapsDeg2High.genumCaps20_deg2`: `n = 20` already has strictly tighter caps on `(6, 11) ≤ 27,999`, `(6, 12) ≤ 35,999`, and `scCap20 6 13 = 36,220`.
  - However, our profile-cliff analysis (`scan_cliffs`) confirmed that `(20, 6, 12)` (`k = 21`'s `#1` binding cell at `758.28`) has **only 1 surviving profile `[3,7,7,7,7,7]` all the way down to `28,301`** (with `riesz_delta(20) = 12.008` pruning far harder than `n = 18`), making direct `n = 20` `(6, 12)` enumeration a prime high-leverage target for a future `k = 21` wave.

---

## 5. Verification Log

- **Lean 4 (`v4.37.0-rc1`, Pure-Kernel):**
  - Command: `lake build LonelyRunner.Sieve.GenumCapsK19Deep LonelyRunner.Sieve.StagedCellsWSqrt19Deep`
  - Result: **`Build completed successfully (18395 jobs)`**, **`0` errors**, **`0` warnings** across both modules.
  - Forbidden-token audit (`sorry|admit|native_decide|axiom` in code): **`0` hits** in both modules.
  - Exhaustive Axiom Audit (`Lean.collectAxioms` + `#print axioms`):
    - `LonelyRunner.Sieve.GenumCapsK19Deep`: **`1 / 1`** theorem audited (`bad = 0`; `genumCapsK19Deep_checks` uses **no axioms**).
    - `LonelyRunner.Sieve.StagedCellsWSqrt19Deep`: **`281 / 281`** theorems audited (`bad = 0`), including `tables_18_G_deep_baseLcm_cover`, `tables_18_G_deep_baseLcm_all_ok`, and all 3 `lonelyRunnerPosInt_WSqrtHkzDeep_18_G_deep_baseLcm_{p_gt_19,p_ge_211,p_ge_331}` endpoints: strictly `[propext, Classical.choice, Quot.sound]`.
    - **Total: `282 / 282` theorems strictly `[propext, Classical.choice, Quot.sound]`**.
- **Python Driver:**
  - `python3 -m py_compile scripts/push_k19_deep_genum.py`: **PASS**.
- **Hygiene:**
  - `0` frozen files edited, `0` edits to `tools/genum/src/*` or `tools/wbounds/src/*`, `0` personal usernames anywhere.
