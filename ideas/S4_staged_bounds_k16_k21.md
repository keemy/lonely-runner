# S4 Staged Lattice-Flag, Cell-Coupled `U_bound`, `(4,7)` Certificates, and Two-Stage PB -> PD Bounds (`k = 16..21`, `n = 15..20`)

**Generated & verified by:** [`build_staged_cells.py`](file:///Users/negative/workspace/lonely-runner/scripts/build_staged_cells.py) (`--verify`) -> [`staged_cells_data.json`](file:///Users/negative/workspace/lonely-runner/scripts/staged_cells_data.json), emitted deterministically via [`emit_staged_cells_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_staged_cells_lean.py) into [`StagedCells.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean) (`29,597` lines, `18,378` jobs, `0 errors`, `0 warnings`, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), backed by [`FlagGeometry.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/FlagGeometry.lean) (`6,310` lines, `18,314` jobs) and [`GcdShiftGen.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GcdShiftGen.lean) (`1,343` lines, `18,318` jobs).

**Attribution:** The staged cell decomposition `(r, a)`, KZ/PAV prefix-pooling (`checkPool`, `gammaFromPool`), rational log certificates (`RatLogCert`, `E_LO = 2718281828 / 10^9`), Theorem K / R++ weighted rounding (`Budget.AllOK`, `RppAllOK`), exact `1/4` / `2/9` / `L2` subspace-clearance sub-cells (`sum_bStar_gt_clearance`, `sum_bStar_gt_l2`, `ex1_qmax_l2_cert`, `scaled_clearance_ge_quarter_margin_of_ge_15`), prime-free `D_max` (`GcdShiftGen`), non-circular two-stage `PB -> PD` closure (`staged_cells_pb_pd_closure`, `heavy_class_closed_PD`), and integer prime-threshold certificates (`log_bound_of_cert_sub`, `E_HI = 13591409143 / 5000000000`) are adapted from **David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner` (Zenodo: `10.5281/zenodo.24662550`)** and integrated with this repository's unconditional Lean 4 modules ([`StagedClosure.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedClosure.lean), [`TorusRppClosure.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/TorusRppClosure.lean), [`FlagGeometry.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/FlagGeometry.lean), [`GcdShiftGen.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GcdShiftGen.lean), [`WeightedRounding.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/WeightedRounding.lean), [`BudgetTablesExt.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/BudgetTablesExt.lean), [`RelationRankSchur.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationRankSchur.lean), [`RelationRankTierB.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationRankTierB.lean), and [`ForcedPrimePowers.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/ForcedPrimePowers.lean)).

---

## 1. Executive Summary (`k = 16..21`)

Combining Workstreams #1 and #2 on top of Wave 1–4 infrastructure:
- **Workstream #1 — Cell-Coupled Sharp `U_bound` (`FlagGeometry.log_prod_le_cell_{sharp,amgm}` + `GcdShiftGen.maxCellPrefPowN`):** replaces the conservative `r = 0`-only `invGammaKnPowN` prefix in Stage-1 `D_max` and Stage-2 `PD` `U_bound` with an exact rank-`r` cell-coupled covolume bound `(D_cell / ∏ ds) ≤ λ_r` (`one_le_dual_gram_mul_tail_prod` + Cauchy-Binet `det_gram_weighted_le` + exact `q_i^n` cancellation on `J ∩ C`) and per-rank `min(sharp, amgm)` inside `rankPrefPowN`. This completely eliminates Stage-2 tail drift: **Track A (`Strict -> PD`, zero `hcoloop`!) now collapses onto the exact `R++(M=128)` floor everywhere across `k = 16..21` (`baseLcm` and `D_forced`)**, matching Track B `AllOK -> PD`!
- **Workstream #2A — Generalized Pure-Kernel `(4, 7, 126)` Schur Certificates (`R4Sum1Cert` / `R4OutCert`):** proves `schur_H_{fifteen,sixteen,seventeen,nineteen,twenty}_r4_{sum1,out}` (`H4_126_EFF = 348, 433, 529.5, 749, 871` alongside `n = 18`'s `638.5` in `RelationRankTierB`) in pure `decide +kernel`, eliminating the `(4, 7, 126)` bottleneck.
- **Workstream #2B — Uncapped `(4, 7, 171)` Clearance for `n ≥ 19` (`FlagGeometry.scaled_clearance_ge_quarter_margin_of_ge_15`):** removes the `min(q14, 225/1444)` cap on `(4, 7, 171)` at `n = 19, 20`, lowering Stage-1 Unshifted PB (`871.93 -> 871.23`, `996.68 -> 996.13`), Stage-1 `AllOK` PB (`757.74 -> 756.92`, `868.16 -> 867.34`), and the `R++(M=128)` scenario floor (`731.13 -> 730.31`, `840.18 -> 839.35`).

| `k` (`n`) | `H_0` | Euclidean | Tier B (`cTB`) | **Unsh DP/TB (`a=0`)** | **Prime-Free `strict_PB_Dmax`** | **Stage 1 `AllOK` PB** | **Track A `Strict->PD` (`baseLcm` / `D_n`)** | **Track B `AllOK->PD` (`baseLcm` / `D_n`)** | Pure `Rpp(M=128)` Floor |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **16** (`15`) | 1168 | 506.03 | **465.32** | 465.34 | **451.63** (`2` st., `17` Dm) | 411.74 | **393.13** / — | **393.13** / — | 393.11 |
| **17** (`16`) | 1344 | 599.21 | **553.38** | 553.40 | **539.45** (`2` st., `15` Dm) | 484.87 | **462.26** / **462.26** | **462.26** / **462.26** | 462.26 |
| **18** (`17`) | 1536 | 700.09 | **650.06** | 650.07 | **635.85** (`1` st., `10` Dm) | 568.34 | **542.22** / **542.22** | **542.22** / **542.22** | 542.20 |
| **19** (`18`) | 1746 | 808.92 | **755.59** | 755.62 | **741.12** (`1` st., `10` Dm) | 658.32 | **632.03** / **632.03** | **632.03** / **632.03** | 632.02 |
| **20** (`19`) | 1971 | 923.43 | — | 871.23 | **856.44** (`1` st., `10` Dm) | 756.92 | **730.32** / **730.32** | **730.32** / **730.32** | 730.31 |
| **21** (`20`) | 2217 | 1052.14 | — | 996.13 | **981.03** (`1` st., `10` Dm) | 867.34 | **839.37** / **839.37** | **839.37** / **839.37** | 839.35 |

> [!IMPORTANT]
> **Key Breakthroughs (Workstreams #1 + #2):**
> - **Prime-Free `strict_PB_Dmax` Stage 1 (`k = 16..21`):** Using ONLY `t3w_ok_Q` and `checkDmaxWitnessCellRow` (zero primes, zero `hcoloop`), Stage 1 drops unconditionally to **`451.63 / 539.45 / 635.85 / 741.12 / 856.44 / 981.03`** (`-13.69` to `-14.47` nats below `cTB_n`!).
> - **Track A (`Strict -> PD`, zero `hcoloop`) collapses cleanly onto `R++(M=128)` floor everywhere (`k = 16..21`):** **`393.13 / 462.26 / 542.22 / 632.03 / 730.32 / 839.37`** (`baseLcm` and `D_forced`) — beating Silver's `487.82` (`k = 17`) by **`-25.56` nats** and Silver's `561.98` (`k = 18`) by **`-19.76` nats** unconditionally!
> - **Shrinks `k = 19` (`D_18`, `p >= 331`) Track A down to `95` primes (`p_max = 947`)** and `k = 18` (`D_17`, `p >= 257`) Track A to `84` primes (`p_max = 797`), matching Track B identically.

---

## 2. Silver Pipeline Calibration (`n = 16, 17`) & Cell Taxonomy

Silver's LRC16/LRC17 pipeline progresses through six stages (`flag_bound -> relation_bound -> relation_cells_1 -> relation_cells_2_thmK -> planes_P_P1 -> planes2_staged / Theorem G + Lemma X -> Lemma PB / R++`):

| Pipeline Stage | Silver `n = 16` (`k = 17`) | Our `n = 16` Exact Match | Silver `n = 17` (`k = 18`) | Our `n = 17` Exact Match | Mathematical Interpretation |
|---|---:|---:|---:|---:|---|
| 0. Flag + Voronoi (`flag_bound` / `L_4`) | 587.25 | 584.19 (`L_4`) | 686.60 | 684.88 (`L_4`) | Uncoupled flag product + Voronoi (`ZonotopeL4`) |
| 1. Integer relation (`16a` / `17a`) | **564.70** | **564.72** (`Tier A+`) / 573.03 (`Unsh DP`) | **662.88** | **662.91** (`Tier A+`) / 671.68 (`Unsh DP`) | Schur complement `H(n,r)` + `RelationRank` Riesz DP (`r=0..3` empty for `n >= 16`) |
| 2. Relation cells 1 (`16b` / `17b`) | 557.87 | — | 654.17 | — | Early `(r=4, a)` Riesz pruning + Hadamard `gFull` |
| 3. Thm K & Tier B (`16c` / `17c,d`) | **553.00** | **553.38** (`cTB_16`) / **539.45** (`strict_PB_Dmax`) | **647.81** | **650.06** (`cTB_17`) / **635.85** (`strict_PB_Dmax`) | `RelationRankTierB` (`r = 4, 5, 6`) + cell-coupled `D_max` + clearance sub-cells |
| 4. Planes `P / P1` (`16d` / `17e`) | 523.39 | — | 614.64 | — | Intermediate `Budget.AllOK` (`rho_min = 3` / `P, P1` prefix rounding) |
| 5. `Thm G + Lemma X` (`16e` / `17f`) | **501.22** | **501.16** (`AllOK DP`) / **484.87** (`AllOK TB`) | **583.78** | **585.46** (`AllOK DP`) / **568.34** (`AllOK TB`) | Maximal `Budget.AllOK(rho_min = 2)` shifts via `theorem_G_T3w` + `lemma_X3_log_prod` |
| 6. `PB + R++` (`16f` / `17g`) **Staged `B_target`** | **487.82** | **462.26** (Track A & Track B, `baseLcm` & `D_16`) | **561.98** | **542.22** (Track A & Track B, `baseLcm` & `D_17`) | Cell-coupled `U_bound` + iterative `B_s` + `D_max` + sharp `M_n` T8 `PB -> PD` |
| 7. `PB + R++` **Scenario `B_scen`** | **468.66** | **462.26** (`Rpp128 TB`) / **469.61** (`Rpp64, r>=5`) | **551.07** | **542.20** (`Rpp128 TB`) / **550.57** (`Rpp64, r>=5`) | Maximal `RppAllOK` scenario ceiling (`M = 128` + Tier B + `(4,7)` + `ex1..ex3` clearance) |

### Cell Decomposition `(r, a_supp, D_cell)` & RelationRank/Tier B Interaction

1. **Rank truncation (`r = 0..3`):** For `n = 16..20`, exact replication of [`RelationRank.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationRank.lean) (`checkSeq333` + `checkSeqGen`) proves **zero survivors** for `r = 1, 2, 3` purely from `rieszDelta(n)`. At `n = 15`, `r = 1, 2` have 0 survivors while `r = 3` leaves `[3, 3, 5]` (`D = 45`), eliminated by [`RelationRankSchur.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationRankSchur.lean).
2. **Upper-rank dominance (`r = 9`):** With exact `schur_amgm_cert` bounds `H(n, 9)` (`81.60 .. 272.86`) and naive Hadamard `gFull(9, a_supp)`, `r = 9` stays below dominant `r = 4..8` cells for all `n = 15..20`.
3. **Where `RelationRankTierB` + `FlagGeometry` + Workstream #2 beat raw DP (`n = 15..20`):**
   - `r = 4` Tier B caps (`rank4_a5_bound_*`, `rank4_supp6_det_le_*`, `rank4_supp7_pair_bounds_*`, `rank4_a_ge_8_det_bound`) + exact `1/4`/`2/9`/piecewise `ex1` `qmax(t)` (`760..966 × 10⁻⁴`)/`ex2..ex8` `L2`-center clearance sub-cells + **`R4Sum1Cert`/`R4OutCert` `(4, 7, 126)` Schur bounds (`H4_126_EFF = 348, 433, 529.5, 638.5, 749, 871`)** + **uncapped `(4, 7, 171)` (`scaled_clearance_ge_quarter_margin_of_ge_15`)** keep `(4, a ≥ 5)` below `r ≥ 5` for `n = 15..20`!
   - `r = 5` (`dlimTB15..18` caps for `a = 6..11`, inherited monotonically for `n = 19, 20`) and `r = 6` (`a=8: 36015`, `a=10: 178605`, `a≥11 ∧ n≤18: 337000`) lower `AllOK` PB by `9.3 .. 15.5` nats and keep `Stage 1 Unshifted PB` at `465.34, 553.40, 650.07, 755.62, 871.23, 996.13`.
4. **Extended Schur AM-GM & `(4, 7, 126)` certificates in [`StagedCells.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean) §4:**
   - `schur_H_{nineteen,twenty}_r{3..9}` (`H(19, 3..9) = 851.09..222.54`, `H(20, 3..9) = 985.58..272.86`) and `schur_H_{fifteen..eighteen}_r9`.
   - `schur_H_{fifteen,sixteen,seventeen,nineteen,twenty}_r4_{sum1,out}` via pure-kernel `checkR4Sum1Cert` / `checkR4OutCert`.

---

## 3. Two-Stage `PB -> PD` Results & Multi-Stage T8 Shift Traces

We run two distinct Stage 1 priors for Stage 2 (`RppAllOK` with targeted `M = 64` + `M = 128` upgrades from `BudgetTablesExt` §6–7) using cell-coupled `checkDmaxWitnessCellRow` and iterative-`B_s` non-circular T8 progressions:
- **Track A (`strict_PB_to_PD`, `S = 3..5` stages from `a_strict_dmax`):** Starts from **Prime-Free Stage 1 (`strict_PB_Dmax`)** (`451.63, 539.45, 635.85, 741.12, 856.44, 981.03`), built in `1..2` prime-free stages (`t3w_ok_Q` + `checkDmaxWitnessCellRow`) with **zero `hcoloop`**.
- **Track B (`allok_PB_to_PD`, `S = 1` stage from `a^(0) = a_allok`):** Starts from `Budget.AllOK(2, n, ...)` prime-free `PB` (`411.74, 484.87, 568.34, 658.32, 756.92, 867.34`).

### Stage 1 & Final Stage 2 Shifts (`M = 128`)

| `n` | `a_strict_dmax` (`Stage 1 Dmax`) | `a_allok` (`Stage 1 AllOK`) | Stage 2 Final `a_stage2` (`Track A & Track B`) |
|---:|---|---|---|
| **15** | `[9, 15, 14, 6, 0, ...]` | `[11, 10, 13, 14, 15, 14, 12, 10, 8, 5, 3]` | `[11, 18, 20, 21, 20, 19, 17, 14, 11, 8, 4]` |
| **16** | `[9, 14, 13, 5, 0, ...]` | `[12, 11, 14, 16, 17, 16, 15, 13, 11, 8, 6, 3]` | `[12, 19, 22, 23, 23, 22, 20, 18, 15, 11, 8, 4]` |
| **17** | `[9, 14, 13, 5, 0, ...]` | `[13, 12, 16, 18, 18, 18, 17, 16, 14, 11, 9, 6, 3]` | `[13, 20, 24, 25, 26, 25, 23, 21, 18, 15, 12, 8, 4]` |
| **18** | `[9, 14, 13, 5, 0, ...]` | `[13, 13, 17, 19, 20, 21, 20, 19, 17, 15, 12, 9, 6, 3]` | `[13, 21, 26, 28, 28, 28, 26, 24, 21, 19, 15, 12, 8, 4]` |
| **19** | `[9, 14, 13, 5, 0, ...]` | `[14, 14, 18, 21, 22, 23, 22, 21, 20, 18, 15, 12, 9, 6, 3]` | `[14, 22, 27, 30, 31, 30, 29, 27, 25, 22, 19, 15, 12, 8, 4]` |
| **20** | `[9, 14, 13, 5, 0, ...]` | `[14, 15, 19, 22, 24, 25, 25, 24, 22, 21, 18, 16, 13, 9, 6, 3]` | `[14, 24, 29, 32, 33, 33, 32, 30, 28, 26, 23, 19, 16, 12, 8, 4]` |

---

## 4. Tightened Prime Lists & `log_bound_of_cert_sub` Certificates

Every prime list below is strictly verified in Python `Fraction`/`int` arithmetic (`build_staged_cells.py --verify`) and Lean 4 pure kernel (`decide +kernel` in `StagedCells.lean`) against `log_bound_of_cert_sub (m, k, c, d, N)`, prime-free `D_max` (**298** `checkDmaxWitnessCellRow` witnesses: `72` Stage 1 + `226` Stage 2), and cell-coupled sharp `H₀`-free `checkPDWitnessCellSharp` certificates (**3,328 PD witnesses total** across all advancing `T3w`-failing `(j, k)` pairs).

> Both Track A (`Strict -> PD`, zero `hcoloop`) and Track B (`AllOK -> PD`) reach the exact same final `B_target`, `B_scen`, and prime lists! Only Stage-2 stage counts (`3..5` vs `1`) and `Dm / PD` witness counts differ.

| `k` (`n`) | Divisor `D` | `B_target` (Track A & B) | `p > n + 1` List (`cnt`, range, margin, `(m, k, c, d)`) | `p >= p_min` List (`cnt`, range, margin, `(m, k, c, d)`) | Track A `Dm / PD` | Track B `Dm / PD` |
|---:|---|---:|---|---|---:|---:|
| **16** (`15`) | `720720` | 393.1283 | `75`: `[17..421]`, `+0.0269`, `(394, 16, 544, 10000)` | `p >= 181`: `65`: `[181..577]`, `+1.9118`, `(394, 1, 87, 100)` | 10 / 51 | 7 / 29 |
| **17** (`16`) | `12252240` | 462.2648 | `85`: `[23..487]`, `+0.1142`, `(463, 4, 18, 100)` | **`p >= 257`: `73`: `[257..709]`, `+1.5223`, `(463, 1, 73, 100)`** | 10 / 67 | 7 / 37 |
| **17** (`16`) | `882161280` (`D_16`) | 462.2648 | `85`: `[19..479]`, `+1.1470`, `(463, 1, 73, 100)` | **`p >= 257`: `72`: `[257..709]`, `+0.0401`, `(463, 16, 45, 1000)`** | 18 / 77 | 7 / 37 |
| **18** (`17`) | `12252240` | 542.2157 | `98`: `[19..577]`, `+0.0606`, `(543, 16, 49, 1000)` | **`p >= 257`: `85`: `[257..797]`, `+1.0812`, `(543, 1, 78, 100)`** | 9 / 84 | 7 / 43 |
| **18** (`17`) | `1764322560` (`D_17`) | 542.2157 | `97`: `[19..571]`, `+0.0327`, `(543, 16, 49, 1000)` | **`p >= 257`: `84`: `[257..797]`, `+0.0084`, `(543, 64, 122, 10000)`** | 11 / 91 | 7 / 43 |
| **19** (`18`) | `232792560` | 632.0334 | `111`: `[23..659]`, `+0.0081`, `(633, 64, 151, 10000)` | **`p >= 331`: `96`: `[331..953]`, `+2.1497`, `(633, 1, 96, 100)`** | 13 / 107 | 7 / 51 |
| **19** (`18`) | `33522128640` (`D_18`) | 632.0334 | `110`: `[23..653]`, `+0.0705`, `(633, 16, 6, 100)` | **`p >= 331`: `95`: `[331..947]`, `+0.2599`, `(633, 4, 24, 100)`** | 15 / 109 | 7 / 51 |
| **20** (`19`) | `232792560` | 730.3239 | `126`: `[23..761]`, `+0.0111`, `(731, 32, 211, 10000)` | `p >= 347`: `110`: `[347..1061]`, `+2.9651`, `(731, 1, 67, 100)` | 13 / 116 | 8 / 58 |
| **20** (`19`) | `1005663859200` (`D_19`) | 730.3239 | `125`: `[23..751]`, `+0.4114`, `(731, 1, 67, 100)` | `p >= 347`: `109`: `[347..1051]`, `+4.3692`, `(731, 1, 67, 100)` | 15 / 136 | 8 / 58 |
| **21** (`20`) | `232792560` | 839.3704 | `142`: `[23..877]`, `+0.0741`, `(840, 4, 15, 100)` | `p >= 401`: `124`: `[401..1231]`, `+3.9140`, `(840, 1, 62, 100)` | 14 / 128 | 8 / 65 |
| **21** (`20`) | `1005663859200` (`D_20`) | 839.3704 | `141`: `[23..863]`, `+0.0168`, `(840, 16, 393, 10000)` | `p >= 401`: `123`: `[401..1229]`, `+5.1694`, `(840, 1, 62, 100)` | 17 / 161 | 8 / 65 |

*(Note that [`PrimePowerGate.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/PrimePowerGate.lean) provides `extraPrimePowersFifteen..Eighteen` which do not increase distinct prime factors in `P_all` for `PD`, though they contribute `+10.31`..`+16.09` nats to `N`.)*

---

## 5. Kernel Speed & Footprint Summary

- **Lean 4 build ([`StagedCells.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean)):** `29,597` lines, `18,378` jobs (`0 errors`, `0 warnings`, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). Supporting modules: [`FlagGeometry.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/FlagGeometry.lean) (`6,310` lines, `18,314` jobs) and [`GcdShiftGen.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GcdShiftGen.lean) (`1,343` lines, `18,318` jobs).
- **Total certified cells verified (`checkCellFinal` + `checkCellLambda`):** **4,930 cells** across Stage 1 (`Unshifted`, `strict_PB_Dmax`, `AllOK`) and Stage 2 (`Strict->PD`, `AllOK->PD`, both divisors, including intermediate iterative-`B_s` `stage_cells` tables) for `n = 15..20`.
- **`RatLogCert` Taylor truncation `t` & pool denominators:** `max_t = 20 <= 25`, `max_ds_denom_digits = 6`.
- **Exact `D_max`, cell-coupled sharp `H₀`-free PD, & prime certificates verified:** **298** `checkDmaxWitnessCellRow` stage witnesses (`72` in Stage 1 `strict_PB_Dmax` + `226` in Stage 2), **3,328** `checkPDWitnessCellSharp` / `heavy_class_closed_PD_of_cell_table` stage witnesses, **44** `log_bound_of_cert_sub` certificates, and **10** `(4, 7, 126)` Schur theorems `schur_H_{fifteen,sixteen,seventeen,nineteen,twenty}_r4_{sum1,out}`.
- **Downstream hypothesis boundary:** `strict_PB_Dmax` (`451.63 .. 981.03`) and Track A (`Strict -> PD`, `S = 3..5` T8 stages) use unconditional `RelationRankTierB` (`k = 16..19`) / Tier B + clearance Unshifted DP (`k = 20, 21`) and parameterize only over dual-lattice KZ basis existence + `HasValidCellFlag` dispatch (plus `ForcedPrimePowers` `D_16..D_20` for `_of_forced`); Track B (`AllOK -> PD`, `S = 1` stage) additionally inherits Stage 1 `AllOK` (`hcoloop`) closure. Neither track carries any `ratioScen` or `U_bound` hypothesis.
