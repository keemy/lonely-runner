# S5 `W`-Sliced Staged `PB -> PD` + `PddWaste` + `GenumCaps` Bounds (`k = 18..21`, `n = 17..20`)

**Generated & verified by:** [`build_staged_cells_w.py`](file:///Users/negative/workspace/lonely-runner/scripts/build_staged_cells_w.py) (`--workers 6`, `--verify-only`) -> [`staged_cells_w_data.json`](file:///Users/negative/workspace/lonely-runner/scripts/staged_cells_w_data.json), emitted via [`emit_staged_cells_w_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_staged_cells_w_lean.py) into:
- [`StagedCellsW18.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW18.lean) (`4,022` lines)
- [`StagedCellsW19.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW19.lean) (`9,410` lines)
- [`StagedCellsW20.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW20.lean) (`7,223` lines)
- [`StagedCellsW21.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW21.lean) (`7,157` lines)

Backed by Wave 1 Lean modules [`PddWaste.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/PddWaste.lean) (`1,019` lines), [`RppWSlice.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RppWSlice.lean) (`2,227` lines), [`BudgetTablesW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/BudgetTablesW.lean) (`8,939` lines), [`SchurShapeW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeW.lean) (`1,792` lines), [`SchurShapeWCerts.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeWCerts.lean) (`10,196` lines), [`RelationCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationCaps.lean) (`3,788` lines), [`DyadicHorn.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/DyadicHorn.lean) (`3,182` lines), [`GenumCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GenumCaps.lean) (`481` lines), and Rust exhaustive relation-cell enumerator [`tools/genum/`](file:///Users/negative/workspace/lonely-runner/tools/genum/src/main.rs) (`4,266` lines across `src/*.rs`).

**Attribution:** `W`-sliced `R++` (`RppWSlice`, Theorem K + `BudgetTablesW`), `PddWaste` Lemma 3.1 p-adic/divisibility prime-power bonus (`pddExpNat`, `pddBonusList`), `SchurShapeW` / `SchurShapeWCerts`, Hadamard/Schur relation caps (`RelationCaps` `Theorem K` Bernstein certificates & pivot-inverse orbits), dyadic-horn counts (`DyadicHorn`), and exhaustive `n = a` relation enumeration (`genum`) are adapted from **David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner` (Zenodo `10.5281/zenodo.24822932`, `K = 18`)**, integrated with [`StagedCells.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean) (`strictDmaxCells_{17..20}`) and [`ForcedPrimePowers.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/ForcedPrimePowers.lean) (`D17..D20`).

---

## 1. Executive Summary & Comparison (`k = 18..21`)

By partitioning the speed-weight sum $W = \sum_i w(v_i / v_{\max})$ into exact rational intervals $[W_{\mathrm{lo}}, W_{\mathrm{hi}}]$ (`checkWCover`), combining $W$-dependent $R^{++}(M = 64)$ caps (`BudgetTablesW`), $W$-dependent Schur-shape bounds $H_W(n, r, W_{\mathrm{lo}})$ (`SchurShapeWCerts`), and Lemma 3.1 prime-power divisor bonuses (`PddWaste`), we run a **sound two-stage** pipeline from kernel-verified Stage 1 (`StagedCells.strictDmaxCells_{17..20}`) -> Stage 2 `W`-sliced `PB -> PD` on two parallel tracks:

- **Track P (Pure-Kernel):** Uses unconditional `scCap17..20` (`RelationCaps`) + `FlagGeometry` + `SchurShapeWCerts` with **zero** `GenumCaps` hypotheses. Improves on `StagedCells` (`542.22 / 632.03 / 730.32 / 839.37`) by **`-12.76` to `-19.99` nats**.
- **Track G (`GenumCaps`):** Adds the explicit audited relation-cell cap hypothesis `GenumCaps.HasRelationCellCaps n genumCaps*` (`GenumCaps.lean`), bringing `k = 19` (`n = 18`) down to **`606.70`** (Set I, beating Silver Set I **`607.81`**) and **`605.79`** (Set II, beating Silver Set II **`606.20`**) on `baseLcm = 232792560`, and extending `W`-sliced + `genum` bounds cleanly to `k = 18, 20, 21`.

| `k` (`n`) | Previous `StagedCells` (`PB→PD`) | Track P (`baseLcm` / `D_forced`) | Track G (`baseLcm` / `D_forced`) | Silver (`k = 19`) | `r = 9` Diagnostic Max (`W`-sliced) |
|---:|---:|---:|---:|---:|---:|
| **18** (`17`) | 542.22 / 542.22 | **529.4525** / **529.4525** | **523.0372** / **523.0372** | — | 487.8280 |
| **19** (`18`, Set I) | 632.03 / 632.03 | **616.2962** / **616.2962** | **606.6995** / **609.1587** | Set I: **607.81** | 573.7399 |
| **19** (`18`, Set II) | 632.03 / 632.03 | *(same Track P)* | **605.7894** / **606.9229** | Set II: **606.20** | 573.7399 |
| **20** (`19`) | 730.32 / 730.32 | **710.9283** / **716.6439** | **701.2228** / **707.1089** | — | 664.2034 |
| **21** (`20`) | 839.37 / 839.37 | **819.3753** / **825.2614** | **809.3663** / **815.2524** | — | 765.6259 |

> [!NOTE]
> At `k = 19` (`n = 18`), `StagedCellsW19` also kernel-verifies Silver's 102-prime set **`Silver_Q18`** (`{31, 37, 53, 71, 73} ∪ ([127..733] \ {139, 229, 233})`, `p_min = 31`, `p_max = 733`, `log(232792560) + ∑ log Q_18 = 615.2938`), closing both **`G_SetI`** (`+8.5943` margin) and **`G_SetII`** (`+9.5044` margin).

---

## 2. Wave 1 Building Blocks (Pure Kernel `[propext, Classical.choice, Quot.sound]`)

1. **[`PddWaste.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/PddWaste.lean) (`1,019` lines):** Formalizes Silver Lemma 3.1 via `pddExpNat`, `pddBonusList`, `checkDvdFacs` (kernel-verified for `baseLcm` and `D_forced` factors), and `heavy_class_closed_PD_pdd_of_cell_table` / `checkPDWitnessCellSharpPdd`. Note: `(m, a)`-type divisor bonuses require `m` small relative to `D_0`; `D_forced` retains higher `B_target` on `k = 19..21` where `p`-adic factors (`2^5, 3^3`) shift peak intervals or weaken net divisibility efficiency compared to `baseLcm`.
2. **[`RppWSlice.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RppWSlice.lean) (`2,227` lines) & [`BudgetTablesW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/BudgetTablesW.lean) (`8,939` lines):** Formalizes `W`-dependent `withinRppWQ` (`theorem_G_T1_flagFdelta_lt_of_rppAllOKW_of_convex`) and verifies **123 `W` slices** across `n = 17..20` (`M = 64`), giving `a_cap_W(n, W_hi)`. Stage 2 strictly caps each interval at `a_cap_W(n, W_hi)` so `RppAllOKW` holds everywhere on `[W_lo, W_hi]`.
3. **[`SchurShapeW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeW.lean) (`1,792` lines) & [`SchurShapeWCerts.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeWCerts.lean) (`10,196` lines):** Proves `direct_W_cert`, `schur_W_jensen_cert`, `checkWCover`, `staged_cells_w_sliced_pb_pd_closure`, and `lonelyRunnerPosInt_of_staged_cells_w_sliced_pb_pd`, backed by **791 pure-kernel certificates** across `n = 17..20, r = 4..11`.
4. **[`RelationCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationCaps.lean) (`3,788` lines):** Proves `rankR_det_le_scCap17..20` (`Hadamard`/Schur determinant caps), `scCap18_silver_sc_le`, `not_isCounterexample_of_thmKCert` (`Theorem K` degree-8 Bernstein verifier + `thmKDemoCert_ok`), and `checkPivotInvQ` (rational pivot-inverse check).
5. **[`DyadicHorn.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/DyadicHorn.lean) (`3,182` lines):** Formalizes `dyadic_horn_iff`, `card_periodicHornWords_eq_trace`, and `q = 37, 41` cyclic horn-word trace counts (`q37_horn_traces`, `q41_horn_traces`).
6. **[`GenumCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GenumCaps.lean) (`481` lines) & [`tools/genum/`](file:///Users/negative/workspace/lonely-runner/tools/genum/src/main.rs):** Exhaustive `n = a` relation-cell Gram enumeration + Theorem K Bernstein refutation in Rust (`cargo test --release`: `2 passed; 0 failed` in `80.71s`), summarized by `GenumCaps.HasRelationCellCaps` over `genumCaps17`, `genumCaps18_SetI`, `genumCaps18_SetII`, `genumCaps19`, and `genumCaps20`, plus `survivingOrbits17`, `survivingOrbits18_SetI`, `survivingOrbits18_SetII` (`gSat`, `profile`, `basis`).

---

## 3. Detailed Track Results & Peak Intervals

All 18 `(n, track, divisor)` configurations start from `B0_PB = B_PB_strict = 635.8504 / 741.1174 / 856.4446 / 981.0318` (`StagedCells.strictDmaxCells_{17..20}`).

| `k` (`n`) | Track / Divisor | `D_0` | `B_rppW_only` | `B_scen` | `B_target` | `# iv` | Total `stg` / `Dm` / `PD` | Peak `[W_lo, W_hi]` & Final `a` |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| **18** (`17`) | `P` / `baseLcm` | `12252240` | 529.4225 | 529.4381 | **529.4525** | 6 | 36 / 73 / 699 | `[2.25, 2.625]`, `[13,20,24,25,26,26,25,23,20,17,14,10,6]` |
| **18** (`17`) | `P` / `D_forced` | `1764322560` | 529.4225 | 529.4381 | **529.4525** | 7 | 47 / 90 / 879 | `[2.25, 2.625]`, `[13,20,24,25,26,26,25,23,20,17,14,10,6]` |
| **18** (`17`) | `G` / `baseLcm` | `12252240` | 523.0072 | 523.0246 | **523.0372** | 6 | 31 / 70 / 624 | `[3.25, 3.75]`, `[13,20,24,25,26,25,24,22,19,16,13,9,6]` |
| **18** (`17`) | `G` / `D_forced` | `1764322560` | 523.0072 | 523.0246 | **523.0372** | 6 | 41 / 86 / 737 | `[3.25, 3.75]`, `[13,20,24,25,26,25,24,22,19,16,13,9,6]` |
| **19** (`18`) | `P` / `baseLcm` | `232792560` | 616.2662 | 616.2807 | **616.2962** | 6 | 40 / 66 / 934 | `[1.875, 2.375]`, `[13,21,26,28,29,29,28,26,24,21,18,14,11,7]` |
| **19** (`18`) | `P` / `D_forced` | `33522128640` | 616.2662 | 616.2807 | **616.2962** | 22 | 196 / 374 / 4489 | `[1.875, 2.0]`, `[13,21,26,28,29,29,28,27,24,22,18,15,11,7]` |
| **19** (`18`) | `G_SetI` / `baseLcm` | `232792560` | 606.6695 | 606.6731 | **606.6995** | 8 | 60 / 111 / 1280 | `[2.75, 3.25]`, `[13,21,26,28,28,28,27,25,23,20,17,14,10,6]` |
| **19** (`18`) | `G_SetI` / `D_forced` | `33522128640` | 606.6695 | 608.9685 | **609.1587** | 23 | 212 / 384 / 4723 | `[2.5, 2.75]`, `[9,21,26,28,28,28,28,26,24,21,18,14,10,6]` |
| **19** (`18`) | `G_SetII` / `baseLcm` | `232792560` | 605.7594 | 605.7754 | **605.7894** | 9 | 68 / 123 / 1502 | `[2.75, 3.0]`, `[13,21,26,28,28,28,27,26,23,21,17,14,10,6]` |
| **19** (`18`) | `G_SetII` / `D_forced` | `33522128640` | 605.7594 | 605.7754 | **606.9229** | 27 | 259 / 475 / 5615 | `[2.75, 2.875]`, `[13,21,26,28,28,28,27,26,23,21,17,14,10,6]` |
| **20** (`19`) | `P` / `baseLcm` | `232792560` | 710.8983 | 710.9068 | **710.9283** | 10 | 80 / 153 / 2014 | `[2.5, 3.5]`, `[14,22,27,30,31,31,30,28,26,24,21,17,14,10,6]` |
| **20** (`19`) | `P` / `D_forced` | `1005663859200` | 710.8983 | 715.0926 | **716.6439** | 19 | 164 / 346 / 4295 | `[2.5, 3.5]`, `[9,22,27,30,31,31,30,28,26,24,21,17,14,10,6]` |
| **20** (`19`) | `G` / `baseLcm` | `232792560` | 698.9194 | 701.1900 | **701.2228** | 23 | 216 / 409 / 5345 | `[4.5, 9.5]`, `[13,22,27,30,30,30,29,27,25,22,19,15,12,8,4]` |
| **20** (`19`) | `G` / `D_forced` | `1005663859200` | 698.9194 | 705.5016 | **707.1089** | 23 | 221 / 530 / 5361 | `[3.25, 4.5]`, `[9,21,27,30,30,30,29,28,26,23,20,17,13,9,5]` |
| **21** (`20`) | `P` / `baseLcm` | `232792560` | 815.3800 | 819.1736 | **819.3753** | 15 | 126 / 249 / 3924 | `[1.875, 2.75]`, `[9,23,29,32,33,34,34,33,31,28,25,22,18,15,11,6]` |
| **21** (`20`) | `P` / `D_forced` | `1005663859200` | 815.3800 | 825.0538 | **825.2614** | 18 | 155 / 368 / 4820 | `[2.375, 4.0]`, `[9,21,29,32,33,33,32,31,29,27,24,21,17,14,10,6]` |
| **21** (`20`) | `G` / `baseLcm` | `232792560` | 803.3503 | 808.5694 | **809.3663** | 18 | 175 / 357 / 5016 | `[4.0, 10.0]`, `[14,23,29,32,33,33,32,30,28,26,23,19,16,12,8,4]` |
| **21** (`20`) | `G` / `D_forced` | `1005663859200` | 803.3503 | 814.2276 | **815.2524** | 17 | 161 / 410 / 4709 | `[4.0, 10.0]`, `[9,23,29,32,33,33,32,30,28,26,23,19,16,12,8,4]` |

---

## 4. Tightened Prime Lists & `Silver_Q18` (`log_bound_of_cert_sub`)

Representative prime lists verified against `log_bound_of_cert_sub` (`StagedCellsW18..21.lean`):

| `k` (`n`) | Track / Divisor | List Tag | Count | Range `[p_min..p_max]` | `ln(D_0) + ∑ ln p` | Margin vs `B_target` | `cert_sub` `(m, k, c, d)` |
|---:|---|---|---:|---|---:|---:|---|
| **18** (`17`) | `P` / `baseLcm` | `p_gt_18` / `p_ge_257` | 96 / 83 | `[19..569]` / `[257..773]` | 529.4543 / 529.9478 | +0.0018 / +0.4953 | `(530, 128, 219, 51200)` / `(530, 1, 54, 100)` |
| **18** (`17`) | `G` / `baseLcm` | `p_gt_18` / `p_ge_257` | 95 / 82 | `[19..563]` / `[257..769]` | 523.0794 / 523.2976 | +0.0422 / +0.2604 | `(524, 16, 6, 100)` / `(524, 4, 24, 100)` |
| **18** (`17`) | `G` / `D_forced` | `p_ge_163` / `p_ge_211` | 85 / 83 | `[163..673]` / `[211..727]` | 526.4561 / 525.4792 | +3.4189 / +2.4420 | `(524, 1, 96, 100)` / `(524, 1, 96, 100)` |
| **19** (`18`) | `P` / `baseLcm` | `p_gt_19` / `p_ge_211` / `p_ge_331` | 109 / 97 / 94 | `[23..643]` / `[211..823]` / `[331..941]` | 617.6141 / 616.6144 / 620.4702 | +1.3179 / +0.3182 / +4.1740 | `(617, 1, 70, 100)` |
| **19** (`18`) | `G_SetI` / `baseLcm` | `p_gt_19` / `p_ge_211` / `p_ge_331` | 107 / 96 / 92 | `[23..641]` / `[211..821]` / `[331..929]` | 606.7291 / 609.9014 / 606.7805 | +0.0296 / +3.2019 / +0.0810 | `(607, 4, 75, 1000)` / `(607, 1, 30, 100)` |
| **19** (`18`) | `G_SetI` / `baseLcm` | **`Silver_Q18`** | **102** | `[31..733]` | **615.2938** | **+8.5943** | `(607, 1, 30, 100)` |
| **19** (`18`) | `G_SetII` / `baseLcm` | `p_gt_19` / `p_ge_331` / **`Silver_Q18`** | 107 / 92 / **102** | `[23..641]` / `[331..929]` / `[31..733]` | 605.7961 / 606.7805 / **615.2938** | +0.0067 / +0.9911 / **+9.5044** | `(606, 4, 526, 10000)` / `(606, 1, 21, 100)` |
| **20** (`19`) | `P` / `baseLcm` | `p_gt_20` / `p_ge_347` | 123 / 107 | `[23..743]` / `[347..1039]` | 711.0155 / 712.4090 | +0.0872 / +1.4807 | `(711, 1, 7, 100)` |
| **20** (`19`) | `G` / `baseLcm` | `p_gt_20` / `p_ge_347` | 122 / 106 | `[23..733]` / `[347..1033]` | 702.5269 / 705.4630 | +1.3041 / +4.2402 | `(702, 1, 77, 100)` |
| **21** (`20`) | `P` / `baseLcm` | `p_gt_21` / `p_ge_401` | 139 / 121 | `[23..857]` / `[401..1217]` | 819.3954 / 821.9458 | +0.0201 / +2.5705 | `(820, 16, 39, 1000)` / `(820, 1, 62, 100)` |
| **21** (`20`) | `G` / `baseLcm` | `p_gt_21` / `p_ge_401` | 138 / 120 | `[23..853]` / `[401..1213]` | 809.3746 / 814.8416 | +0.0083 / +5.4753 | `(810, 32, 198, 10000)` / `(810, 1, 63, 100)` |

---

## 5. Verification Scope & Trust Boundaries

1. **Lean 4 Pure-Kernel Verified (`decide +kernel`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - Full regression build across all 12 new modules + `LonelyRunner.ThirteenRunners` passed cleanly (`18,603` jobs, `0` warnings).
   - `PddWaste.checkDvdFacs` on all `baseLcm` & `D_forced` prime-power factorizations.
   - `SchurShapeW.checkWCover` covering `[0, n]` across all `W`-interval tables (`tables_{n}_{track}_{div}_cover`).
   - `StagedCells.checkCellRow` across **100%** of interval final cell tables (`tables_{n}_{track}_{div}_all_ok`).
   - `StagedCells.checkPrimeCert` + `log_bound_of_cert_sub` across **100%** of prime lists (`p_gt_*`, `p_ge_*`, and `Silver_Q18`).
   - Peak interval final advancing stage: `checkCellLambda`, `GcdShiftGen.checkDmaxWitnessCellSharp`, and `PddWaste.checkPDWitnessCellSharpPdd` (plus `pdW_18_G_SetII_baseLcm_i4_s7_Silver_Q18_ok` for `Silver_Q18`).
   - `LonelyRunnerPosInt n ((1 : ℝ) / (n + 1))` endpoint theorems (parameterized over cell dispatch `hcell₁`, `hcell₂`, divisor `hD`, prime product `hq`, plus `GenumCaps.HasRelationCellCaps` on Track G and `h2`/`h3`/`h5` for `_of_forced`).
   - Fast orbit audits in `OrbitAudits` (`GenumCaps.cellMaxg?` across `capAudit_*` and `RelationCaps.checkPivotInvQ` across surviving `(4,6)`/`(5,6)`/`(5,7)` bases).
2. **Exact-Rational Verified in Python (`scripts/build_staged_cells_w.py --verify-only`):**
   - Independently re-verifies **100%** of all non-peak `W` intervals and intermediate Stage-2 transition steps, `RppAllOKW`, `H_W(n, r, W_lo)`, `D_max` witnesses, `PddWaste` witnesses, and prime certificates in exact `Fraction`/`int` arithmetic (`All W-sliced JSON certificates verified cleanly`).
3. **Exhaustive Enumeration & Theorem K Bernstein Refutations in Rust (`tools/genum`):**
   - `cargo test --release` (`test_thmk_certs_n18` and `test_symmetry_equivalence_4_6_5_6_5_7`: `2 passed; 0 failed` in `80.71s`) + exhaustive `n = a` search backing `genumCaps17..20`. (`RelationCaps.not_isCounterexample_of_thmKCert` + `thmKDemoCert_ok` verify Theorem K soundness in Lean kernel, while full multi-orbit Bernstein polynomials are verified in exact rational arithmetic in Rust/Python because Lean kernel `whnf` on degree-8 `polyMulQ` hits heartbeat/recursion limits.)
