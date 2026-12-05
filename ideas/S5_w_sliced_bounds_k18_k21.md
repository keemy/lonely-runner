# S5 `W`-Sliced Staged `PB -> PD` + `PddWaste` + `GenumCaps` Bounds (`k = 18..21`, `n = 17..20`)

**Generated & verified by:** [`tools/wbounds/`](file:///Users/negative/workspace/lonely-runner/tools/wbounds/src/main.rs) (`lr-wbounds rpp-w --M 128`, `schur-w`, `build-w`, `verify-w`), emitted via [`emit_staged_cells_w_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_staged_cells_w_lean.py) into:
- [`StagedCellsW18.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW18.lean) (`3,866` lines)
- [`StagedCellsW19.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW19.lean) (`5,478` lines)
- [`StagedCellsW20.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW20.lean) (`3,220` lines)
- [`StagedCellsW21.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW21.lean) (`3,103` lines)

Backed by Wave 1 Lean modules [`PddWaste.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/PddWaste.lean) (`1,019` lines), [`RppWSlice.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RppWSlice.lean) (`2,227` lines), [`BudgetTablesW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/BudgetTablesW.lean) (`11,886` lines), [`SchurShapeW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeW.lean) (`1,792` lines), [`SchurShapeWCerts.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeWCerts.lean) (`18,119` lines), [`RelationCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationCaps.lean) (`3,788` lines), [`DyadicHorn.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/DyadicHorn.lean) (`3,182` lines), [`GenumCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GenumCaps.lean) (`635` lines), and Rust exhaustive relation-cell enumerator [`tools/genum/`](file:///Users/negative/workspace/lonely-runner/tools/genum/src/main.rs).

**Attribution:** `W`-sliced `R++` (`RppWSlice`, Theorem K + `BudgetTablesW`), `PddWaste` Lemma 3.1 p-adic/divisibility prime-power bonus (`pddExpNat`, `pddBonusList`), `SchurShapeW` / `SchurShapeWCerts`, Hadamard/Schur relation caps (`RelationCaps` `Theorem K` Bernstein certificates & pivot-inverse orbits), dyadic-horn counts (`DyadicHorn`), and exhaustive `n = a` relation enumeration (`genum`) are adapted from **David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner` (Zenodo `10.5281/zenodo.24822932`, `K = 18`)**, integrated with [`StagedCells.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean) (`strictDmaxCells_{17..20}`) and [`ForcedPrimePowers.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/ForcedPrimePowers.lean) (`D17..D20`).

---

## 1. Executive Summary & Comparison (`k = 18..21`)

By partitioning the speed-weight sum $W = \sum_i w(v_i / v_{\max})$ into exact rational intervals $[W_{\mathrm{lo}}, W_{\mathrm{hi}}]$ (`checkWCover`, refined to `1/16` step across `[2.625, 4.125]`), combining $W$-dependent $R^{++}(M = 128)$ caps (`BudgetTablesW`), $W$-dependent Schur-shape bounds $H_W(n, r, W_{\mathrm{lo}})$ (`SchurShapeWCerts`, `target_g = 48`, 12 `c`-bases, Jensen cap `W_lo ≤ 6`), tightened `GenumCaps` (`(5, 7) -> 0` via Theorem K, `r = 5` up to `a = n`, and `(6, 8..9)`), and Lemma 3.1 prime-power divisor bonuses (`PddWaste`), we run a **sound two-stage** pipeline from kernel-verified Stage 1 (`StagedCells.strictDmaxCells_{17..20}`) -> Stage 2 `W`-sliced `PB -> PD` on two parallel tracks:

- **Track P (Pure-Kernel):** Uses unconditional `scCap17..20` (`RelationCaps`) + `FlagGeometry` + `SchurShapeWCerts` with **zero** `GenumCaps` hypotheses. Improves on `StagedCells` (`542.22 / 632.03 / 730.32 / 839.37`) by **`-13.22` to `-20.00` nats**.
- **Track G (`GenumCaps`):** Adds the explicit audited relation-cell cap hypothesis `GenumCaps.HasRelationCellCaps n genumCaps*` (`GenumCaps.lean`), bringing `k = 18..21` down from **`523.04 / 605.79 / 701.22 / 809.37`** (`baseLcm`) and **`523.04 / 606.92 / 707.11 / 815.25`** (`D_forced`) to **`520.74 / 602.82 / 693.20 / 794.07`** (`baseLcm`, **`-2.30` to `-15.29` nats**) and **`520.74 / 602.82 / 694.81 / 798.66`** (`D_forced`, **`-2.30` to `-16.59` nats**).

| `k` (`n`) | Previous `StagedCells` | Prior Track G (`base` / `forced`) | New Track P (`base` / `forced`) | New Track G (`base` / `forced`) | Silver (`k = 19`) | `r = 9` Diagnostic Max |
|---:|---:|---:|---:|---:|---:|---:|
| **18** (`17`) | 542.22 / 542.22 | 523.0372 / 523.0372 | **529.0008** / **529.0008** | **520.7367** / **520.7367** | — | 487.8280 |
| **19** (`18`, Set I) | 632.03 / 632.03 | 606.6995 / 609.1587 | **615.9392** / **615.9392** | **606.1674** / **609.1588** | Set I: **607.81** | 573.5796 |
| **19** (`18`, Set II) | 632.03 / 632.03 | 605.7894 / 606.9229 | *(same Track P)* | **602.8177** / **602.8177** | Set II: **606.20** | 573.5796 |
| **20** (`19`) | 730.32 / 730.32 | 701.2228 / 707.1089 | **710.7578** / **716.6439** | **693.1956** / **694.8056** | — | 664.2034 |
| **21** (`20`) | 839.37 / 839.37 | 809.3663 / 815.2524 | **819.3754** / **825.2615** | **794.0742** / **798.6615** | — | 764.9661 |

> [!NOTE]
> At `k = 19` (`n = 18`), `StagedCellsW19` also kernel-verifies Silver's 102-prime set **`Silver_Q18`** (`{31, 37, 53, 71, 73} ∪ ([127..733] \ {139, 229, 233})`, `p_min = 31`, `p_max = 733`, `log(232792560) + ∑ log Q_18 = 615.2938`), closing both **`G_SetI`** (`+9.1264` margin) and **`G_SetII`** (`+12.4761` margin).

### Harvest Decomposition Summary
1. **Eliminating `(5, 7)` unconditionally (`maxg = 0`) + tightening `r = 5` (`a = 8..n`) & `(6, 8..9)` in `GenumCaps`:** Refuting all `(5, 7)` orbits via Theorem K (`157 / 36 / 11 / 3` orbits at `n = 17..20`) and capping `(5, 8..n)` + `(6, 8..9)` eliminated the low-`W` Stage-2 stall (`[0.5, 2.125]`), collapsing the Stage-2 `baseLcm` regression to `~0.02` nats (`B_scen ≈ B_rppW`) and cutting `D_forced` `PddWaste` regression from `+5.89` nats down to `0.0000` (`k = 18, 19`), `+1.61` (`k = 20`), and `+4.59` (`k = 21`, where `D_forced` still yields net `-7.17` / `-4.59` nats better `log(∏ q)` than `baseLcm`).
2. **Multi-`c` + `target_g = 48` + Jensen crossover fix in `SchurShapeWCerts`:** Expanded `c_bases_for_n` to 12 bases (`c ∈ [1.0, 4.0]`), increased `botGrid` resolution from `24` to `48`, fixed `DirectW`/`SchurWJensen` crossover tie-breaking (`emit_both_at_crossover = true`), and lifted `elev_q` from `11/4` to `6`.
3. **`M = 128` + `1/16` peak `W`-grid in `BudgetTablesW`:** Upgraded `BudgetTablesW.lean` to `M = 128` across `191` slices (`27,558` rows), refining `[2.625, 4.125]` to `1/16` step while keeping Lean build time under `3 min`.

---

## 2. Wave 1 Building Blocks (Pure Kernel `[propext, Classical.choice, Quot.sound]`)

1. **[`PddWaste.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/PddWaste.lean) (`1,019` lines):** Formalizes Silver Lemma 3.1 via `pddExpNat`, `pddBonusList`, `checkDvdFacs` (kernel-verified for `baseLcm` and `D_forced` factors), and `heavy_class_closed_PD_pdd_of_cell_table` / `checkPDWitnessCellSharpPdd`. Note: `(m, a)`-type divisor bonuses require `m` small relative to `D_0`; `D_forced` retains higher `B_target` on `k = 19..21` where `p`-adic factors (`2^5, 3^3`) shift peak intervals or weaken net divisibility efficiency compared to `baseLcm`.
2. **[`RppWSlice.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RppWSlice.lean) (`2,227` lines) & [`BudgetTablesW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/BudgetTablesW.lean) (`11,886` lines):** Formalizes `W`-dependent `withinRppWQ` (`theorem_G_T1_flagFdelta_lt_of_rppAllOKW_of_convex`) and verifies **191 `W` slices** (`27,558` rows) across `n = 17..20` (`M = 128`), giving `a_cap_W(n, W_hi)`. Stage 2 strictly caps each interval at `a_cap_W(n, W_hi)` so `RppAllOKW` holds everywhere on `[W_lo, W_hi]`.
3. **[`SchurShapeW.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeW.lean) (`1,792` lines) & [`SchurShapeWCerts.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeWCerts.lean) (`18,119` lines):** Proves `direct_W_cert`, `schur_W_jensen_cert`, `checkWCover`, `staged_cells_w_sliced_pb_pd_closure`, and `lonelyRunnerPosInt_of_staged_cells_w_sliced_pb_pd`, backed by **1,251 pure-kernel certificates** (`536` `directW`, `715` `schurWJensen`) across `n = 17..20, r = 4..11`.
4. **[`RelationCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationCaps.lean) (`3,788` lines):** Proves `rankR_det_le_scCap17..20` (`Hadamard`/Schur determinant caps), `scCap18_silver_sc_le`, `not_isCounterexample_of_thmKCert` (`Theorem K` degree-8 Bernstein verifier + `thmKDemoCert_ok`), and `checkPivotInvQ` (rational pivot-inverse check).
5. **[`DyadicHorn.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/DyadicHorn.lean) (`3,182` lines):** Formalizes `dyadic_horn_iff`, `card_periodicHornWords_eq_trace`, and `q = 37, 41` cyclic horn-word trace counts (`q37_horn_traces`, `q41_horn_traces`).
6. **[`GenumCaps.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GenumCaps.lean) (`635` lines) & [`tools/genum/`](file:///Users/negative/workspace/lonely-runner/tools/genum/src/main.rs):** Exhaustive `n = a` relation-cell Gram enumeration + Theorem K Bernstein refutation in Rust (`cargo test --release`: `2 passed; 0 failed` in `51.72s`), summarized by `GenumCaps.HasRelationCellCaps` over `genumCaps17`, `genumCaps18_SetI`, `genumCaps18_SetII`, `genumCaps19`, and `genumCaps20`, plus `survivingOrbits17`, `survivingOrbits18_SetI`, `survivingOrbits18_SetII` (`53` orbits in `SetII`), `survivingOrbits19`, `survivingOrbits20`.

---

## 3. Detailed Track Results & Peak Intervals

All 18 `(n, track, divisor)` configurations start from `B0_PB = B_PB_strict = 635.8504 / 741.1174 / 856.4446 / 981.0318` (`StagedCells.strictDmaxCells_{17..20}`).

| `k` (`n`) | Track / Divisor | `D_0` | `B_rppW_only` | `B_scen` | `B_target` | `# iv` | Total `stg` / `Dm` / `PD` | Peak `[W_lo, W_hi]` & Final `a` |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| **18** (`17`) | `P` / `baseLcm` | `12252240` | 528.9708 | 528.9836 | **529.0008** | 6 | 35 / 71 / 693 | `[0.5, 1.875]`, `[13,20,24,26,27,27,26,24,21,18,15,11,7]` |
| **18** (`17`) | `P` / `D_forced` | `1764322560` | 528.9708 | 528.9836 | **529.0008** | 6 | 41 / 81 / 773 | `[0.5, 1.875]`, `[13,20,24,26,27,27,26,24,21,18,15,11,7]` |
| **18** (`17`) | `G` / `baseLcm` | `12252240` | 520.7067 | 520.7241 | **520.7367** | 6 | 36 / 75 / 715 | `[3.375, 3.9375]`, `[13,20,24,25,26,25,24,22,19,16,13,9,5]` |
| **18** (`17`) | `G` / `D_forced` | `1764322560` | 520.7067 | 520.7241 | **520.7367** | 7 | 49 / 104 / 906 | `[3.375, 3.9375]`, `[13,20,24,25,26,25,24,22,19,16,13,9,5]` |
| **19** (`18`) | `P` / `baseLcm` | `232792560` | 615.9091 | 615.9236 | **615.9392** | 6 | 40 / 74 / 945 | `[1.875, 2.375]`, `[13,21,26,28,29,29,28,26,24,21,18,14,11,7]` |
| **19** (`18`) | `P` / `D_forced` | `33522128640` | 615.9091 | 615.9236 | **615.9392** | 6 | 53 / 95 / 1117 | `[1.875, 2.375]`, `[13,21,26,28,29,29,28,26,24,21,18,14,11,7]` |
| **19** (`18`) | `G_SetI` / `baseLcm` | `232792560` | 606.1373 | 606.1408 | **606.1674** | 7 | 53 / 94 / 1163 | `[2.8125, 3.375]`, `[13,21,26,28,28,28,27,25,23,20,17,14,10,6]` |
| **19** (`18`) | `G_SetI` / `D_forced` | `33522128640` | 606.1373 | 609.1356 | **609.1588** | 4 | 34 / 61 / 699 | `[0.5, 2.875]`, `[13,21,26,28,28,28,28,26,24,21,17,14,10,6]` |
| **19** (`18`) | `G_SetII` / `baseLcm` | `232792560` | 602.7877 | 602.7951 | **602.8177** | 7 | 46 / 93 / 1061 | `[2.375, 2.75]`, `[13,21,26,28,29,29,28,26,24,21,18,14,10,6]` |
| **19** (`18`) | `G_SetII` / `D_forced` | `33522128640` | 602.7877 | 602.7951 | **602.8177** | 7 | 56 / 115 / 1210 | `[2.375, 2.75]`, `[13,21,26,28,29,29,28,26,24,21,18,14,10,6]` |
| **20** (`19`) | `P` / `baseLcm` | `232792560` | 709.1601 | 710.4254 | **710.7578** | 4 | 31 / 54 / 748 | `[0.5, 2.5]`, `[14,22,27,30,31,32,31,30,28,25,22,18,15,11,7]` |
| **20** (`19`) | `P` / `D_forced` | `1005663859200` | 709.1601 | 715.7453 | **716.6439** | 3 | 26 / 55 / 600 | `[4.125, 9.5]`, `[9,22,27,30,31,30,29,27,25,22,19,15,12,8,4]` |
| **20** (`19`) | `G` / `baseLcm` | `232792560` | 693.1656 | 693.1780 | **693.1956** | 7 | 52 / 106 / 1265 | `[3.375, 3.875]`, `[14,22,27,30,31,30,30,28,26,24,21,17,13,10,6]` |
| **20** (`19`) | `G` / `D_forced` | `1005663859200` | 693.1656 | 694.6265 | **694.8056** | 7 | 76 / 152 / 1532 | `[4.5, 5.5]`, `[9,22,27,30,31,30,29,27,25,23,20,16,13,9,5]` |
| **21** (`20`) | `P` / `baseLcm` | `232792560` | 813.9376 | 817.3395 | **819.3754** | 4 | 30 / 59 / 853 | `[4.125, 6.0]`, `[9,24,29,32,33,33,32,30,28,26,23,20,16,13,9,5]` |
| **21** (`20`) | `P` / `D_forced` | `1005663859200` | 813.9376 | 824.3500 | **825.2615** | 2 | 17 / 38 / 432 | `[0.5, 4.125]`, `[14,24,29,32,33,33,32,31,29,27,24,21,17,14,10,6]` |
| **21** (`20`) | `G` / `baseLcm` | `232792560` | 794.0441 | 794.0645 | **794.0742** | 7 | 62 / 107 / 1669 | `[3.375, 3.875]`, `[14,24,29,32,33,33,33,32,30,27,24,21,18,14,10,6]` |
| **21** (`20`) | `G` / `D_forced` | `1005663859200` | 794.0441 | 798.5345 | **798.6615** | 5 | 52 / 111 / 1287 | `[0.5, 2.6875]`, `[9,24,29,32,33,34,34,33,31,28,25,22,19,15,11,7]` |

---

## 4. Tightened Prime Lists & `Silver_Q18` (`log_bound_of_cert_sub`)

Representative prime lists verified against `log_bound_of_cert_sub` (`StagedCellsW18..21.lean`):

| `k` (`n`) | Track / Divisor | List Tag | Count | Range `[p_min..p_max]` | `ln(D_0) + ∑ ln p` | Margin vs `B_target` | `cert_sub` `(m, k, c, d)` |
|---:|---|---|---:|---|---:|---:|---|
| **18** (`17`) | `P` / `baseLcm` | `p_gt_18` / `p_ge_257` | 96 / 83 | `[19..569]` / `[257..773]` | 529.0052 / 529.9478 | +0.0044 / +0.9470 | `(530, 128, 1249, 160000)` / `(530, 1, 99, 100)` |
| **18** (`17`) | `G` / `baseLcm` | `p_gt_18` / `p_ge_257` | 95 / 82 | `[19..557]` / `[257..769]` | 521.6213 / 523.2976 | +0.8846 / +2.5609 | `(521, 1, 26, 100)` / `(521, 1, 26, 100)` |
| **18** (`17`) | `G` / `D_forced` | `p_gt_18` / `p_ge_257` | 94 / 81 | `[19..557]` / `[257..761]` | 520.7418 / 521.6223 | +0.0051 / +0.8856 | `(521, 16, 164, 10000)` / `(521, 1, 26, 100)` |
| **19** (`18`) | `P` / `D_forced` | `p_gt_19` / `p_ge_211` / `p_ge_331` | 108 / 96 / 93 | `[23..641]` / `[211..823]` / `[331..937]` | 616.1178 / 615.9458 / 618.5930 | +0.1786 / +0.0066 / +2.6538 | `(616, 1, 6, 100)` |
| **19** (`18`) | `G_SetI` / `baseLcm` | `p_gt_19` / `p_ge_211` / `p_ge_331` | 107 / 96 / 92 | `[23..641]` / `[211..821]` / `[331..929]` | 606.2135 / 609.9014 / 606.7805 | +0.0461 / +3.7340 / +0.6131 | `(607, 16, 52, 1000)` / `(607, 1, 83, 100)` |
| **19** (`18`) | `G_SetI` / `baseLcm` | **`Silver_Q18`** | **102** | `[31..733]` | **615.2938** | **+9.1264** | `(607, 1, 83, 100)` |
| **19** (`18`) | `G_SetII` / `D_forced` | `p_gt_19` / `p_ge_211` / `p_ge_331` | 106 / 95 / 91 | `[23..619]` / `[211..811]` / `[331..919]` | 603.2074 / 608.1607 / 604.9162 | +0.3897 / +5.3430 / +2.0985 | `(603, 1, 18, 100)` |
| **19** (`18`) | `G_SetII` / `baseLcm` | **`Silver_Q18`** | **102** | `[31..733]` | **615.2938** | **+12.4761** | `(603, 1, 18, 100)` |
| **20** (`19`) | `P` / `baseLcm` | `p_gt_20` / `p_ge_347` | 123 / 107 | `[23..743]` / `[347..1039]` | 710.8084 / 712.4090 | +0.0506 / +1.6512 | `(711, 1, 24, 100)` |
| **20** (`19`) | `G` / `baseLcm` | `p_gt_20` / `p_ge_347` | 121 / 105 | `[23..727]` / `[347..1031]` | 695.9297 / 698.5228 | +2.7341 / +5.3272 | `(694, 1, 80, 100)` |
| **20** (`19`) | `G` / `D_forced` | `p_gt_20` / `p_ge_347` | 120 / 104 | `[23..719]` / `[347..1021]` | 697.7118 / 699.9555 | +2.9062 / +5.1499 | `(695, 1, 19, 100)` |
| **21** (`20`) | `P` / `baseLcm` | `p_gt_21` / `p_ge_401` | 139 / 121 | `[23..857]` / `[401..1217]` | 819.3954 / 821.9458 | +0.0201 / +2.5704 | `(820, 16, 39, 1000)` / `(820, 1, 62, 100)` |
| **21** (`20`) | `G` / `baseLcm` | `p_gt_21` / `p_ge_401` | 136 / 117 | `[23..827]` / `[401..1193]` | 795.8081 / 794.0860 | +1.7339 / +0.0118 | `(795, 1, 92, 100)` / `(795, 64, 144, 10000)` |
| **21** (`20`) | `G` / `D_forced` | `p_gt_21` / `p_ge_401` | 135 / 117 | `[23..827]` / `[401..1187]` | 798.6943 / 801.9366 | +0.0328 / +3.2751 | `(799, 4, 8, 100)` / `(799, 1, 33, 100)` |

---

## 5. Verification Scope & Trust Boundaries

1. **Lean 4 Pure-Kernel Verified (`decide +kernel`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - Sequential build of `BudgetTablesW`, `GenumCaps`, `SchurShapeWCerts`, and `StagedCellsW18..21` passed cleanly (`18,400` jobs in `174.52s`, `0` warnings; `BudgetTablesW` + `SchurShapeWCerts` `18,360` jobs in `177.48s`).
   - `PddWaste.checkDvdFacs` on all `baseLcm` & `D_forced` prime-power factorizations.
   - `SchurShapeW.checkWCover` covering `[0, n]` across all `W`-interval tables (`tables_{n}_{track}_{div}_cover`).
   - `StagedCells.checkCellRow` across **100%** of interval final cell tables (`tables_{n}_{track}_{div}_all_ok`).
   - `StagedCells.checkPrimeCert` + `log_bound_of_cert_sub` across **100%** of prime lists (`p_gt_*`, `p_ge_*`, and `Silver_Q18`).
   - Peak interval final advancing stage: `checkCellLambda`, `GcdShiftGen.checkDmaxWitnessCellSharp`, and `PddWaste.checkPDWitnessCellSharpPdd` (plus `pdW_18_G_SetII_baseLcm_i1_s6_Silver_Q18_ok` for `Silver_Q18`).
   - `LonelyRunnerPosInt n ((1 : ℝ) / (n + 1))` endpoint theorems (parameterized over cell dispatch `hcell₁`, `hcell₂`, divisor `hD`, prime product `hq`, plus `GenumCaps.HasRelationCellCaps` on Track G and `h2`/`h3`/`h5` for `_of_forced`).
   - Fast orbit audits in `OrbitAudits` (`GenumCaps.cellMaxg?` across `capAudit_*` and `RelationCaps.checkPivotInvQ` across surviving `(4,6)`/`(5,6)`/`(5,7)` bases).
2. **Exact-Rational Verified in Rust (`lr-wbounds verify-w`):**
   - Independently re-verifies **100%** of all 18 W-sliced tracks (including all non-peak `W` intervals and intermediate Stage-2 transition steps), `RppAllOKW`, `H_W(n, r, W_lo)`, `D_max` witnesses, `PddWaste` witnesses, and prime certificates in exact `BigRat`/`BigUint` arithmetic (`All 18 W-sliced tracks verified cleanly in 8.04s!`).
   - `cargo test --release` in `tools/wbounds`: `3 passed; 0 failed`.
3. **Exhaustive Enumeration & Theorem K Bernstein Refutations in Rust (`tools/genum`):**
   - `cargo test --release` (`test_thmk_certs_n18` and `test_symmetry_equivalence_4_6_5_6_5_7`: `2 passed; 0 failed` in `51.72s`) + exhaustive `n = a` search backing `genumCaps17..20`. (`RelationCaps.not_isCounterexample_of_thmKCert` + `thmKDemoCert_ok` verify Theorem K soundness in Lean kernel, while full multi-orbit Bernstein polynomials are verified in exact rational arithmetic in Rust/Python because Lean kernel `whnf` on degree-8 `polyMulQ` hits heartbeat/recursion limits.)
