# S6 `W`-Sliced Staged `PB → PD` + `PddWaste` + `GenumCaps` Bounds (`k = 7..21`, `n = 6..20`)

**Generated & verified by:** [`tools/wbounds/`](file:///Users/negative/workspace/lonely-runner/tools/wbounds/src/main.rs) (`lr-wbounds`, pure `std` Rust) + [`tools/genum/`](file:///Users/negative/workspace/lonely-runner/tools/genum/src/main.rs) (`lr-genum-v1.0.0-s6`) → [`staged_cells_w_low_data.json`](file:///Users/negative/workspace/lonely-runner/scripts/staged_cells_w_low_data.json) (`6.93s` build, `28` tracks `n = 6..16`) & [`staged_cells_w_data.json`](file:///Users/negative/workspace/lonely-runner/scripts/staged_cells_w_data.json) (`45.83s` build, `18` tracks `n = 17..20`), emitted via [`emit_staged_cells_w_low_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_staged_cells_w_low_lean.py), [`emit_staged_cells_w_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_staged_cells_w_lean.py), and [`emit_genum_caps_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_genum_caps_lean.py) into **Lean 4 pure-kernel modules** (`158,849` lines total, `0` warnings, `0` `sorry`, `0` new `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

**Attribution:** `W`-sliced `R++`, `PddWaste` Lemma 3.1 p-adic prime-power bonus, `SchurShapeW`, Hadamard/Schur `Theorem K` Bernstein certificates & relation caps, `DyadicHorn`, and exhaustive `genum` relation enumeration are adapted from **David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner` (Zenodo `10.5281/zenodo.24822932`, `K = 18`)**, integrated with [`StagedCellsLow.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsLow.lean), [`StagedCells.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean), and [`ForcedPrimePowers.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/ForcedPrimePowers.lean).

---

## 1. Executive Summary (`S5 → S6` Across All `k = 7..21`)

S6 tightens every `W`-sliced bound from `k = 7` to `k = 21` while preserving pure-kernel Lean 4 formalization:

1. **General-`Q` `RppAllOKWQ` & `PddWaste` (`Q = 128`, `ρ_min = 2`, `M = 512`):** Replaced fixed `Q = 8`, `M = 64/128` tables with general-`Q` formalized checkers (`flagFdeltaQ 128`, `PddWaste.checkPDWitnessCellSharpPddQ`, `RppWSlice.rppPassTableFastWQ_sound`, `checkSliceFromCert_soundQ`) across `199` filtered `W`-slices and `36,682` verified rows in `BudgetTablesW` / `BudgetTablesWLow`.
2. **Fine-`W` Schur Shape Certs (`--fine-w --target-g 64`):** Upgraded `SchurShapeWCerts` (`2,023` certs across `k = 18..21`: `938` `directW`, `1,085` `schurWJensen`) and `SchurShapeWCertsLow` (`2,184` certs across `k = 7..17`: `2,003` `directW`, `181` `schurWJensen`), split cleanly into per-`n` submodules with `*Base.lean` + re-exporters. Monotonicity `le_trans` wrappers bridge `TwelveWCerts`, `ThirteenWCerts`, and `MultiRankWTest` seamlessly.
3. **`DP_SHIFT = 22` Full-Rank `RelationCaps` + `checkSeqRR_20` (`Core/17..20` & `Low`):** Fixed full-rank Schur kills & `a ≥ 7` guard in `tools/wbounds/src/sc_caps.rs`, split `RelationCaps.lean` into `RelationCapsCore.lean` (`6,909` lines) + `RelationCaps17..20.lean`, and verified all unconditional `scCap13..20` profile bounds.
4. **`tools/genum` S6 (`lr-genum-v1.0.0-s6`) & Track `BG` for `k = 12..15`:** Added exhaustive relation-cell caps down to `n = 11..14` (`StagedCellsWLowBG.lean`, `4,114` lines, `n = 11..14` Track `BG`, while preserving Tracks `P` & `B` in `StagedCellsWLow.lean` for `ThirteenRunnersW`/`FourteenRunnersW`), tightened `(5, 7) = 0` at `n = 17, 18 (Set II), 19, 20`, added `r = 5` up to `a = n`, `(6, 7..11)`, and `(7, 9)` caps (`540225 / 420175 / 293119` at `n = 18 (Set II), 19, 20`).
5. **Sharp-`M_n` Track-`P` follow-up:** Rebuilt the twelve strictly improved Track-`P` certificates with scale `1 << 20`, padding `1000001/1000000`, and the after-cap rank-4 clearance floor. The `n = 19,20` `baseLcm` gains are `0.2615 + 0.3020 = 0.5635` nats; every non-`P` section and every unaffected `P` section is retained byte-for-byte from S6.

### `k = 7..17` Comparison (`S5 → S6`)

| `k` (`n`) | S5 Best (`B`/`G`) | S6 Track `P` | S6 Track `B` | S6 Best (`B` / `BG` / `G`) | Δ (`S6 Best − S5 Best`) |
|---:|---:|---:|---:|---:|---:|
| **7** (`6`) | 30.1670 (`B`) | 31.3576 | **29.2955** | **29.2955** (`B`) | **−0.8715** |
| **8** (`7`) | 46.8416 (`B`) | 49.4539 | **45.8704** | **45.8704** (`B`) | **−0.9712** |
| **9** (`8`) | 68.2743 (`B`) | 72.8694 | **67.7552** | **67.7552** (`B`) | **−0.5191** |
| **10** (`9`) | 94.1019 (`B`) | 99.2844 | **92.4768** | **92.4768** (`B`) | **−1.6251** |
| **11** (`10`) | 125.5459 (`B`) | 133.4971 | **123.3651** | **123.3651** (`B`) | **−2.1808** |
| **12** (`11`) | 163.2083 (`B`) | 174.8657 | 162.3318 | **156.7495** (`BG`) | **−6.4588** |
| **13** (`12`) | 206.0696 (`B`) | 222.2809 | 205.3232 | **195.1040** (`BG`) | **−10.9656** |
| **14** (`13`) | 254.1521 (`B`) | 274.5328 | 250.3038 | **240.9583** (`BG`) | **−13.1938** |
| **15** (`14`) | 309.6820 (`B`) | 333.0665 | 306.1341 | **294.1236** (`BG`) | **−15.5584** |
| **16** (`15`) | 382.6667 (`G`) | 386.2714 | — | **376.8520** (`G`) | **−5.8147** |
| **17** (`16`) | 448.9125 (`G`) | 447.9002 | — | **443.6721** (`G`) | **−5.2404** |

### `k = 18..21` Comparison (`S5 → S6`)

| `k` (`n`) | S5 Track `P` (`base` / `D_forced`) | S6 Track `P` (`base` / `D_forced`) | S5 Track `G` (`base` / `D_forced`) | S6 Track `G` (`base` / `D_forced`) | Δ Track `G` (`base` / `D_forced`) |
|---:|---:|---:|---:|---:|---:|
| **18** (`17`) | 529.0008 / 529.0008 | **524.6737** / **524.6737** | 520.7367 / 520.7367 | **516.6089** / **516.6089** | **−4.1278** / **−4.1278** |
| **19** (`18`, Set I) | 615.9392 / 615.9392 | **610.9581** / **610.9581** | 606.1674 / 609.1588 | **600.6900** / **604.1242** | **−5.4774** / **−5.0346** |
| **19** (`18`, Set II) | *(same)* | *(same)* | 602.8177 / 602.8177 | **597.3011** / **597.3011** | **−5.5166** / **−5.5166** |
| **20** (`19`) | 710.7578 / 716.6439 | **706.2780** / **712.1641** | 693.1956 / 694.6523 | **687.8362** / **692.1239** | **−5.3594** / **−2.5284** |
| **21** (`20`) | 819.3754 / 825.2615 | **815.3423** / **821.2285** | 794.0742 / 798.6615 | **789.9294** / **795.8155** | **−4.1448** / **−2.8460** |

> [!NOTE]
> At `k = 19` (`n = 18`), S6 `Track G` (`G_SetII`, `597.3011`) beats Silver's `606.20` (`Set II`) by **`-8.90` nats** (`600.6900` beats `Set I` `607.81` by **`-7.12` nats**), while `StagedCellsW19` verifies Silver's `102`-prime ledger **`Silver_Q18`** (`{31, 37, 53, 71, 73} ∪ ([127..733] \ {139, 229, 233})`, `log(D_0) + ∑ log p = 615.2938`) with margins **`+14.6038` nats** (`G_SetI`) and **`+17.9927` nats** (`G_SetII`). Even pure-kernel `Track P` reaches **`610.9581`** (`B_scen = 610.9497`).

---

## 2. Lean 4 Architecture & Module Inventory (`158,849` Lines Total)

Every S6 Lean module compiled via `lake build` with **`0` warnings** and **`0` errors**, and `#print axioms` on representative exported theorems across every module verified strictly `[propext, Classical.choice, Quot.sound]` (with empty axiom set for direct `decide` lemmas in `GenumCaps`/`GenumCapsLow`). Frozen base files (`FastSieve`, `ProductBound`, `ZonotopeKannan`, `ProductBoundQ`, `RelationRank`, `RelationRankLow`, `RelationRankSchur`, `RelationRankTierB`) remain untouched.

- **General-`Q` Core Stack:** `StagedClosure.lean` (`2,311` lines, `flagFdeltaQ`), `PddWaste.lean` (`1,161` lines, `checkPDWitnessCellSharpPddQ`, `heavy_class_closed_PD_pdd_of_cell_tableQ`), `RppWSlice.lean` (`2,791` lines, `RppAllOKWQ`, `rppPassTableFastWQ_sound`, `checkSliceFromCert_soundQ`).
- **Relation-Rank Caps:** `RelationCapsCore.lean` (`6,909` lines), `RelationCaps17..20.lean` (`69` lines each), `RelationCaps.lean` (`11` lines), `RelationCapsLow.lean` (`262` lines) — `7,458` lines total.
- **Fine-`W` Schur Shape Certs (`--target-g 64`):** `SchurShapeWCerts{Base,17..20,.lean}` (`28,704` lines, `2,023` certs: `938` `directW`, `1,085` `schurWJensen`) and `SchurShapeWCertsLow{Base,1,11..16,.lean}` (`36,453` lines, `2,184` certs: `2,003` `directW`, `181` `schurWJensen`) — `65,157` lines total.
- **`W`-Sliced `R++` Budget Tables (`Q = 128`, `ρ_min = 2`, `M = 512`):** `BudgetTablesW{15..20,.lean}` (`31,042` lines across re-exporter + per-`n` tables, right-associated 32-chunk `certTableW_*` grouping for `n = 17..20`) and `BudgetTablesWLow{1,.lean}` (`8,248` lines) — `199` filtered slices (`96` in `BudgetTablesW`, `103` in `BudgetTablesWLow`), `36,682` verified rows total (`23,256` high + `13,426` low), `39,290` lines total.
- **Enumerated Relation Caps:** `GenumCaps.lean` (`649` lines, `n = 17..20`) and `GenumCapsLow.lean` (`547` lines, `n = 11..16`, adding `genumCaps11..14`) — `1,196` lines total.
- **Stage-2 Endpoints (`149` exported `lonelyRunnerPosInt_W_*` theorems):**
  - `StagedCellsWLow.lean` (`6,159` lines, `n = 6..14` `P`/`B`, `46` endpoints)
  - `StagedCellsWLowBG.lean` (`4,114` lines, `n = 11..14` `BG`, `10` endpoints)
  - `StagedCellsW16.lean` (`1,908` lines, `4` endpoints), `StagedCellsW17.lean` (`4,404` lines, `12` endpoints)
  - `StagedCellsW18.lean` (`7,381` lines, `24` endpoints), `StagedCellsW19.lean` (`8,831` lines, `29` endpoints incl. `Silver_Q18`)
  - `StagedCellsW20.lean` (`3,391` lines, `12` endpoints), `StagedCellsW21.lean` (`2,773` lines, `12` endpoints)
  - Total `StagedCellsW*`: `38,961` lines (`exponentiation.threshold 8192`).
- **Downstream Unconditional Dispatch Callers (`0` warnings):** `TwelveWCerts.lean` (`685` lines), `ThirteenWCerts.lean` (`2,867` lines), `MultiRankWTest.lean` (`1,997` lines) + `FlagDispatch`, `TwelveRunnersStaged`, `ThirteenRunnersW`, `FourteenRunnersW`.

---

## 3. Full S6 Per-Track Results (`46` Verified Runs, `Q = 128`, `ρ_min = 2`)

### Low-`k` Runs (`k = 7..17`, `n = 6..16`, `6.93s` Rust build, `1.76s` `verify-w`)

| `k` (`n`) | Track / Divisor | `D_0` | `B_rppW_only` | `B0_PB` | `B_scen` | `B_target` | `# iv` | `stg / dm / pd` | Peak `[W_lo, W_hi]` & Final `a` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **7** (`6`) | `P` / `baseLcm` | `420` | 28.7618 | 35.0743 | 29.6731 | **31.3576** | 1 | 18 / 1 / 41 | `[1/2, 3/1]`, `[69,158,88,47]` |
| **7** (`6`) | `B` / `baseLcm` | `420` | 28.7618 | 30.2561 | 29.2778 | **29.2955** | 1 | 6 / 1 / 13 | `[1/2, 3/1]`, `[69,164,100,47]` |
| **8** (`7`) | `P` / `baseLcm` | `840` | 45.0198 | 56.2034 | 47.1231 | **49.4539** | 1 | 20 / 20 / 47 | `[1/2, 7/2]`, `[67,168,162,94,46]` |
| **8** (`7`) | `B` / `baseLcm` | `840` | 45.0198 | 48.2593 | 45.4088 | **45.8704** | 1 | 8 / 3 / 17 | `[1/2, 7/2]`, `[87,189,162,116,46]` |
| **9** (`8`) | `P` / `baseLcm` | `2520` | 65.8924 | 83.7750 | 71.2447 | **72.8694** | 1 | 10 / 10 / 41 | `[1/2, 4/1]`, `[80,189,196,160,72,31]` |
| **9** (`8`) | `B` / `baseLcm` | `2520` | 65.8924 | 71.4420 | 67.1392 | **67.7552** | 1 | 16 / 22 / 50 | `[1/2, 4/1]`, `[102,236,203,160,112,45]` |
| **10** (`9`) | `P` / `baseLcm` | `2520` | 92.4551 | 117.8924 | 97.7444 | **99.2844** | 1 | 11 / 8 / 53 | `[1/2, 9/2]`, `[112,270,243,205,156,71,23]` |
| **10** (`9`) | `B` / `baseLcm` | `2520` | 91.9212 | 99.7935 | 92.4639 | **92.4768** | 3 | 19 / 10 / 103 | `[1/2, 19/16]`, `[116,277,261,228,184,133,43]` |
| **11** (`10`) | `P` / `baseLcm` | `27720` | 123.3401 | 158.6395 | 129.1742 | **133.4971** | 1 | 12 / 15 / 79 | `[1/2, 5/1]`, `[128,289,283,249,206,152,84,28]` |
| **11** (`10`) | `B` / `baseLcm` | `27720` | 123.3401 | 134.1610 | 123.3548 | **123.3651** | 4 | 20 / 26 / 134 | `[1/2, 7/8]`, `[129,318,311,284,244,195,140,42]` |
| **12** (`11`) | `P` / `baseLcm` | `27720` | 160.7084 | 204.6609 | 166.6074 | **174.8657** | 1 | 9 / 9 / 80 | `[1/2, 11/2]`, `[128,337,323,293,253,206,155,103,41]` |
| **12** (`11`) | `B` / `baseLcm` | `27720` | 159.1149 | 175.4672 | 162.2705 | **162.3318** | 3 | 16 / 23 / 142 | `[1/2, 23/16]`, `[141,340,338,317,282,237,184,128,41]` |
| **12** (`11`) | `BG` / `baseLcm` | `27720` | 156.7244 | 175.4672 | 156.7364 | **156.7495** | 8 | 37 / 71 / 359 | `[1/2, 1/1]`, `[141,348,348,328,293,247,194,137,41]` |
| **13** (`12`) | `P` / `baseLcm` | `360360` | 205.6482 | 261.5096 | 210.7944 | **222.2809** | 1 | 9 / 14 / 100 | `[1/2, 6/1]`, `[154,369,361,337,301,256,207,154,101,40]` |
| **13** (`12`) | `B` / `baseLcm` | `360360` | 201.8548 | 221.8762 | 205.2177 | **205.3232** | 3 | 14 / 13 / 124 | `[1/2, 13/8]`, `[154,370,374,359,329,288,238,183,125,40]` |
| **13** (`12`) | `BG` / `baseLcm` | `360360` | 195.0790 | 221.8762 | 195.0882 | **195.1040** | 12 | 47 / 72 / 518 | `[1/2, 13/8]`, `[154,370,374,359,329,288,238,182,125,40]` |
| **14** (`13`) | `P` / `baseLcm` | `360360` | 248.5995 | 322.6016 | 258.7447 | **274.5328** | 1 | 14 / 31 / 155 | `[1/2, 13/2]`, `[165,401,399,380,348,307,259,207,153,99,39]` |
| **14** (`13`) | `B` / `baseLcm` | `360360` | 248.5082 | 271.4839 | 250.2879 | **250.3038** | 5 | 22 / 40 / 283 | `[1/2, 13/8]`, `[165,402,412,404,379,342,295,242,184,125,39]` |
| **14** (`13`) | `BG` / `baseLcm` | `360360` | 240.8932 | 271.4839 | 240.9537 | **240.9583** | 19 | 91 / 167 / 1241 | `[1/2, 21/16]`, `[165,405,419,411,386,349,302,248,190,131,39]` |
| **15** (`14`) | `P` / `baseLcm` | `360360` | 305.9320 | 395.7800 | 318.1316 | **333.0665** | 1 | 23 / 36 / 289 | `[1/2, 7/1]`, `[160,432,436,422,395,357,312,261,207,138,72,3]` |
| **15** (`14`) | `B` / `baseLcm` | `360360` | 303.3776 | 330.9239 | 306.1098 | **306.1341** | 4 | 18 / 26 / 231 | `[1/2, 31/16]`, `[177,432,444,441,422,389,346,296,240,180,121,38]` |
| **15** (`14`) | `BG` / `baseLcm` | `360360` | 294.0786 | 330.9239 | 294.1176 | **294.1236** | 9 | 29 / 59 / 499 | `[1/2, 2/1]`, `[176,432,443,440,421,388,345,294,238,179,120,38]` |
| **16** (`15`) | `P` / `baseLcm` | `720720` | 386.2414 | 451.6320 | 386.2568 | **386.2714** | 2 | 6 / 16 / 102 | `[1/2, 63/16]`, `[188,290,334,345,336,314,284,246,200,148,92]` |
| **16** (`15`) | `G` / `baseLcm` | `720720` | 376.8219 | 451.6320 | 376.8390 | **376.8520** | 18 | 89 / 213 / 1370 | `[1/2, 27/16]`, `[188,290,335,358,362,348,319,280,232,178,119]` |
| **17** (`16`) | `P` / `D_forced` | `882161280` | 447.8702 | 539.4469 | 447.8929 | **447.9002** | 12 | 77 / 190 / 1290 | `[1/2, 25/16]`, `[198,310,364,396,407,398,375,339,295,243,185,124]` |
| **17** (`16`) | `P` / `baseLcm` | `12252240` | 447.8702 | 539.4469 | 447.8929 | **447.9002** | 12 | 70 / 185 / 1332 | `[1/2, 25/16]`, `[198,310,364,396,407,398,375,339,295,243,185,124]` |
| **17** (`16`) | `G` / `D_forced` | `882161280` | 443.6420 | 539.4469 | 443.6687 | **443.6721** | 11 | 64 / 181 / 1157 | `[1/2, 41/16]`, `[198,310,364,382,387,378,354,319,275,224,167,108]` |
| **17** (`16`) | `G` / `baseLcm` | `12252240` | 443.6420 | 539.4469 | 443.6687 | **443.6721** | 11 | 53 / 136 / 1013 | `[1/2, 41/16]`, `[198,310,364,382,387,378,354,319,275,224,167,108]` |

### High-`k` Runs (`k = 18..21`, `n = 17..20`, `45.83s` Rust build, `11.22s` `verify-w`)

| `k` (`n`) | Track / Divisor | `D_0` | `B_rppW_only` | `B0_PB` | `B_scen` | `B_target` | `# iv` | `stg / dm / pd` | Peak `[W_lo, W_hi]` & Final `a` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **18** (`17`) | `P` / `D_forced` | `1764322560` | 524.6437 | 635.8504 | 524.6695 | **524.6737** | 19 | 155 / 284 / 2814 | `[1/2, 25/16]`, `[209,330,393,432,449,445,427,395,354,305,250,190,126]` |
| **18** (`17`) | `P` / `baseLcm` | `12252240` | 524.6437 | 635.8504 | 524.6695 | **524.6737** | 18 | 124 / 228 / 2512 | `[1/2, 25/16]`, `[209,330,393,432,449,445,427,395,354,305,250,190,126]` |
| **18** (`17`) | `G` / `D_forced` | `1764322560` | 516.5789 | 635.8504 | 516.6056 | **516.6089** | 22 | 176 / 426 / 3282 | `[1/2, 37/16]`, `[209,330,393,419,433,429,410,379,338,289,234,175,113]` |
| **18** (`17`) | `G` / `baseLcm` | `12252240` | 516.5789 | 635.8504 | 516.6056 | **516.6089** | 22 | 151 / 337 / 2879 | `[1/2, 37/16]`, `[209,330,393,419,433,429,410,379,338,289,234,175,113]` |
| **19** (`18`) | `P` / `D_forced` | `33522128640` | 610.9280 | 741.1174 | 610.9524 | **610.9581** | 16 | 164 / 311 / 3589 | `[5/2, 45/16]`, `[216,350,421,452,464,466,451,424,387,341,289,232,171,108]` |
| **19** (`18`) | `P` / `baseLcm` | `232792560` | 610.9280 | 741.1174 | 610.9497 | **610.9581** | 15 | 120 / 243 / 2928 | `[35/16, 37/16]`, `[219,350,421,454,473,475,461,433,396,350,298,240,179,115]` |
| **19** (`18`) | `G_SetI` / `D_forced` | `33522128640` | 600.6599 | 741.1174 | 604.0529 | **604.1242** | 4 | 41 / 85 / 826 | `[1/2, 45/16]`, `[219,350,421,452,464,466,451,424,387,341,289,232,171,108]` |
| **19** (`18`) | `G_SetI` / `baseLcm` | `232792560` | 600.6599 | 741.1174 | 600.6792 | **600.6900** | 15 | 140 / 251 / 2987 | `[1/2, 35/16]`, `[219,350,421,455,476,478,463,436,399,353,300,242,181,117]` |
| **19** (`18`) | `G_SetII` / `D_forced` | `33522128640` | 597.2710 | 741.1174 | 597.2913 | **597.3011** | 18 | 184 / 409 / 3780 | `[1/2, 33/16]`, `[219,350,421,456,478,480,466,439,401,355,303,245,183,119]` |
| **19** (`18`) | `G_SetII` / `baseLcm` | `232792560` | 597.2710 | 741.1174 | 597.2913 | **597.3011** | 17 | 119 / 250 / 3000 | `[1/2, 33/16]`, `[219,350,421,456,478,480,466,439,401,355,303,245,183,119]` |
| **20** (`19`) | `P` / `D_forced` | `1005663859200` | 706.1685 | 856.4446 | 712.0444 | **712.1641** | 3 | 27 / 59 / 695 | `[1/2, 53/16]`, `[229,369,449,486,500,502,492,469,436,394,344,289,230,168,104]` |
| **20** (`19`) | `P` / `baseLcm` | `232792560` | 706.1685 | 856.4446 | 706.2414 | **706.2780** | 4 | 37 / 64 / 899 | `[37/16, 51/16]`, `[229,369,449,486,500,504,494,471,438,395,346,291,232,170,106]` |
| **20** (`19`) | `G` / `D_forced` | `1005663859200` | 687.8062 | 856.4446 | 691.9746 | **692.1239** | 4 | 45 / 99 / 925 | `[1/2, 51/16]`, `[229,369,449,486,500,504,494,471,438,395,346,291,232,170,106]` |
| **20** (`19`) | `G` / `baseLcm` | `232792560` | 687.8062 | 856.4446 | 687.8202 | **687.8362** | 12 | 110 / 230 / 2672 | `[1/2, 39/16]`, `[229,369,449,487,511,518,508,485,451,408,359,303,243,180,115]` |
| **21** (`20`) | `P` / `D_forced` | `1005663859200` | 813.4218 | 981.0318 | 821.2123 | **821.2285** | 2 | 19 / 40 / 511 | `[4/1, 10/1]`, `[144,388,476,520,537,536,522,495,460,417,369,316,259,200,139,78]` |
| **21** (`20`) | `P` / `baseLcm` | `232792560` | 813.4218 | 981.0318 | 815.1400 | **815.3423** | 3 | 26 / 52 / 728 | `[1/2, 49/16]`, `[238,388,476,520,540,551,545,527,496,457,410,357,299,238,174,108]` |
| **21** (`20`) | `G` / `D_forced` | `1005663859200` | 787.3337 | 981.0318 | 795.4537 | **795.8155** | 3 | 31 / 67 / 783 | `[1/2, 61/16]`, `[238,388,476,520,537,540,533,515,485,446,399,347,290,229,166,101]` |
| **21** (`20`) | `G` / `baseLcm` | `232792560` | 787.3337 | 981.0318 | 789.9091 | **789.9294** | 5 | 50 / 89 / 1333 | `[1/2, 45/16]`, `[238,388,476,520,543,555,550,531,501,461,414,361,303,241,177,111]` |

---

## 4. `lr-genum-v1.0.0-s6` Cell Caps (`GenumCaps` & `GenumCapsLow`)

- **`n = 11` (`k = 12`, `9` cells):** `(2,4)=0, (2,5)=0, (2,7)=0, (3,4)=0, (3,5)=0, (3,6)=0, (4,5)=55, (4,6)=0, (4,7)=600`.
- **`n = 12` (`k = 13`, `11` cells):** `(2,4)=0, (2,5)=0, (2,6)=0, (3,4)=0, (3,5)=0, (3,6)=0, (4,5)=55, (4,6)=0, (4,7)=470, (4,8)=525, (5,7)=2399`.
- **`n = 13` (`k = 14`, `9` cells):** `(3,4)=0, (3,5)=0, (3,6)=0, (3,7)=57, (4,5)=55, (4,6)=0, (4,7)=308, (4,8)=441, (5,7)=2208`.
- **`n = 14` (`k = 15`, `10` cells):** `(3,4)=0, (3,5)=0, (3,6)=0, (3,7)=0, (4,5)=0, (4,6)=0, (4,7)=99, (4,8)=315, (4,9)=366, (5,7)=1491`.
- **`n = 15` (`k = 16`, `19` cells, `88.85s`):** `(4,5..7)=0, (4,8)=225, (4,9)=135, (4,10..15)=0, (5,6)=179, (5,7)=899, (5,8)=1530, (5,9)=1785, (5,10)=3199, (6,7)=7499, (6,8)=13048, (6,9)=84035`.
- **`n = 16` (`k = 17`, `21` cells, `44.76s`):** `(4,5..16)=0, (5,6)=179, (5,7)=548, (5,8)=1162, (5,9)=1548, (5,10)=2158, (6,7)=5999, (6,8)=12538, (6,9)=73999, (6,10)=84035`.
- **`n = 17` (`k = 18`, `26` cells, `199.05s`):** `(4,5..17)=0, (5,6)=0, (5,7)=0, (5,8)=960, (5,9)=1503, (5,10)=2199, (5,11)=2599, (5,12)=3099, (5,13)=3022, (5,14)=3498, (6,7)=5364, (6,8)=11999, (6,9)=53999, (6,10)=60025`.
- **`n = 18` Set I (`k = 19`, `24` cells, `23.01s`):** `(4,5..18)=0, (5,6)=0, (5,7)=542, (5,8)=879, (5,9)=1999, (5,10)=2625, (5,11)=2673, (5,12)=3267, (6,7)=4999, (6,8)=21875, (6,9)=42875`.
- **`n = 18` Set II (`k = 19`, `33` cells, `381.26s`):** `(4,5..18)=0, (5,6)=0, (5,7)=0, (5,8)=499, (5,9)=1259, (5,10)=1899, (5,11..18)=2499, (6,7)=4999, (6,8)=11999, (6,9)=36999, (6,10)=42875, (6,11)=42875, (7,9)=540225`.
- **`n = 19` (`k = 20`, `35` cells, `134.15s`):** `(4,5..19)=0, (5,6..7)=0, (5,8)=449, (5,9)=549, (5,10)=1349, (5,11)=1593, (5,12)=1749, (5,13)=1999, (5,14)=1728, (5,15..17)=1599, (5,18..19)=1999, (6,7)=4999, (6,8)=9999, (6,9)=31999, (6,10)=39375, (6,11)=37125, (7,9)=420175`.
- **`n = 20` (`k = 21`, `37` cells, `250.49s`):** `(4,5..20)=0, (5,6..7)=0, (5,8)=299, (5,9)=449, (5,10)=1199, (5,11)=1415, (5,12)=1460, (5,13)=1483, (5,14)=1149, (5,15..18)=1299, (5,19)=1573, (5,20)=1799, (6,7)=4999, (6,8)=8499, (6,9)=28999, (6,10)=36499, (6,11)=37125, (7,9)=293119`.
