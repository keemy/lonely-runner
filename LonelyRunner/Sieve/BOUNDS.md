# Bounds, prime sets, verification benchmarks

Living table for the sieve. Update this file when a bound, prime list, or timing changes.
Handoff / claims: [`HANDOFF.md`](HANDOFF.md). Target is **k = 18..21**. Solver run plan: [`ideas/PLAN_k18_k19.md`](../../ideas/PLAN_k18_k19.md).

**Indexing:** Lean `LonelyRunnerConjecture k` = `k` total runners = `n + 1` moving. Papers' `k` = Lean `n`.
**Threshold:** `D = baseLcm n * ∏ p` must satisfy `ln D ≥ log B(n)`.
**Machine:** Apple M5 Max, 18 cores, Lean `v4.37.0-rc1`, `lr-solver` `-C target-cpu=native`.

Re-run Lean proofs with module targets, not `lake build LonelyRunner` (which rechecks `CoverChecker` `native_decide` in `EightRunners`):

```bash
lake build FastSieve +FastSieve:dynlib LonelyRunner.ThirteenRunners
./tools/solver/target/release/lr-solver bench all
```

---

## Bounds (`H₀`, `log B`)

- **Euclidean (`flagK`):** `log B = −(n/2) ln(H₀ · flagK n)` (`ProductBound`, `ProductBoundExt`, `ProductBoundExtHigh`, `Bounds20_21`).
- **`DualCap + 2D-Voronoi` (`flagKDual`):** `log B = −(n/2) ln(H₀ · flagKDual n)` (`ZonotopeL4`, `ZonotopeAssembly`, `Bounds20_21`, pure kernel `decide`).
- **Unconditional `L₄` (5-bucket `S`-split):** `L₄ + 2D-Voronoi + DualCap` (`ZonotopeAssembly`, `k = 15..19`, pure kernel `decide`).
- **Relation-Rank Tier A (`RelationRank` + `RelationRankLow`), Tier A+ (`RelationRankSchur`), Tier B (`RelationRankTierB`):** discrete-sum Riesz product + Schur `H_{0,r}` + support-prefix PAV `γ(r,a)` + `gFull` + Tier B rank-4/5/6 exact classifications (`k = 16..19` → `465.32 / 553.38 / 650.06 / 755.59`, pure kernel `by decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
- **Staged KZ-Pooling + Cell-Coupled Sharp `U_bound` + `(4,7)` Certificates + `D_max` (`GcdShiftGen`) + Multi-Rank + `R++` (`M = 128`) `PB → PD` (`FlagGeometry`, `GcdShiftGen`, `BudgetTablesExt`, `BudgetTablesLow`, `StagedCells`, `StagedCellsLow`, adapted from David H. Silver `github.com/silverdavi/lonely-runner`, Zenodo `10.5281/zenodo.24662550`):** combines `FlagGeometry` (`6,310` lines, `ex1` 15-piece `qmax(t)` `760..966 × 10⁻⁴`, `ex2`/`ex3` `1868/1905 × 10⁻⁴`, `scaled_clearance_ge_quarter_margin_of_ge_15` uncapped `(4,7,171)` for `n ≥ 19`, and cell-coupled sharp/AM-GM `W`-cancelled `log_prod_le_cell_{sharp,amgm}`), `GcdShiftGen` (`1,343` lines, generalized Rosenfeld `dmaxTable`, per-rank `min(sharp, amgm)` `rankPrefPowN`, and `heavy_class_closed_Dmax_of_cell_table`), `(4,7,126)` Schur certs `R4Sum1Cert`/`R4OutCert` (`n = 15..20`), and `RppAllOK` (`M = 128`). For **`k = 7..15`** (`StagedCellsLow`, `24,239` lines, `r = 0` for `k ≤ 11`, multi-rank `r = 2..7/8` Track B at `k = 12, 13`, `r = 3..8/9` all tracks at `k = 14, 15`): Prime-Free `strict_PB_Dmax` (`35.07 / 56.20 / 83.78 / 117.89 / 158.64 / 204.66 / 261.51 / 322.60 / 395.78`), Stage 1 `AllOK` PB (`30.26 / 48.26 / 71.44 / 99.79 / 134.16 / 175.47 / 221.88 / 271.48 / 330.92`), Track A `Strict → PD` (`31.84 / 50.99 / 73.83 / 101.56 / 134.99 / 175.81 / 223.54 / 275.52 / 333.87`), Track B `AllOK → PD` (`30.17 / 47.21 / 68.64 / 96.48 / 129.46 / 168.69 / 213.68 / 260.95 / 319.54`) across `9` baseline certs + `26` Schur `H` certs + `1,931` cells + `216` `D_max` + `1,592` PD witnesses + `46` prime certs. For **`k = 16..21`** (`StagedCells`, `29,597` lines, `r ≥ 4`, `M = 128`): Stage 1 Unshifted PB (`465.34 / 553.40 / 650.07 / 755.62 / 871.23 / 996.13`), Prime-Free `strict_PB_Dmax` (`451.63 / 539.45 / 635.85 / 741.12 / 856.44 / 981.03`), and **Track A `Strict → PD` (zero `hcoloop`) collapses identically onto Track B `AllOK → PD` and the `R++(M=128)` floor everywhere (`baseLcm` and `D_forced`): `393.13 / 462.26 / 542.22 / 632.03 / 730.32 / 839.37`** (beating Silver's `487.82` at `k = 17` and `561.98` at `k = 18` unconditionally!), kernel-checked via `decide +kernel` across `4,930` cells, `298` `D_max` + `3,328` PD witnesses, `44` `log_bound_of_cert_sub` thresholds, `10` `(4,7,126)` Schur theorems, and `18` extended `schur_H_*` certs (`n = 15..20`).
- **`W`-Sliced Staged `PB → PD` (`S6` + sharp-`M_n` Track-`P` follow-up) + `PddWaste` + `SchurShapeW` + `RelationCaps` + `GenumCaps` (`k = 7..21`, adapted from Silver `Zenodo 10.5281/zenodo.24822932` `K = 18`, built & verified via Rust [`tools/wbounds/`](../../tools/wbounds/src/main.rs) `lr-wbounds`):** upgrades the entire pipeline to `Q = 128`, `ρ_min = 2`, `M = 512` (`RppAllOKWQ` in `RppWSlice`, `199` filtered slices / `36,682` rows across `BudgetTablesW` + `BudgetTablesWLow`), `DP_SHIFT = 22` full-rank Hadamard/Schur caps + `checkSeqRR_20` in `RelationCaps` (`7,196` lines across `Core/17..20`), `--fine-w --target-g 64` Schur-shape bounds (`2,023` certs in `SchurShapeWCerts` + `2,184` certs in `SchurShapeWCertsLow`), general-`Q` `flagFdeltaQ 128` + `checkPDWitnessCellSharpPddQ 128` in `StagedClosure`/`PddWaste`, and `lr-genum-v1.0.0-s6` exhaustive `GenumCaps`/`GenumCapsLow` (extended down to `n = 11..14` for **Track `BG`** in `StagedCellsWLowBG`). For **`k = 18..21`**, **Track `P`** (pure-kernel, zero `GenumCaps`) lowers `baseLcm` (`D_forced`) to **`524.6737 (524.6737) / 610.9581 (610.9581) / 706.2780 (712.1641) / 815.3423 (821.2285)`**, while **Track `G`** (`GenumCaps`) reaches **`516.6089 / 600.6900 (Set I) / 597.3011 (Set II) / 687.8362 / 789.9294`** on `baseLcm` (and `516.6089 / 604.1242 / 597.3011 / 692.1239 / 795.8155` on `D_forced`), surpassing Silver's `k = 19` Set I (`607.81`) and Set II (`606.20`) by `-7.12` / `-8.90` nats and verifying `Silver_Q18` (`102` primes `[31..733]`, `615.2938`). For **`k = 7..17`**, `StagedCellsWLow` (`P`, `B`), `StagedCellsWLowBG` (`BG` for `k = 12..15`), `W16`, and `W17` drop Best Track (`B`, `BG`, or `G`) to **`29.2955 / 45.8704 / 67.7552 / 92.4768 / 123.3651 / 156.7495 / 195.1040 / 240.9583 / 294.1236 / 376.8520 / 443.6721`**. Summaries: [`ideas/S6_w_sliced_bounds.md`](../../ideas/S6_w_sliced_bounds.md), [`ideas/S5_w_sliced_bounds_k18_k21.md`](../../ideas/S5_w_sliced_bounds_k18_k21.md), [`ideas/S5_w_sliced_bounds_k7_k17.md`](../../ideas/S5_w_sliced_bounds_k7_k17.md).
- **Unconditional KZ / Lemma W+ / Multi-Rank `W`-Sliced Dispatch (`LemmaWPlus`, `FlagDispatch`, `MultiRankWTest`, `TwelveWCerts`, `ThirteenWCerts`):** eliminates all external `hsmall`/`hcell₁`/`hcell₂`/`hcoloop` parameters via formalized weighted-orthogonal KZ dual-basis construction (`exists_kz_flag_weighted_ortho_dual`), Lemma W+ torus-point lifting (`LemmaWPlus.lean`, `1,462` lines), exact rational-radius `RppAllOKWRat 2` across all `0 ≤ s < j` (`FlagDispatch.lean`, `6,753` lines, §1–§8 including general-`n` unconditional small-rank elimination `no_greedy_odd_rank_le_two` for `n ≥ 13` / `no_greedy_odd_rank_three` for `n ≥ 15`, `exists_dual_basis_of_{oddDP,oddDP335,profile_partition,profile_partition_ge3,profile_partition_ge4}` with sharp odd-weight Hadamard overflow `(maxOddLe n)^r_hi` and automatic `0 < D_cap` elimination, `MultiRankShapeCert` `.r0`/`.schurW`/`.directW`, and `log_lt_of_w_sliced_multirank_chains_rat` / `lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat`). Drives **100% unconditional** `W`-sliced proofs for **`k = 12`** (`TwelveWCerts` + `TwelveRunnersStaged.lonelyRunnerConjecture_twelve_W`: `35` primes `[47..241] \ {53,59,61,73}`, `ln D = 183.26 > 183`, `4.59s` EMPTY) and **`k = 13` Track P** (`ThirteenWCerts` + `ThirteenRunnersW.lonelyRunnerConjecture_thirteen_W`: `38` primes `[167..389] \ {173}`, `ln D = 225.58 > 225.5`, two-phase `B_prior` bootstrap `None → 246 → 236 → 224.85`, `47.49s` TIGHT), plus end-to-end multi-rank (`r ≥ 3`) verification in `MultiRankWTest.lean` (`1,993` lines; `0` sorry, `0` new `native_decide`, strictly standard axioms): unconditional prime-free `n = 13` (`k = 14`, `r = 3..8`) bound `log(speedProd v) < 327`, unconditional `scCap13`/`scCap15`/`scCap17` profile partitions (`k = 14, 16, 18`), and full end-to-end `lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` prime-gate instantiation `posInt_thirteen_multirank_W_of_primeDivs` (`52` primes `[109, 131..421]`, `ln D = 300.39 > 300`, `B_prior = some 327`, `scCap13` + `PddWaste` `.pdd`). *(Note: `k = 13` Track B `35p` `[167..373] \ {173}`, `36.39s`, `ln D = 207.73`, remains parameterized on `s0_only_le14` because at `n = 12, j = 2, s = 1` the sound coloop edge `F = Sᶜ` genuinely caps `R ≤ 0.03163` and floors sound multi-rank `W`-sliced bounds near `~224.5`.)*
- `baseLcm n = lcm(2,…,n+1)`. `flagC_ratio_le_21` and `checkDualV2Hyps_six_to_twentyone` hold through `n ≤ 21` (`k ≤ 22`).

| Lean `k` | `n` | `H₀` | Euc `log B` | `DualCap+V2` | `RelRank` Tier B | `Staged PB` (`Dmax` / `AllOK`) | `PB→PD` Track A (`base` / `D_n`) | `PB→PD` Track B (`base` / `D_n`) | `baseLcm n` | Best Lean Bound & Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| ≤ 6 | — | — | — | — | — | — | — | — | — | `SmallCases` / `SixRunners` (`rieszDelta_five_lt_zero`) · **proved** |
| 7 | 6 | 101 | 38.21 | **37.65** (−0.56) | — | 35.07 / 30.26 | **31.84** | **30.17** | 420 | `_dual_v2_six` · **proved** (`SevenRunners`); `StagedCellsLow` |
| 8 | 7 | 157 | 60.57 | **59.69** (−0.88) | — | 56.20 / 48.26 | **50.99** | **47.21** | 840 | `_dual_v2_seven` · **proved** (`EightRunners`); `StagedCellsLow` |
| 9 | 8 | 228 | 89.23 | **88.11** (−1.12) | — | 83.78 / 71.44 | **73.83** | **68.64** | 2520 | `_dual_v2_eight` · **proved** (`NineRunners`); `StagedCellsLow` |
| 10 | 9 | 316 | 124.58 | **123.26** (−1.31) | — | 117.89 / 99.79 | **101.56** | **96.48** | 2520 | `_dual_v2_nine` · **proved** (`TenRunners`); `StagedCellsLow` |
| 11 | 10 | 416 | 167.03 | **165.55** (−1.49) | — | 158.64 / 134.16 | **134.99** | **129.46** | 27720 | `_dual_v2_ten` · **proved** (`ElevenRunners`); `StagedCellsLow` |
| 12 | 11 | 530 | 216.88 | **215.23** (−1.65) | — | 204.66 / 175.47 | **175.81** | **168.69** *(MR)* | 27720 | **unconditional `W`-sliced `35p`** (`TwelveRunnersStaged.lonelyRunnerConjecture_twelve_W`, `183.00`, `4.59s`); `_dual_v2_eleven` (`TwelveRunners`) |
| 13 | 12 | 659 | 274.37 | **272.57** (−1.80) | — | 261.51 / 221.88 | **223.54** | **213.68** *(MR)* | 360360 | **unconditional `W`-sliced Track P `38p`** (`ThirteenRunnersW.lonelyRunnerConjecture_thirteen_W`, `225.50`, `47.49s`); `_dual_v2_twelve` (`ThirteenRunners`) |
| 14 | 13 | 802 | 339.79 | **337.84** (−1.95) | — | **322.60** / **271.48** *(MR)* | **275.52** *(MR)* | **260.95** *(MR)* | 360360 | **unconditional MR `W`-sliced** prime-free `< 327` & `52p` `< 300` (`MultiRankWTest`, `r=3..8`); `_dual_v2_thirteen`; `StagedCellsLow`; open |
| 15 | 14 | 961 | 413.35 | 411.26 (−2.10) | **409.29** *(Tier A+)* | **395.78** / **330.92** *(MR)* | **333.87** *(MR)* | **319.54** *(MR)* | 360360 | `relation_rank_schur_bound_fourteen` (`p ≤ 433`); `StagedCellsLow`; open |
| 16 | 15 | 1133 | 495.30 | 493.07 (−2.24) | 465.32 (−29.98) | **451.63** / 411.74 | **393.13** | **393.13** | 720720 | `StagedCells` (`75` `[17..421]`, `p≥181`: `65 / 577` A & B); `strictDmax` `451.63` |
| 17 | 16 | 1320 | 585.83 | 583.45 (−2.38) | 553.38 (−32.45) | **539.45** / 484.87 | **462.26** | **462.26** | 12252240 | `StagedCells` (`p≥257`: `73 / 709` `base`, `72 / 709` `D_16`, A & B); `strictDmax` `539.45` |
| **18** | **17** | **1522** | 685.12 | 682.61 (−2.51) | 650.06 (−35.06) | **635.85** / 568.34 | **542.22** | **542.22** | 12252240 | `StagedCells` (`p≥257`: `85 / 797` `base`, `84 / 797` `D_17`, A & B); `strictDmax` `635.85` |
| **19** | **18** | **1739** | 793.36 | 790.71 (−2.65) | 755.59 (−37.77) | **741.12** / 658.32 | **632.03** | **632.03** | 232792560 | `StagedCells` (`p≥331`: **`96 / 953`** `base`, **`95 / 947`** `D_18`, A & B); `strictDmax` `741.12` |
| **20** | **19** | **1971** | 910.72 | 907.94 (−2.78) | *(~870.12 num.)* | **856.44** / 756.92 | **730.32** | **730.32** | 232792560 | `StagedCells` (`p≥347`: `110 / 1061` `base`, `109 / 1051` `D_19`, A & B); `strictDmax` `856.44` |
| **21** | **20** | **2217** | 1037.36 | 1034.45 (−2.91) | *(~993.81 num.)* | **981.03** / 867.34 | **839.37** | **839.37** | 232792560 | `StagedCells` (`p≥401`: `124 / 1231` `base`, `123 / 1229` `D_20`, A & B); `strictDmax` `981.03` |

*(Unconditional `L₄`: `k = 15..19` → `411.05 / 492.50 / 582.44 / 681.12 / 788.84`; Tier A `k = 14..19` → `341.51 / 411.30 / 487.46 / 574.44 / 673.30 / 781.12`; Tier A+ `k = 16..19` → `475.29 / 564.72 / 662.90 / 767.96`. Note `RelationRank*`/`StagedCells` use integer-floor `H₀ = 1168/1344/1536/1746` at `k = 16..19`; Track A `StagedCells`/`StagedCellsLow` parameterize over KZ basis existence + cell dispatch, while Track B also requires rank-1 coloop closure `hcoloop`, and `D_16..D_20` come from `ForcedPrimePowers`.)*

`H₀` through `k = 21` are Lean-certified integers (`k = 17..19` sit one below numeric `⌊H₀⌋`; `k = 20, 21` match `1971 / 2217` cleanly).

### `W`-Sliced Bounds (`S6`, `k = 7..17`, Track P / B / BG / G, `StagedCellsWLow` / `WLowBG` / `W16` / `W17`)

*(S6 uses `Q = 128`, `ρ_min = 2`, `M = 512`, `--fine-w --target-g 64`, plus Track `BG` for `k = 12..15`.)*

| `k` (`n`) | S5 Best (`B`/`G`) | S6 Track P (`W`-Sliced) | S6 Track B | S6 Best (`B`, `BG`, or `G`) | Representative S6 Verified Prime Lists (`Best Track`, `log_bound_of_cert_sub`) |
|---:|---:|---:|---:|---:|---|
| **7** (`6`) | 30.17 | 31.3576 | **29.2955** | **29.2955** (`B`) | `p_gt_7`: 8 `[11..37]`; `B43`: 6 `[43..67]` |
| **8** (`7`) | 46.84 | 49.4539 | **45.8704** | **45.8704** (`B`) | `p_gt_8`: 12 `[11..53]`; `B47`: 10 `[47..89]`; `B59`: 9 `[59..101]` |
| **9** (`8`) | 68.27 | 72.8694 | **67.7552** | **67.7552** (`B`) | `p_gt_9`: 17 `[11..73]`; `B73`: 13 `[73..137]` |
| **10** (`9`) | 94.10 | 99.2844 | **92.4768** | **92.4768** (`B`) | `p_gt_10`: 22 `[11..103]`; `B137`: 17 `[137..227]` |
| **11** (`10`) | 125.55 | 133.4971 | **123.3651** | **123.3651** (`B`) | `p_gt_11`: 28 `[13..137]`; `B113`: 22 `[113..233]` |
| **12** (`11`) | 163.21 | 174.8657 | 162.3318 | **156.7495** (`BG`) | `p_gt_12`: 34 `[17..173]`; `B47`: 31 `[47..199]`; `B137`: 28 `[137..281]` |
| **13** (`12`) | 206.07 | 222.2809 | 205.3232 | **195.1040** (`BG`) | `p_gt_13`: 41 `[17..211]`; `B157`: 34 `[157..349]`; `B167`: 33 `[167..353]` |
| **14** (`13`) | 254.15 | 274.5328 | 250.3038 | **240.9583** (`BG`) | `p_gt_14`: 49 `[17..263]`; `B191`: 41 `[191..431]` |
| **15** (`14`) | 309.68 | 333.0665 | 306.1341 | **294.1236** (`BG`) | `p_gt_15`: 59 `[17..313]`; `B211`: 49 `[211..499]` |
| **16** (`15`) | 382.67 | 386.2714 | — | **376.8520** (`G`) | `p_gt_16`: 72 `[17..401]`; `p_ge_181`: 62 `[181..569]` |
| **17** (`16`) | 448.91 | 447.9002 | — | **443.6721** (`G`) | `p_gt_17`: 82 `[19..463]` (`base`) / `[19..461]` (`D_forced`); `p_ge_257`: 70 `[257..683]` |

*(Full S6 breakdown in [`ideas/S6_w_sliced_bounds.md`](../../ideas/S6_w_sliced_bounds.md); prior S5 archive in [`ideas/S5_w_sliced_bounds_k7_k17.md`](../../ideas/S5_w_sliced_bounds_k7_k17.md).)*

### `W`-Sliced Bounds (`S6`, `k = 18..21`, Track P & Track G, `StagedCellsW18..21`)

| `k` (`n`) | S5 Track G (`base` / `D_forced`) | S6 Track P (`baseLcm` / `D_forced`) | S6 Track G (`baseLcm` / `D_forced`) | `B_rppW_only` (`G`) | Frontier Prime Sets (`S6 Track G`, `baseLcm`) |
|---:|---:|---:|---:|---:|---|
| **18** (`17`) | 520.74 / 520.74 | **524.6737** / **524.6737** | **516.6089** / **516.6089** | 516.5789 | `p > 18`: `94` `[19..557]`; `p ≥ 257`: `81` `[257..761]` |
| **19** (`18`, Set I) | 606.17 / 609.16 *(Silver: 607.81)* | **610.9581** / **610.9581** | **600.6900** / **604.1242** | 600.6599 | `p ≥ 331`: `91` `[331..929]`; `p ≥ 211`: `95` `[211..811]`; `Silver_Q18`: `102` `[31..733]` (`615.2938`, `+14.60`) |
| **19** (`18`, Set II) | 602.82 / 602.82 *(Silver: 606.20)* | *(same Track P)* | **597.3011** / **597.3011** | 597.2710 | `p ≥ 331`: `91` `[331..919]`; `p ≥ 211`: `94` `[211..811]`; `Silver_Q18`: `102` `[31..733]` (`+17.99`) |
| **20** (`19`) | 693.20 / 694.65 | **706.2780** / **712.1641** | **687.8362** / **692.1239** | 687.8062 | `p > 20`: `120` `[23..719]`; `p ≥ 347`: `104` `[347..1021]` |
| **21** (`20`) | 794.07 / 798.66 | **815.3423** / **821.2285** | **789.9294** / **795.8155** | 789.9091 | `p > 21`: `135` `[23..827]`; `p ≥ 401`: `117` `[401..1187]` |

*(Full S6 interval, witness, and prime-list breakdown in [`ideas/S6_w_sliced_bounds.md`](../../ideas/S6_w_sliced_bounds.md); prior S5 archive in [`ideas/S5_w_sliced_bounds_k18_k21.md`](../../ideas/S5_w_sliced_bounds_k18_k21.md). Track P has zero `GenumCaps` hypotheses; Track G parameterizes over `GenumCaps.HasRelationCellCaps`, backed by `tools/genum` `lr-genum-v1.0.0-s6` + `RelationCaps.checkPivotInvQ` / `GenumCaps.cellMaxg?`.)*

---

## 2. Prime Sets (Live + Frontier Thresholds)

**Live** = used by a `LonelyRunnerConjecture k` theorem. **Threshold** = Lean threshold + `posInt_*_of_primeDivs` assembler exists; prime divisibility gates open.
*(Intermediate threshold defs `primesFourteen`..`primesEighteen` (Euc), `*Dual` (`k=13..18`), `*L4` (`k=19`), `*RR` (`k=16..19`), and `*RR2` (`k=16..19`) remain defined in `ExtAssemblyHigh` / `ZonotopeAssembly` / `RelationRank*` and are omitted from the main table below for clarity.)*

| `k` | Name | Role | `#` | max `p` | `ln D` | margin | Chain (`ell`) / Engine |
|---:|---|---|---:|---:|---:|---:|---|
| 7 | `primesSix` | **live** (`SevenRunners`) | 8 | 73 | 38.52 | +0.32 | `[2,2,2,7]` `fix0` (`ell=56`), CoverChecker |
| 8 | `primesSeven` | **live** (`EightRunners`) | 12 | 149 | 62.29 | +1.72 | `[2,2,2]` `fix0` (`ell=8`), CoverChecker |
| 9 | `primesEightUniform` | **live** (`NineRunners`) | 18 | 181 | 94.70 | +5.46 | `[3,3]` `fix0` (`ell=9`), FastSieve shards |
| 10 | `primesNineFast` | **live** (`TenRunners`) | 23 | 257 | 126.64 | +2.06 | `[5,2]` `fix0` (`ell=10`), FastSieve shards |
| 11 | `primesTenB` | **live** (`ElevenRunners`) | 32 | 263 | 170.59 | +3.56 | `[2,2,2,2,11]` (`p ≤ 109`, `176`); Idea B `[2,2,2,2]` (`p > 110`, `16`), FastSieve shards |
| 12 | `primesElevenW` | **live unconditional `W`-sliced** (`TwelveRunnersStaged`, rust-trust) | 35 | 241 | 183.26 | **+0.26** `W`-sliced `r=0` | `[2,2,3]` (`ell=12`, excl. `{53,59,61,73}`, drops `251..277`), `lr-solver` EMPTY (`4.59s`) + `rustEmptyLog_sound` |
| 12 | `primesElevenTrust` | **live** (`TwelveRunners`, rust-trust, DualCap+V2) | 41 | 277 | 216.73 | **+1.51** DualCap | `[2,2,3]` (`ell=12`, uniform, excl. `{53,59,61,73}`) w/ `WSHIFT+O4-auto+SmallBitSet`, `lr-solver` EMPTY + `rustEmptyLog_sound` |
| 13 | `primesTwelveW_P` | **live unconditional `W`-sliced** (`ThirteenRunnersW`, Track P, rust-trust) | 38 | 389 | 225.58 | **+0.08** `W`-sliced `r=0` | `[2,2,2,2]` (`ell=16`, excl. `173`, drops `397..439`), `lr-solver` tight-only (`47.49s`) + `rustTightLog_sound` |
| 13 | `primesTwelveTrust` | **live** (`ThirteenRunners`, rust-trust) | 46 | 439 | 273.87 | **+1.30** DualCap | `[2,2,2,2]` (`ell=16`) Idea B, `lr-solver` tight-only + `rustTightLog_sound` |
| 14 | `primesThirteenW_B` | **W-Track B** (`FourteenRunnersW`, rust-trust) | 45 | 379 | 258.41 | **+4.26** `B_target` | `[2,2,2,2,7]` (`ell=112`) via `dom_dfs_prime_lift`, `lr-solver` EMPTY + `rustEmptyLog_sound` |
| 14 | `primesThirteen` | threshold (`DualCap+V2`) | 67 | 367 | 343.46 | +5.62 | greedy `p > n+1` (`ExtAssemblyHigh` / `ZonotopeAssembly`) |
| 15 | `primesFourteenRR2` | threshold (**Tier A+**, drops `439`) | 78 | 433 | 409.44 | +0.15 | greedy `p > n+1` (`RelationRankSchur`) |
| 16 | `primesFifteenTierB` | threshold (**Tier B**, drops `521..491`) | 87 | 487 | 465.32 | +0.00 | greedy `p > n+1` (`RelationRankTierB`; all `p ≤ 487` BitSet4) |
| 17 | `primesSixteenTierB` | threshold (**Tier B**, drops `617..593`) | 100 | 587 | 553.38 | +0.00 | greedy `p > n+1` (`RelationRankTierB`) |
| **18** | `primesSeventeenTierB` | threshold (**Tier B**, drops `719..677`) | 115 | 673 | 650.06 | +0.00 | greedy `p > n+1` (`RelationRankTierB`) |
| **19** | `primesEighteenTierB` | threshold (**Tier B**, drops `827..797`) | 130 | 787 | 755.59 | +0.00 | greedy `p > n+1` (`RelationRankTierB`) |
| **20** | `primesNineteen` | threshold (`Euc` / `DualCap+V2`) | 153 | 947 | 910.72 | +2.78 DualCap | greedy `p > n+1` (`Bounds20_21`) |
| **21** | `primesTwentyDual` | threshold (`DualCap+V2`, drops `1069`) | 171 | 1063 | 1036.64 | +2.19 DualCap | greedy `p > n+1` (`Bounds20_21`) |

### Live lists (`k ≤ 13`)

```text
k=7  primesSix           [41, 47, 53, 59, 61, 67, 71, 73]
k=8  primesSeven         [47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149]
k=9  primesEightUniform  [53, 71, 89, 97, 101, 107, 113, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]
k=10 primesNineFast      [19, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
                          211, 223, 227, 229, 233, 239, 241, 251, 257]
k=11 primesTenB          [31, 43, 53, 97, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163,
                          167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
                          241, 251, 263]
k=12 primesElevenW       [47..241] \ {53,59,61,73} (35 primes, all ell=12; unconditional W-sliced `TwelveRunnersStaged.lonelyRunnerConjecture_twelve_W`, 4.59s; `TwelveRunners` DualCap+V2 uses 41p [47..277] \ {53,59,61,73})
k=13 primesTwelveW_P     [167..389] \ {173} (38 primes, ell=16; unconditional W-sliced Track P `ThirteenRunnersW.lonelyRunnerConjecture_thirteen_W`, 47.49s; `ThirteenRunners` DualCap uses 46p [167..439] \ {173})
```

*(Certified frontier greedy lists for `k = 14..21` are defined in `ExtAssemblyHigh`, `RelationRankSchur`, `RelationRankTierB`, and `Bounds20_21`.)*

### Prime-power bonuses (`PrimePowerGate`, screened `q^e`, `ForcedPrimePowers`)

- **Extra first powers (`PrimePowerGate`):** `q^{e+1} ≤ n+1` extras give `+7.75` (`n=10,11`), `+10.31` (`n=12..15`), `+13.14` (`n=16,17`), `+16.09` nats (`n=18`) in theory, though most unscreened `q^e` have `q`-block survivors.
- **Screened practical prime powers (on Tier B):** `k=16` `361=19²` (`+2.94`), `k=18` `289=17²` (`+2.83`, EMPTY at `2,3,3`) + opt `529`, `k=19` `361` (full EMPTY at `2,2`) + `289` (`+5.78`; w/ borderline `343`: `+7.72`, `129 / p_max=773`). Pure Idea-B `k=19` (`p ≥ 331` + `361, 289`) uses `113` primes up to `p_max = 1063`.
- **Forced `p`-adic divisors (`ForcedPrimePowers.lean`, `scripts/find_forced_divisors.py --mixed`):** Silver's `LiftTree` reductions `D16..D20` (`+4.28..+8.37` nats over `baseLcm`), **but** `find_adversary` proved pure `q`-adic trees (`2^5, 3^3, 5^2` through `M = 256, 81, 125`) fail `100%` of grid points at `n = 16..20`, and `find_mixed_adversary` (`--mixed`) further proved mixed moduli (`2^5 @ M=96, 192`, `3^3 @ M=54, 108`, `5^2 @ M=150`) are **100% obstructed** across all `n = 12..20` (`k = 13..21`; grid witnesses survive only at `n = 6, 8, 10`), ruling out compact mixed-modulus `LiftTree`s (`ℓ₀ > 1`) for `D_16..D_20`.

---

## 3. End-to-End Verification & Build Times

| `k` | Rust `lr-solver` | Lean proof check | Lean module | Notes |
|---:|---|---|---|---|
| 7 | `bench k7` **0.10s** | CoverChecker ~**5s** | `SevenRunners` | 8 primes, kernel `native_decide` |
| 8 | `bench k8` **0.016s** | CoverChecker ~**25–35s** | `EightRunners` | 12 primes, kernel `native_decide` |
| 9 | `bench k9` **0.13s** | FastSieve shards **1.4s** wall | `NineRunners` | 18 shards (`p=181` slowest) |
| 10 | `[5,2]` ~**11s** (192 core-s) | FastSieve shards **53s** wall (~7m core) | `TenRunners` | 23 shards (`p=251` 53s; `p=257` 48s) |
| 11 | orbit-CRT **57.6s** | FastSieve hybrid **~10m** + **4.0h** (`p=263` B) | `ElevenRunners` | kernel-checked; `p=263` 14,455s |
| 12 | `WSHIFT+O4-auto+WGAIN1+HW2+BR4+GPU` **`4.59s`** (`W`-sliced `35p` `[47..241]\{53,59,61,73}` unconditional EMPTY); `41p` DualCap **`5.30s`** (`3×6` v2, `5.65s` v3, `6.42s` v4 `rem=5`; prior CPU `7.39s`; `W`-sliced `B137` `29p` `5.75s`) | glue **4.12s** (`0`w) | `TwelveRunnersStaged` / `TwelveRunners` | **unconditional `W`-sliced `35p`** (`TwelveWCerts` + `FlagDispatch` + `LemmaWPlus`, `0` `hcell`) & DualCap `41p` |
| 13 | `[2,2,2,2]` `O4+WGAIN1+HW2+BR4+GPUv4+NEON`: **unconditional `W`-sliced Track P `38p` `47.49s`** (drops `397..439`; parameterized `s=0`-only Track B `35p` `36.39s`); `46p` DualCap **`1m 45s`** (`104.72s` `3×6`, `159.85s` `1×18`; `p=409`: **`6.30s`** Hybrid / **`7.80s`** GPU-only; prior CPU `~52m` `8T`) | glue **1.7s** (`0`w) | `ThirteenRunnersW` / `ThirteenRunners` | **unconditional `W`-sliced Track P `38p`** (`ThirteenWCerts` + `FlagDispatch` + `LemmaWPlus`, `0` `hcell`) & DualCap `46p` |
| 14 | `[2,2,2,2,7]` (`ell=112`) `dom_dfs_prime_lift` + `GPUv4`: **`474.69s`** total solver (`~346s` combined est wall: `30p` `3×6` `193.20s` sum / `~64.4s` wall + `15p` `1×18` `282.07s`) | `FourteenRunnersW` build **0**w (`0` sorry, `0` new `native_decide`) | `FourteenRunnersW` | `W`-sliced Track `B` (`45p [109, 131, 137, 139..379]`), `rustEmptyLog_sound` |
| 15–21 | — | Pure-kernel `by decide` bound stack (see below) | `ZonotopeAssembly`..`BudgetTablesExt` | thresholds + assemblers; emptiness open |

- **Lean pure-kernel bound & tooling build times:** `ProductBoundExtHigh` (`4.5s`), `ZonotopeL4` (`~55s`), `ZonotopeAssembly` (`~80s`), `RelationRankLow` (`~38s`), `RelationRank` (`~99s`), `RelationRankSchur` (`~142s`), `RelationRankTierB` (36,309 lines), `Bounds20_21`, `ForcedPrimePowers`, `WeightedGain`, `WeightedRounding`, `TorusRppClosure`, `CompositeTightOrbit` (5,661 lines), `CompositeTightLow` (`21.9s`, 14,238 lines: `k = 8, 9, 10, 12, 14, 15, 16`), **`CompositeTightBridge`** (0 warnings: `dvd_speedProd_{twelve,sixteen,eighteen}_of_rustTightLift`), `WeightedShiftC2Gen` (`2m51s`, 958 lines: general-`n` `c2CertGen` + 85 certs for `k = 7, 11, 13, 17`), `FlagGeometry` (`13.58s`, `6,310` lines), `GcdShiftGen` (`6.65s`, `1,343` lines), `BudgetTablesExt` (`3,071` lines) & `BudgetTablesLow` (`1,390` lines), **`StagedCells`** (`29,597` lines), **`StagedCellsLow`** (`24,239` lines), **`StagedPrimeFloors`** (`10,746` lines: `18` Track A variants across `k = 18..20`), the **S6 `W`-sliced stack (`158,849` lines across S6 Lean modules, `Q = 128`, `M = 512`, `0` warnings, strictly `[propext, Classical.choice, Quot.sound]`)** (`StagedClosure` `2,311`, `PddWaste` `1,161`, `RppWSlice` `2,791`, `BudgetTablesW` (`15..20`) `31,042` & `BudgetTablesWLow` (`6..16`) `8,248` (`199` filtered slices, `36,682` rows), `SchurShapeWCerts` (`17..20`) `28,682` (`2,023` certs) & `SchurShapeWCertsLow` (`6..16`) `36,431` (`2,184` certs), `RelationCaps` (`Core` + `17..20`) `7,196` & `RelationCapsLow` `262`, `GenumCaps` `649` & `GenumCapsLow` `547`, `StagedCellsW16..21` `1,908 / 4,404 / 7,381 / 8,831 / 3,391 / 2,773` (`362.81s` for `W18+W19`, `144.19s` for `W20+W21`), `StagedCellsWLow` `6,159` (`P`+`B`), `StagedCellsWLowBG` `4,114` (`BG` for `k = 12..15`), exporting `149` `lonelyRunnerPosInt_W_*` endpoints), and the **unconditional KZ / Lemma W+ / multi-rank dispatch stack** (`LemmaWPlus` `1,462`, `FlagDispatch` `6,753`, `MultiRankWTest` `1,997`, `TwelveWCerts` `685`, `ThirteenWCerts` `2,867` lines; `0` warnings, `0` sorry, `0` new `native_decide`, strictly standard axioms).
- **Python & Rust tooling speedups & enumeration:** `ProcessPoolExecutor` `--workers` (`3.65×` on `build_staged_cells.py`, `5.74×` on `gen_budget_rpp_tables.py`), zero-dependency Rust `tools/wbounds` (`lr-wbounds`: S6 `Q = 128`, `M = 512` `build-w-low` `6.93s` (`28` tracks) & `verify-w` `1.76s`; `build-w` `45.83s` (`18` tracks) & `verify-w` `11.22s`), `tools/genum` (`lr-genum-v1.0.0-s6`), bounded `--jobs`/`--max-cores` + `--orderly-auto` + `--gpu`/`--hw`/`--clique`/`--branch` in `tools/emit_rust_trust.py`, and `tools/solver` (`640`-bit `BitSet10` covering `p ≤ 1281`, ARM64 NEON `SmallBitSet<1..10>` w/ `wgain` + `hw` + `clique` + `branch4/5`, Metal GPU v4 templated `cover_dfs_simd_nw{4,5,7,10,14,16,20}` w/ GPU `O3` `of[v]` forbid propagation, register-hoisted `nf`/`uc` bitmasks, `PackedWorkItem<NW>` zero-copy double-buffered shared slots, `uint8_t` counts for `nw4..7`, SIMD bitonic HW sort, `MTLBinaryArchive` caching & simultaneous CPU+GPU work-stealing `GpuWorkHub`; `33/33` release tests).
