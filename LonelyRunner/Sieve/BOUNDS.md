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
- **`W`-Sliced Staged `PB → PD` + `PddWaste` + `SchurShapeW` + `RelationCaps` + `GenumCaps` (`k = 18..21`, adapted from Silver `Zenodo 10.5281/zenodo.24822932` `K = 18`):** partitions total weight `W` via `SchurShapeW.checkWCover` with `W`-dependent `R++(M = 64)` (`RppWSlice` + `BudgetTablesW`, `123` slices), `791` `W`-sliced Schur-shape bounds (`SchurShapeWCerts`, `r = 4..11`), Lemma 3.1 `PddWaste` (`checkDvdFacs` + `checkPDWitnessCellSharpPdd`), `RelationCaps` (`scCap17..20`, `Theorem K` Bernstein cert checker, `checkPivotInvQ`), `DyadicHorn` (`q = 37, 41`), and Rust `tools/genum` + `GenumCaps.HasRelationCellCaps`. Starting from `StagedCells.strictDmaxCells_{17..20}`, **Track P** (pure-kernel, 0 genum hypotheses) lowers `k = 18..21` `baseLcm` to **`529.45 / 616.30 / 710.93 / 819.38`**, while **Track G** (`GenumCaps`) reaches **`523.04 / 606.70 (Set I) / 605.79 (Set II) / 701.22 / 809.37`** (`baseLcm`, beating Silver's `k = 19` Set I `607.81` and Set II `606.20` and verifying `Silver_Q18`, `102` primes `[31..733]`). Summary: [`ideas/S5_w_sliced_bounds_k18_k21.md`](../../ideas/S5_w_sliced_bounds_k18_k21.md).
- `baseLcm n = lcm(2,…,n+1)`. `flagC_ratio_le_21` and `checkDualV2Hyps_six_to_twentyone` hold through `n ≤ 21` (`k ≤ 22`).

| Lean `k` | `n` | `H₀` | Euc `log B` | `DualCap+V2` | `RelRank` Tier B | `Staged PB` (`Dmax` / `AllOK`) | `PB→PD` Track A (`base` / `D_n`) | `PB→PD` Track B (`base` / `D_n`) | `baseLcm n` | Best Lean Bound & Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| ≤ 6 | — | — | — | — | — | — | — | — | — | `SmallCases` / `SixRunners` (`rieszDelta_five_lt_zero`) · **proved** |
| 7 | 6 | 101 | 38.21 | **37.65** (−0.56) | — | 35.07 / 30.26 | **31.84** | **30.17** | 420 | `_dual_v2_six` · **proved** (`SevenRunners`); `StagedCellsLow` |
| 8 | 7 | 157 | 60.57 | **59.69** (−0.88) | — | 56.20 / 48.26 | **50.99** | **47.21** | 840 | `_dual_v2_seven` · **proved** (`EightRunners`); `StagedCellsLow` |
| 9 | 8 | 228 | 89.23 | **88.11** (−1.12) | — | 83.78 / 71.44 | **73.83** | **68.64** | 2520 | `_dual_v2_eight` · **proved** (`NineRunners`); `StagedCellsLow` |
| 10 | 9 | 316 | 124.58 | **123.26** (−1.31) | — | 117.89 / 99.79 | **101.56** | **96.48** | 2520 | `_dual_v2_nine` · **proved** (`TenRunners`); `StagedCellsLow` |
| 11 | 10 | 416 | 167.03 | **165.55** (−1.49) | — | 158.64 / 134.16 | **134.99** | **129.46** | 27720 | `_dual_v2_ten` · **proved** (`ElevenRunners`); `StagedCellsLow` |
| 12 | 11 | 530 | 216.88 | **215.23** (−1.65) | — | 204.66 / 175.47 | **175.81** | **168.69** *(MR)* | 27720 | `_dual_v2_eleven` · **proved** (`TwelveRunners`, rust-trust); `StagedCellsLow` |
| 13 | 12 | 659 | 274.37 | **272.57** (−1.80) | — | 261.51 / 221.88 | **223.54** | **213.68** *(MR)* | 360360 | `_dual_v2_twelve` · **proved** (`ThirteenRunners`, rust-trust DualCap); `StagedCellsLow` |
| 14 | 13 | 802 | 339.79 | **337.84** (−1.95) | — | **322.60** / **271.48** *(MR)* | **275.52** *(MR)* | **260.95** *(MR)* | 360360 | `_dual_v2_thirteen` (`ZonotopeAssembly`); `StagedCellsLow`; open |
| 15 | 14 | 961 | 413.35 | 411.26 (−2.10) | **409.29** *(Tier A+)* | **395.78** / **330.92** *(MR)* | **333.87** *(MR)* | **319.54** *(MR)* | 360360 | `relation_rank_schur_bound_fourteen` (`p ≤ 433`); `StagedCellsLow`; open |
| 16 | 15 | 1133 | 495.30 | 493.07 (−2.24) | 465.32 (−29.98) | **451.63** / 411.74 | **393.13** | **393.13** | 720720 | `StagedCells` (`75` `[17..421]`, `p≥181`: `65 / 577` A & B); `strictDmax` `451.63` |
| 17 | 16 | 1320 | 585.83 | 583.45 (−2.38) | 553.38 (−32.45) | **539.45** / 484.87 | **462.26** | **462.26** | 12252240 | `StagedCells` (`p≥257`: `73 / 709` `base`, `72 / 709` `D_16`, A & B); `strictDmax` `539.45` |
| **18** | **17** | **1522** | 685.12 | 682.61 (−2.51) | 650.06 (−35.06) | **635.85** / 568.34 | **542.22** | **542.22** | 12252240 | `StagedCells` (`p≥257`: `85 / 797` `base`, `84 / 797` `D_17`, A & B); `strictDmax` `635.85` |
| **19** | **18** | **1739** | 793.36 | 790.71 (−2.65) | 755.59 (−37.77) | **741.12** / 658.32 | **632.03** | **632.03** | 232792560 | `StagedCells` (`p≥331`: **`96 / 953`** `base`, **`95 / 947`** `D_18`, A & B); `strictDmax` `741.12` |
| **20** | **19** | **1971** | 910.72 | 907.94 (−2.78) | *(~870.12 num.)* | **856.44** / 756.92 | **730.32** | **730.32** | 232792560 | `StagedCells` (`p≥347`: `110 / 1061` `base`, `109 / 1051` `D_19`, A & B); `strictDmax` `856.44` |
| **21** | **20** | **2217** | 1037.36 | 1034.45 (−2.91) | *(~993.81 num.)* | **981.03** / 867.34 | **839.37** | **839.37** | 232792560 | `StagedCells` (`p≥401`: `124 / 1231` `base`, `123 / 1229` `D_20`, A & B); `strictDmax` `981.03` |

*(Unconditional `L₄`: `k = 15..19` → `411.05 / 492.50 / 582.44 / 681.12 / 788.84`; Tier A `k = 14..19` → `341.51 / 411.30 / 487.46 / 574.44 / 673.30 / 781.12`; Tier A+ `k = 16..19` → `475.29 / 564.72 / 662.90 / 767.96`. Note `RelationRank*`/`StagedCells` use integer-floor `H₀ = 1168/1344/1536/1746` at `k = 16..19`; Track A `StagedCells`/`StagedCellsLow` parameterize over KZ basis existence + cell dispatch, while Track B also requires rank-1 coloop closure `hcoloop`, and `D_16..D_20` come from `ForcedPrimePowers`.)*

`H₀` through `k = 21` are Lean-certified integers (`k = 17..19` sit one below numeric `⌊H₀⌋`; `k = 20, 21` match `1971 / 2217` cleanly).

### `W`-Sliced Bounds (`k = 18..21`, Track P & Track G, `StagedCellsW18..21`)

| `k` (`n`) | Previous `StagedCells` | Track P (`baseLcm` / `D_forced`) | Track G (`baseLcm` / `D_forced`) | `r = 9` `W`-Max | Frontier Prime Sets (`Track G`, `baseLcm`) |
|---:|---:|---:|---:|---:|---|
| **18** (`17`) | 542.22 | **529.45** / **529.45** | **523.04** / **523.04** | 487.83 | `p > 18`: `95` `[19..563]`; `p ≥ 257`: `82` `[257..769]` |
| **19** (`18`, Set I) | 632.03 | **616.30** / **616.30** | **606.70** / **609.16** *(Silver: 607.81)* | 573.74 | `p ≥ 331`: `92` `[331..929]`; `p ≥ 211`: `96` `[211..821]`; `Silver_Q18`: `102` `[31..733]` (`615.29`) |
| **19** (`18`, Set II) | 632.03 | *(same Track P)* | **605.79** / **606.92** *(Silver: 606.20)* | 573.74 | `p ≥ 331`: `92` `[331..929]` (`+0.99`); `Silver_Q18`: `102` `[31..733]` (`+9.50`) |
| **20** (`19`) | 730.32 | **710.93** / **716.64** | **701.22** / **707.11** | 664.20 | `p > 20`: `122` `[23..733]`; `p ≥ 347`: `106` `[347..1033]` |
| **21** (`20`) | 839.37 | **819.38** / **825.26** | **809.37** / **815.25** | 765.63 | `p > 21`: `138` `[23..853]`; `p ≥ 401`: `120` `[401..1213]` |

*(Full interval, witness, and prime-list breakdown in [`ideas/S5_w_sliced_bounds_k18_k21.md`](../../ideas/S5_w_sliced_bounds_k18_k21.md). Track P has zero `GenumCaps` hypotheses; Track G parameterizes over `GenumCaps.HasRelationCellCaps`, backed by `tools/genum` + `RelationCaps.checkPivotInvQ` / `GenumCaps.cellMaxg?`.)*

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
| 12 | `primesElevenTrust` | **live** (`TwelveRunners`, rust-trust, DualCap+V2) | 41 | 277 | 216.73 | **+1.51** DualCap | `[2,2,3]` (`ell=12`, uniform, excl. `{53,59,61,73}`) w/ `WSHIFT+O4-auto+SmallBitSet`, `lr-solver` EMPTY + `rustEmptyLog_sound` |
| 13 | `primesTwelveTrust` | **live** (`ThirteenRunners`, rust-trust) | 46 | 439 | 273.87 | **+1.30** DualCap | `[2,2,2,2]` (`ell=16`) Idea B, `lr-solver` tight-only + `rustTightLog_sound` |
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
k=12 primesElevenTrust   [47..277] \ {53,59,61,73} (41 primes, all ell=12; DualCap+V2; Staged Track A `TwelveRunnersStaged` uses 35p [47..227])
k=13 primesTwelveTrust   [167..439] (46 primes; excludes 17..163, 173)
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
| 12 | `WSHIFT+O4-auto+SmallBitSet` **7.39s** (`3×6` LPT, 18c; `6×3` live **8.13s**; `12c` **12.89s**) | glue **4.12s** (`0` warnings) | `TwelveRunners` / `TwelveRunnersStaged` | rust-trust EMPTY (`DualCap+V2` `41p [47..277]\{53,59,61,73}`) |
| 13 | `[2,2,2,2]` O4 **~52m** emit (8T) | glue **1.7s** | `ThirteenRunners` | rust-trust tight-only + DualCap |
| 14–21 | — | Pure-kernel `by decide` bound stack (see below) | `ZonotopeAssembly`..`BudgetTablesExt` | thresholds + assemblers; emptiness open |

- **Lean pure-kernel bound & tooling build times:** `ProductBoundExtHigh` (`4.5s`), `ZonotopeL4` (`~55s`), `ZonotopeAssembly` (`~80s`), `RelationRankLow` (`~38s`), `RelationRank` (`~99s`), `RelationRankSchur` (`~142s`), `RelationRankTierB` (36,309 lines), `Bounds20_21`, `ForcedPrimePowers`, `WeightedGain`, `WeightedRounding`, `StagedClosure`, `TorusRppClosure`, `CompositeTightOrbit` (5,661 lines), `CompositeTightLow` (`21.9s`, 14,238 lines: `k = 8, 9, 10, 12, 14, 15, 16`), **`CompositeTightBridge`** (0 warnings: `dvd_speedProd_{twelve,sixteen,eighteen}_of_rustTightLift`), `WeightedShiftC2Gen` (`2m51s`, 958 lines: general-`n` `c2CertGen` + 85 certs for `k = 7, 11, 13, 17`), `FlagGeometry` (`13.58s`, `6,310` lines), `GcdShiftGen` (`6.65s`, `1,343` lines), `BudgetTablesExt` (`3,071` lines) & `BudgetTablesLow` (`1,390` lines), **`StagedCells`** (`29,597` lines), **`StagedCellsLow`** (`24,239` lines), **`StagedPrimeFloors`** (`10,746` lines: `18` Track A variants across `k = 18..20`), and the `W`-sliced `S8` stack (`PddWaste` `1,019`, `RppWSlice` `2,227`, `BudgetTablesW` `8,939`, `SchurShapeW` `1,792`, `SchurShapeWCerts` `10,196`, `RelationCaps` `3,788`, `DyadicHorn` `3,182`, `GenumCaps` `481`, `StagedCellsW18..21` `4,022 / 9,410 / 7,223 / 7,157` lines; `0` warnings, strictly standard axioms).
- **Python & Rust tooling speedups & enumeration:** `ProcessPoolExecutor` `--workers` (`--workers 4`: `3.65×` on `build_staged_cells.py --verify-only` `49.99s→13.70s`, `2.00×` on `build_staged_cells_low.py --verify-only` `16.78s→8.39s`, `5.74×` on `gen_budget_rpp_tables.py --dry-run` `37.47s→6.53s`), bounded `--jobs`/`--max-cores` + `--orderly-auto` + `--mode tight-lift` in `tools/emit_rust_trust.py`, `INV_F64` LUT + incremental `cv`/`deg` + forced-speed unit propagation + `LR_ORDERLY=5` (`O5`) + `O4`/`O5` forbid propagation + `tight_lift_only` in `tools/solver` (`24/24` `cargo test --release`, `67/67` soundness configs `0` mismatches), and exhaustive `n = a` relation-cell Gram + Theorem K Bernstein enumerator `tools/genum` (`4,266` Rust lines, `2/2` `cargo test --release` in `80.71s`).
