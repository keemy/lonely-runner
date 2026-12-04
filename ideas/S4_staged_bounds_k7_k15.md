# Wave 4 S4 — Cell-Coupled Sharp `Cᶜ`, `D_max`, Multi-Rank (`k = 12..15`), & `H₀`-Free T8 Thresholds (`k = 7..15`)

Generated and verified from exact rational certificates in
[`staged_cells_low_data.json`](../scripts/staged_cells_low_data.json) by [`build_staged_cells_low.py`](../scripts/build_staged_cells_low.py)
(adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`,
Zenodo `10.5281/zenodo.24662550`).

Combines across `k = 7..15` (`n = 6..14`):
- **Workstream #1 — Cell-Coupled Sharp `U_bound` (`FlagGeometry.log_prod_le_cell_{sharp,amgm}` + `GcdShiftGen.maxCellPrefPowN`):** replaces the loose `r = 0`-only `invGammaKnPowN` prefix in Stage-1 `D_max` and Stage-2 `PD` with an exact rank-`r` cell-coupled covolume bound `(D_cell / ∏ ds) ≤ λ_r` (`D_cell = 1` for `r = 0`), per-rank `min(sharp, amgm)` inside `rankPrefPowN`, and multi-rank Stage-2 progression (`r = 2..7/8` Track B at `n = 11, 12`; `r = 3..8/9` all tracks at `n = 13, 14`), lowering Track A (`Strict -> PD`) across all `k = 7..15` (down `-9.83` nats at `k = 15`!).
- **`D_max` (`GcdShiftGen.dmaxTable` + `checkDmaxWitnessCellRow`):** prime-free closure for heavy classes with `n - k < len(dmaxTable n)`, yielding **Prime-Free Stage 1 (`strict_PB_Dmax`)** from `a = [0..0]` and `DualCap+V2` / `cRR2_14` (`-2.6` to `-15.2` nats prime-free).
- **Iterative `B_s` updating & Multi-rank `RelationRank` (`n = 11..14`, `k = 12..15`):** `r = 0` for `n = 6..10` (and `n = 11, 12` Stage 1 / Track A), multi-rank `r = 2..7` (`n = 11`) / `r = 2..8` (`n = 12`) on Track B, and multi-rank `r = 3..8` (`n = 13`) / `r = 3..9` (`n = 14`) across all tracks (`BudgetTablesLow`, `M = 128`, `s = 0`).
- **Lean 4 kernel verification ([`StagedCellsLow.lean`](../LonelyRunner/Sieve/StagedCellsLow.lean)):** `24,239` lines, built cleanly (`18,382` jobs, `0 errors`, `0 warnings`, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), verifying `9` baseline certs (`baseRatCert_{6..14}`), `26` Schur `H(n, r)` certs (`20` new in `StagedCellsLow.lean` + `6` reused `schur_H_fourteen_r3..r8` from `RelationRankSchur.lean`), `rieszDelta_{eleven,twelve}_ge`, `1,931` cells (`checkCellFinal`, `max_t = 20 <= 25`, `max_ds_denom_digits = 5`) with `checkCellLambda` (`decide +kernel`), `216` prime-free `DmaxWitness` closures (`checkDmaxWitnessCellRow`), `1,592` `PDWitness` closures (`checkPDWitnessCellSharp`), and `46` `log_bound_of_cert_sub` prime certificates.

## 1. Staged Bounds Summary (`k = 7..15`, `n = 6..14`)

| `k` | `n` | `H₀` | Euc `log B` | Uncond. Base | Prime-Free `strict_PB_Dmax` | Stage 1 `AllOK` PB | Track A `Strict -> PD` | Track B `AllOK -> PD` | `baseLcm n` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **7** | 6 | 101 | 38.21 | 37.65 (`37.65`) | **35.07** (`r0`, `2` st., `4` Dm) | **30.26** (`r0`, -7.95) | **31.84** (`r0`, `7` st., `0` Dm / `17` PD) | **30.17** (`r0`, `1` st., `0` Dm / `2` PD) | 420 |
| **8** | 7 | 157 | 60.57 | 59.69 (`59.69`) | **56.20** (`r0`, `2` st., `3` Dm) | **48.26** (`r0`, -12.31) | **50.99** (`r0`, `6` st., `6` Dm / `18` PD) | **47.21** (`r0`, `4` st., `3` Dm / `11` PD) | 840 |
| **9** | 8 | 228 | 89.23 | 88.11 (`88.11`) | **83.78** (`r0`, `4` st., `11` Dm) | **71.44** (`r0`, -17.79) | **73.83** (`r0`, `7` st., `6` Dm / `28` PD) | **68.64** (`r0`, `5` st., `4` Dm / `14` PD) | 2,520 |
| **10** | 9 | 316 | 124.58 | 123.26 (`123.26`) | **117.89** (`r0`, `8` st., `24` Dm) | **99.79** (`r0`, -24.78) | **101.56** (`r0`, `6` st., `3` Dm / `31` PD) | **96.48** (`r0`, `2` st., `2` Dm / `11` PD) | 2,520 |
| **11** | 10 | 416 | 167.03 | 165.55 (`165.55`) | **158.64** (`r0`, `4` st., `18` Dm) | **134.16** (`r0`, -32.87) | **134.99** (`r0`, `9` st., `8` Dm / `49` PD) | **129.46** (`r0`, `2` st., `2` Dm / `16` PD) | 27,720 |
| **12** | 11 | 530 | 216.88 | 215.22 (`215.22`) | **204.66** (`r0`, `4` st., `13` Dm) | **175.47** (`r0`, -41.41) | **175.81** (`r0`, `6` st., `6` Dm / `46` PD) | **168.69** (`r2..7`, `2` st., `5` Dm / `21` PD) | 27,720 |
| **13** | 12 | 659 | 274.37 | 272.57 (`272.57`) | **261.51** (`r0`, `3` st., `13` Dm) | **221.88** (`r0`, -52.50) | **223.54** (`r0`, `6` st., `12` Dm / `70` PD) | **213.68** (`r2..8`, `2` st., `3` Dm / `24` PD) | 360,360 |
| **14** | 13 | 802 | 339.79 | 337.84 (`337.84`) | **322.60** (`r3..8`, `3` st., `11` Dm) | **271.48** (`r3..8`, -68.31) | **275.52** (`r3..8`, `8` st., `13` Dm / `104` PD) | **260.95** (`r3..8`, `2` st., `6` Dm / `33` PD) | 360,360 |
| **15** | 14 | 961 | 413.35 | 409.29 (`409.29`) | **395.78** (`r3..9`, `3` st., `18` Dm) | **330.92** (`r3..9`, -82.43) | **333.87** (`r3..9`, `9` st., `16` Dm / `130` PD) | **319.54** (`r3..9`, `2` st., `6` Dm / `34` PD) | 360,360 |

> **Model note:** `r0` = single full-flag cell (`r = 0`, `m = n - 1`); `r2..7` / `r2..8` / `r3..8` / `r3..9` = multi-rank DP + Schur `H(n, r)` cells.
> In `Track A` & `Track B`, `Dm` = prime-free `checkDmaxWitnessCellRow` closures (`< B_target`), and `PD` = `failing_jk_count` closed by `checkPDWitnessCellSharp` (`1,592` total stage `PDWitness` certificates across all stages).

## 2. Tightened Prime Lists & `log_bound_of_cert_sub` Thresholds

| `k` | `n` | Variant (`p_min`) | Track A `# / p_max` (`log N`, margin) | Track B `# / p_max` (`log N`, margin) | Track A/B PD (`jk`) | Role |
|---:|---:|---|---:|---:|---:|---|
| 7 | 6 | `B11` (`p >= 11`) | **9 / 41** (`34.04`, `+2.20`) | **8 / 37** (`30.33`, `+0.16`) | 17 / 2 | greedy p > n+1 (k=7) |
| 7 | 6 | `B43` (`p >= 43`) | **7 / 71** (`34.28`, `+2.44`) | **6 / 71** (`30.20`, `+0.03`) | 17 / 2 | Idea-B tight cutoff p >= 43 (drops 41 from primesSix) |
| 8 | 7 | `B11` (`p >= 11`) | **13 / 61** (`51.07`, `+0.08`) | **12 / 59** (`47.26`, `+0.05`) | 18 / 11 | greedy p > n+1 (k=8) |
| 8 | 7 | `B47` (`p >= 47`) | **11 / 97** (`53.35`, `+2.36`) | **10 / 89** (`48.78`, `+1.56`) | 18 / 11 | primesSeven floor p >= 47 (CoverChecker [2,2,2]) |
| 8 | 7 | `B59` (`p >= 59`) | **11 / 103** (`54.78`, `+3.79`) | **10 / 101** (`50.15`, `+2.93`) | 18 / 11 | composite tight cutoff p > 7*8 (p >= 59) |
| 9 | 8 | `B11` (`p >= 11`) | **18 / 83** (`74.01`, `+0.18`) | **17 / 79** (`68.65`, `+0.02`) | 28 / 14 | greedy p > n+1 (k=9) |
| 9 | 8 | `B53` (`p >= 53`) | **15 / 113** (`73.94`, `+0.11`) | **14 / 109** (`69.21`, `+0.58`) | 28 / 14 | primesEightUniform floor p >= 53 (FastSieve [3,3]) |
| 9 | 8 | `B73` (`p >= 73`) | **15 / 149** (`77.89`, `+4.06`) | **14 / 139** (`72.89`, `+4.25`) | 28 / 14 | composite tight cutoff p > 8*9 (p >= 73) |
| 10 | 9 | `B11` (`p >= 11`) | **24 / 109** (`101.69`, `+0.14`) | **23 / 107** (`96.53`, `+0.05`) | 31 / 11 | greedy p > n+1 (k=10) |
| 10 | 9 | `B97` (`p >= 97`) | **19 / 193** (`101.57`, `+0.01`) | **18 / 191** (`96.48`, `+0.00`) | 31 / 11 | composite tight cutoff p > 9*10 (p >= 97) |
| 10 | 9 | `B137` (`p >= 137`) | **18 / 233** (`101.58`, `+0.02`) | **18 / 229** (`101.22`, `+4.75`) | 31 / 11 | primesNineFast tail floor p >= 137 ([5,2]) |
| 11 | 10 | `B13` (`p >= 13`) | **30 / 151** (`135.04`, `+0.05`) | **29 / 149** (`129.46`, `+0.00`) | 49 / 16 | greedy p > n+1 (k=11) |
| 11 | 10 | `B113` (`p >= 113`) | **24 / 251** (`134.99`, `+0.00`) | **23 / 241** (`129.46`, `+0.01`) | 49 / 16 | Idea-B tight cutoff p > 110 (linPatterns_eleven_of_gt) |
| 12 | 11 | `B13` (`p >= 13`) | **38 / 193** (`175.84`, `+0.02`) | **37 / 181** (`169.96`, `+1.26`) | 46 / 21 | greedy p > n+1 (k=12) |
| 12 | 11 | `B47` (`p >= 47`) | **35 / 227** (`177.87`, `+2.05`) | **34 / 223** (`172.44`, `+3.75`) | 46 / 21 | primesElevenTrust [2,2,3] floor p >= 47 |
| 12 | 11 | `B137` (`p >= 137`) | **31 / 307** (`176.19`, `+0.38`) | **30 / 293** (`170.47`, `+1.77`) | 46 / 21 | composite tight cutoff p > 11*12 (p >= 137) |
| 13 | 12 | `B17` (`p >= 17`) | **46 / 239** (`223.59`, `+0.05`) | **44 / 233** (`213.70`, `+0.02`) | 70 / 24 | greedy p > n+1 (k=13) |
| 13 | 12 | `B157` (`p >= 157`) | **38 / 379** (`223.56`, `+0.02`) | **37 / 367** (`217.11`, `+3.43`) | 70 / 24 | Idea-B tight cutoff p > 156 (p >= 157) |
| 13 | 12 | `B167` (`p >= 167`) | **38 / 383** (`224.77`, `+1.22`) | **36 / 379** (`213.70`, `+0.02`) | 70 / 24 | primesTwelveTrust O4 floor p >= 167 |
| 14 | 13 | `B17` (`p >= 17`) | **55 / 293** (`275.54`, `+0.02`) | **53 / 277** (`262.55`, `+1.60`) | 104 / 33 | greedy p > n+1 (k=14) |
| 14 | 13 | `B191` (`p >= 191`) | **46 / 457** (`276.69`, `+1.17`) | **44 / 443** (`264.46`, `+3.51`) | 104 / 33 | composite tight cutoff p > 13*14 (p >= 191) |
| 15 | 14 | `B17` (`p >= 17`) | **65 / 359** (`333.95`, `+0.08`) | **63 / 347** (`319.95`, `+0.41`) | 130 / 34 | greedy p > n+1 (k=15) |
| 15 | 14 | `B211` (`p >= 211`) | **55 / 547** (`336.35`, `+2.48`) | **53 / 523** (`323.75`, `+4.21`) | 130 / 34 | composite tight cutoff p > 14*15 (p >= 211) |

## 3. Multi-Rank `RelationRank` Certificates (`n = 11..14`, `k = 12..15`)

| `n` | `k` | `rieszDelta` LB | Rank Range | `# Cells` | Unsh `r0` vs `MR` | `AllOK` `r0` vs `MR` | `Rpp128` `r0` vs `MR` |
|---:|---:|---:|---|---:|---:|---:|---:|
| 11 | 12 | `1464/1000` (`1.464`) | `r = 2..7` | 38 | 216.88 vs **218.46** | 175.45 vs **175.94** | 169.09 vs **168.68** |
| 12 | 13 | `2230/1000` (`2.230`) | `r = 2..8` | 48 | 274.37 vs **276.15** | 221.86 vs **222.40** | 214.11 vs **213.67** |
| 13 | 14 | `3097/1000` (`3.097`) | `r = 3..8` | 45 | 339.79 vs **335.90** | 275.46 vs **271.47** | 265.23 vs **260.94** |
| 14 | 15 | `4066/1000` (`4.066`) | `r = 3..9` | 56 | 413.35 vs **409.28** | 335.16 vs **330.91** | 324.13 vs **319.53** |
