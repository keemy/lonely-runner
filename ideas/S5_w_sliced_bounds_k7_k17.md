# S5 Fast Rust `lr-wbounds` & `W`-Sliced Staged `PB → PD` + `PddWaste` Bounds (`k = 7..17`, `n = 6..16`)

**Generated & verified by:** [`tools/wbounds/`](file:///Users/negative/workspace/lonely-runner/tools/wbounds/src/main.rs) (`lr-wbounds`, zero external crates) + [`tools/genum/`](file:///Users/negative/workspace/lonely-runner/tools/genum/src/main.rs) (`export-json-low`) -> [`staged_cells_w_low_data.json`](file:///Users/negative/workspace/lonely-runner/scripts/staged_cells_w_low_data.json) (`4.20s` build, `0.99s` exact verification), emitted via [`emit_staged_cells_w_low_lean.py`](file:///Users/negative/workspace/lonely-runner/scripts/emit_staged_cells_w_low_lean.py) into:
- [`BudgetTablesWLow.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/BudgetTablesWLow.lean) (`10,673` lines, `290` `W`-slices, `15,246` rows across `n = 6..16`)
- [`SchurShapeWCertsLow.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/SchurShapeWCertsLow.lean) (`11,707` lines, `789` certificates: `702` `directW` incl. `r = 0` via `SchurShapeW.direct_W_r0_of_r1`, `87` `schurWJensen`)
- [`RelationCapsLow.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/RelationCapsLow.lean) (`262` lines, `238` unconditional `(n, r, a)` profile SC/SCP caps across `n = 13..16`, `r = 3..9`)
- [`GenumCapsLow.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/GenumCapsLow.lean) (`477` lines, `n = 15, 16` exhaustive relation-lattice caps & `thmk_cert_n_eq_a` orbits from `tools/genum/genum_caps_k16_k17.json`)
- [`StagedCellsWLow.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsWLow.lean) (`6,882` lines, `k = 7..15`, `n = 6..14`, Track `P` & Track `B` on `baseLcm`)
- [`StagedCellsW16.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW16.lean) (`1,311` lines, `k = 16`, `n = 15`, Track `P` & Track `G` on `baseLcm`)
- [`StagedCellsW17.lean`](file:///Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsW17.lean) (`3,263` lines, `k = 17`, `n = 16`, Track `P` & Track `G` on `baseLcm` & `D_forced = 882161280`)

**Attribution:** Adapted from **David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner` (Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`)**, extended onto `StagedCellsLow.lean` (`n = 6..14`), `StagedCells.lean` (`n = 15, 16`), and `ForcedPrimePowers.lean` (`D16_dvd_of_two_three`).

---

## 1. Zero-Dependency Rust Replacement (`tools/wbounds` / `lr-wbounds`)

Replaces slow arbitrary-precision `fractions.Fraction` Python scripts (`gen_rpp_w_tables.py`, `gen_schur_w_certs.py`, `gen_sc_scp_caps.py`, `build_staged_cells_w.py`) with a pure-`std` Rust binary (`BigUint` with Karatsuba multiplication, `BigRat`, `Q128`, pure-`BigUint` cross-multiplication Taylor log checkers, streaming compact JSON, and `--workers` thread pool):

| Subcommand & Scope | Wall Time (`--workers 6`) | Baseline / Cross-Verification |
|---|---:|---|
| `rpp-w --n 17..20` (`123` slices, `17,771` rows) | **2.1895s** | Verified **100%** exact match vs `BudgetTablesW.lean` (`123/123` slices) |
| `rpp-w --n 6..16` (`290` slices, `15,246` rows) | **1.2988s** | Emitted `BudgetTablesWLow.lean` (`10,673` lines), kernel-verified |
| `sc-caps --n 17..20 --r-range 4 11` (`352` caps) | **0.1076s** | Verified **100%** exact match vs `RelationCaps.lean` (`352/352` entries) |
| `sc-caps --n 13..16 --r-range 3 9` (`238` caps) | **0.0184s** | Emitted `RelationCapsLow.lean` (`262` lines), kernel-verified |
| `schur-w --n 6..16` (`789` certs incl. `r=0`) | **0.6677s** | Emitted `SchurShapeWCertsLow.lean` (`11,707` lines), kernel-verified |
| `build-w --n 17..20` (`18` tracks) | **107.21s** | **~12.9×** faster than Python (`1,385.3s`); **108 MB** compact JSON vs `677 MB` (**6.3×** smaller) |
| `verify-w` (`staged_cells_w_data.json`, `18` tracks) | **27.35s** | `18/18` tracks verified in exact rational arithmetic |
| `build-w-low --n 6..16` (`24` tracks) | **4.20s** | Generates all `k = 7..17` `W`-sliced Stage-2 bounds + PDD witnesses |
| `verify-w` (`staged_cells_w_low_data.json`, `24` tracks) | **0.99s** | `24/24` tracks verified in exact rational arithmetic |

---

## 2. Executive Summary & Comparison (`k = 7..17`)

For `n = 6..14` (`k = 7..15`), Track `P` starts from prime-free `StagedCellsLow.strictDmaxCells_{n}` and Track `B` starts from `StagedCellsLow.allokCells_{n}` (`s = 0` `W`-sliced `BudgetTablesWLow` + `direct_W_r0_of_r1` at `r = 0` + `PddWaste`). For `n = 15, 16` (`k = 16, 17`), both Track `P` (pure kernel via `scCap15/16`) and Track `G` (via `GenumCapsLow.genumCaps15/16`) start from `StagedCells.strictDmaxCells_{15,16}` (zero `hcoloop`).

| `k` (`n`) | Prev Track A (`Strict→PD`) | Prev Track B (`AllOK→PD`) | **`W`-Sliced Track P (`baseLcm` / `D_16`)** | **`W`-Sliced Best Track (`B` or `G`)** | Delta vs Prev Best |
|---:|---:|---:|---:|---:|---:|
| **7** (`6`) | 31.84 | 30.17 | 31.8473 (`scen=31.1831`) | **30.1670** (`B`, `scen=30.1664`) | −0.00 |
| **8** (`7`) | 50.99 | 47.21 | **50.3095** | **46.8416** (`B`) | **−0.37** |
| **9** (`8`) | 73.83 | 68.64 | **73.3147** (`scen=69.3151`) | **68.2743** (`B`) | **−0.37** |
| **10** (`9`) | 101.56 | 96.48 | **100.8747** | **94.1019** (`B`) | **−2.38** |
| **11** (`10`) | 134.99 | 129.46 | **134.9882** | **125.5459** (`B`) | **−3.91** |
| **12** (`11`) | 175.81 | 168.69 | 175.8192 (`scen=169.1081`) | **163.2083** (`B`) | **−5.48** |
| **13** (`12`) | 223.54 | 213.68 | 223.5532 (`scen=214.5043`) | **206.0696** (`B`) | **−7.61** |
| **14** (`13`) | 275.52 | 260.95 | 275.6152 (`scen=274.7119`) | **254.1521** (`B`) | **−6.80** |
| **15** (`14`) | 333.87 | 319.54 | 333.8968 (`scen=333.2061`) | **309.6820** (`B`) | **−9.86** |
| **16** (`15`) | 393.13 | 393.13 | **389.9420** | **382.6667** (`G`) | **−10.46** |
| **17** (`16`) | 462.26 / 462.26 | 462.26 / 462.26 | **452.3920** / **452.3920** | **448.9125** / **448.9125** (`G`) | **−13.35** |

*(Note: At `n = 11..14`, `BudgetTablesWLow` uses `M = 64, s = 0` without Stage-1's `M = 128` shift upgrades while `sharpM_n` is fixed to the kernel-proved values; hence Track `P` sits within `≤ +0.10` nats on `n = 11..14` on `B_target` while dropping `B_scen` and delivering `−5.48` to `−9.86` nat gains on Track `B` (`M = 128` Stage 1 + `W`-sliced Stage 2).)*

---

## 3. Detailed `k = 7..17` Track Results & Representative Tightened Prime Lists

| `k` (`n`) | Track / Divisor | `D_0` | `B_rppW_only` | `B_scen` | `B_target` | `# iv` | `stg/dm/pd` | Verified Prime Lists (`log_bound_of_cert_sub`) |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| **7** (`6`) | `P` / `baseLcm` | `420` | 30.0631 | 31.1831 | **31.8473** | 1 | 6/0/13 | `p_gt_7`: 9 `[11..41]` (`34.0420`), `B43`: 7 `[43..71]` (`34.2777`) |
| **7** (`6`) | `B` / `baseLcm` | `420` | 30.0631 | 30.1664 | **30.1670** | 1 | 1/0/2 | `p_gt_7`: 8 `[11..37]` (`30.3284`), `B43`: 6 `[43..71]` (`30.2001`) |
| **8** (`7`) | `P` / `baseLcm` | `840` | 46.6706 | 49.4006 | **50.3095** | 1 | 7/5/20 | `p_gt_8`: 13 `[11..59]` (`50.3943`), `B59`: 10 `[59..103]` (`50.3623`) |
| **8** (`7`) | `B` / `baseLcm` | `840` | 46.6706 | 46.7976 | **46.8416** | 1 | 3/2/7 | `p_gt_8`: 12 `[11..59]` (`46.9604`), `B47`: 10 `[47..89]` (`48.7770`) |
| **9** (`8`) | `P` / `baseLcm` | `2520` | 67.9514 | 69.3151 | **73.3147** | 5 | 47/27/173 | `p_gt_9`: 18 `[11..83]` (`73.3888`), `B73`: 14 `[73..149]` (`73.3186`) |
| **9** (`8`) | `B` / `baseLcm` | `2520` | 67.9514 | 68.2250 | **68.2743** | 2 | 8/7/27 | `p_gt_9`: 17 `[11..73]` (`68.3617`), `B73`: 13 `[73..139]` (`68.3147`) |
| **10** (`9`) | `P` / `baseLcm` | `2520` | 94.0768 | 96.4789 | **100.8747** | 1 | 7/5/37 | `p_gt_10`: 24 `[11..109]` (`100.9772`), `B137`: 18 `[137..229]` (`101.2240`) |
| **10** (`9`) | `B` / `baseLcm` | `2520` | 94.0768 | 94.0857 | **94.1019** | 3 | 7/7/51 | `p_gt_10`: 23 `[11..103]` (`95.4631`), `B137`: 17 `[137..227]` (`95.7903`) |
| **11** (`10`) | `P` / `baseLcm` | `27720` | 125.5209 | 129.4580 | **134.9882** | 1 | 8/7/46 | `p_gt_11`: 30 `[13..151]` (`135.0389`), `B113`: 24 `[113..251]` (`135.0025`) |
| **11** (`10`) | `B` / `baseLcm` | `27720` | 125.5209 | 125.5297 | **125.5459** | 4 | 11/16/107 | `p_gt_11`: 28 `[13..139]` (`125.6946`), `B113`: 23 `[113..239]` (`128.9962`) |
| **12** (`11`) | `P` / `baseLcm` | `27720` | 163.4644 | 169.1081 | **175.8192** | 1 | 6/6/46 | `p_gt_12`: 38 `[13..193]` (`175.8372`), `B137`: 31 `[137..307]` (`176.1926`) |
| **12** (`11`) | `B` / `baseLcm` | `27720` | 162.5122 | 162.7009 | **163.2083** | 5 | 20/24/158 | `p_gt_12`: 36 `[13..179]` (`164.7584`), `B137`: 29 `[137..283]` (`164.7856`) |
| **13** (`12`) | `P` / `baseLcm` | `360360` | 206.6345 | 214.5043 | **223.5532** | 1 | 6/12/66 | `p_gt_13`: 46 `[17..239]` (`223.5936`), `B157`: 38 `[157..379]` (`223.5604`) |
| **13** (`12`) | `B` / `baseLcm` | `360360` | 205.5872 | 205.8021 | **206.0696** | 6 | 23/22/196 | `p_gt_13`: 43 `[17..227]` (`207.2324`), `B157`: 35 `[157..359]` (`206.0851`) |
| **14** (`13`) | `P` / `baseLcm` | `360360` | 253.1443 | 274.7119 | **275.6152** | 1 | 7/11/89 | `p_gt_14`: 55 `[17..293]` (`275.6598`), `B191`: 46 `[191..457]` (`276.6908`) |
| **14** (`13`) | `B` / `baseLcm` | `360360` | 253.1443 | 253.7517 | **254.1521** | 5 | 14/22/193 | `p_gt_14`: 52 `[17..271]` (`256.9219`), `B191`: 43 `[191..439]` (`258.3655`) |
| **15** (`14`) | `P` / `baseLcm` | `360360` | 307.8672 | 333.2061 | **333.8968** | 9 | 80/174/1406 | `p_gt_15`: 65 `[17..359]` (`333.9471`), `B211`: 55 `[211..547]` (`336.3520`) |
| **15** (`14`) | `B` / `baseLcm` | `360360` | 307.8672 | 309.6635 | **309.6820** | 3 | 9/11/129 | `p_gt_15`: 61 `[17..337]` (`309.6850`), `B211`: 51 `[211..509]` (`311.2388`) |
| **16** (`15`) | `P` / `baseLcm` | `720720` | 389.9119 | 389.9314 | **389.9420** | 2 | 6/19/97 | `p_gt_16`: 75 `[17..419]` (`391.9568`), `p_ge_181`: 65 `[181..577]` (`395.0401`) |
| **16** (`15`) | `G` / `baseLcm` | `720720` | 382.6367 | 382.6507 | **382.6667** | 6 | 22/44/306 | `p_gt_16`: 73 `[17..409]` (`382.7834`), `p_ge_181`: 63 `[181..571]` (`382.6685`) |
| **17** (`16`) | `P` / `baseLcm` | `12252240` | 452.3620 | 452.3767 | **452.3920** | 7 | 28/71/580 | `p_gt_17`: 84 `[19..467]` (`452.9635`), `p_ge_257`: 72 `[257..701]` (`457.2233`) |
| **17** (`16`) | `P` / `D_forced` | `882161280` | 452.3620 | 452.3767 | **452.3920** | 8 | 43/103/768 | `p_gt_17`: 83 `[19..467]` (`452.3960`), `p_ge_257`: 71 `[257..691]` (`454.9474`) |
| **17** (`16`) | `G` / `baseLcm` | `12252240` | 448.8824 | 448.8939 | **448.9125** | 6 | 28/62/505 | `p_gt_17`: 83 `[19..467]` (`448.9932`), `p_ge_257`: 71 `[257..691]` (`450.6708`) |
| **17** (`16`) | `G` / `D_forced` | `882161280` | 448.8824 | 448.8939 | **448.9125** | 6 | 34/87/578 | `p_gt_17`: 83 `[19..463]` (`451.0938`), `p_ge_257`: 70 `[257..691]` (`448.9337`) |

---

## 4. `GenumCapsLow` Enumeration Summary (`n = 15, 16`)

Generated by `tools/genum/src/main.rs` (`lr-genum export-json-low --threads 8` -> `tools/genum/genum_caps_k16_k17.json`, `LonelyRunner/Sieve/GenumCapsLow.lean`):
- **`n = 15` (`k = 16`):** `r = 4`: `(4, 5)=100, (4, 6)=0, (4, 7)=216, (4, 8)=225, (4, 9)=135, (4, 10..15)=0`; `r = 5`: `(5, 6)=945, (5, 7)=899` (all `189` orbits refuted by Theorem K), `(5, 8)=1799, (5, 9)=2499, (5, 10)=3199`; `r = 6`: `(6, 7)=7499, (6, 8)=17999` (other cells safely fall back to `scCap15`).
- **`n = 16` (`k = 17`):** `r = 4`: `(4, 5)=100, (4, 6..16)=0`; `r = 5`: `(5, 6)=905, (5, 7)=999` (refuted by Theorem K), `(5, 8)=1199, (5, 9)=1999, (5, 10)=2699`; `r = 6`: `(6, 7)=5999, (6, 8)=15435` (other cells fall back to `scCap16`).
