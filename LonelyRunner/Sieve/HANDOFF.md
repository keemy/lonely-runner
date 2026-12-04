# Sieve engine — shared handoff & roadmap

All agents: **read this first, then claim a task** before editing. Never edit a file claimed by another active agent.

## Current state

- **Proved in `LonelyRunner.lean`:** `LonelyRunnerConjecture k` for all **`k ≤ 13`** (`LonelyRunner.Sieve` convention: `k` total runners = `n + 1`, papers' `k` = Lean `n`):
  - `k ≤ 8`: `CoverChecker.coverChainSearch` (`SevenRunners` / `EightRunners`).
  - `k = 9`: FastSieve shards + `primesEightUniform` (`[3, 3]`, `ell = 9`, `H₀ = 228`) in `NineRunners`.
  - `k = 10`: FastSieve shards + `primesNineFast` (`[5, 2]`, `ell = 10`, `H₀ = 316`) in `TenRunners`.
  - `k = 11`: kernel-checked hybrid `primesTenB` (`[2,2,2,2,11]` for `p ≤ 109`; Idea-B `fastTightOrbitChainSearch` `ell = 16` for `p > 110`, `H₀ = 416`, `ln D ≈ 170.59`) in `ElevenRunners`.
  - `k = 12`: rust-trust `primesElevenTrust` (lift-hog-free `41` primes `[47..277] \ {53,59,61,73}`, uniform `[2,2,3]` `ell = 12`, `DualCap+V2` pure-kernel `decide`, `H₀ = 530`, `ln D = 216.73 > 215.23`, margin `+1.51`, w/ `WSHIFT+O4-auto+SmallBitSet` in **`7.39s`** `3×6` LPT / **`8.13s`** `6×3` live on 18c + **`4.12s`** Lean build, axiom `rustEmptyLog_sound`) in `TwelveRunners`; staged Track A `35`-prime `[47..227]` wiring in `TwelveRunnersStaged`.
  - `k = 13`: rust-trust `primesTwelveTrust` (`[2,2,2,2]`, `ell = 16`, 46 primes, `167..439`, DualCap, Idea B, `H₀ = 659`, `ln D ≈ 273.87`; axiom `rustTightLog_sound`) in `ThirteenRunners`.
- **Target frontier is `k = 18..21` (`n = 17..20`).** Do not replay Allikvere (`k = 16`, Zenodo `23304361`), Toner (`k = 17`, Zenodo `23552885`), or Silver (`k = 18`, Zenodo `24662550`) searches.
- **Unconditional certified bounds & glue through `k = 21`** (`0 sorry`, `0 warnings`, pure kernel `by decide`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):
  - `k = 7..14`: `DualCap+V2` (`ZonotopeAssembly.lean`, e.g., `k = 13 → 272.57`, `k = 14 → 337.84`).
  - `k = 15`: `RelationRankSchur.lean` (Tier A+: `409.29`, `primesFourteenRR2`, `p_max = 433`).
  - `k = 16..19`: `RelationRankTierB.lean` (Tier B: **`465.32 / 553.38 / 650.06 / 755.59`**, `primes{Fifteen..Eighteen}TierB`, **`p_max = 487 / 587 / 673 / 787`**, dropping `5 / 6 / 6 / 6` top primes vs Euclidean).
  - `k = 20..21`: `Bounds20_21.lean` (`H₀ = 1971 / 2217`, `baseLcm = 232792560`, `DualCap+V2` **`907.94 / 1034.45`**, `p_max = 947 / 1063`).
- **Frozen files (NEVER edit):** `LonelyRunner/Sieve/FastSieve.lean`, `LonelyRunner/Sieve/ProductBound.lean`, `LonelyRunner/Sieve/ZonotopeKannan.lean`, `LonelyRunner/Sieve/ProductBoundQ.lean`.
- **New `k ≥ 14` Lean proofs:** rust-first (`tools/emit_rust_trust.py` + `RustTrust.lean`); do not spend hours on `native_decide` FastSieve shards. Glue stays `sorry`-free on `[propext, Classical.choice, Quot.sound]`.
- Numbers, prime lists, timings: [`BOUNDS.md`](BOUNDS.md). Strategy & solver notes: [`IDEAS.md`](../../IDEAS.md). Solver run plan: [`ideas/PLAN_k18_k19.md`](../../ideas/PLAN_k18_k19.md).

Verify with `lake build LonelyRunner.ThirteenRunners` (never `lake build LonelyRunner`, which rechecks `EightRunners` `native_decide`).

## Active claims

| Agent / chat | Claimed files or task | Status |
|---|---|---|
| *(none)* | — | — |

Protocol: add a row with a short agent name, exact files you will touch, and `in progress`. Remove the row once done.

## Done (do not redo)

**`k ≤ 13` & shared `k ≥ 11` glue.** `Basic` / `GcdShift` / `BaseDiv` / `PrimeGate` / `Lifting` / `Symmetry` / `CoverChecker` / `Assembly`; `ProductBound` (`k = 7..9`), `ProductBoundExt` (`H₀` `k = 10..14`, `baseLcm` through `n = 18`), `ProductBoundExtHigh` (`H₀` `k = 15..19`: `961, 1133, 1320, 1522, 1739`), `PrimePowerGate`, `ExtAssembly` / `ExtAssemblyHigh`, `CertChecker`, `FastSieve`, `FastCertChecker` (with `fastCoverChainSearchMult` and general `fastTightOrbitChainSearch` drop-ins). **Do not recertify** `k ≤ 21` `H₀`.

**Silver-adapted Wave 1–4 & Lower-`k` infrastructure (all 0 `sorry`, 0 warnings, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
- **`S0` (`Bounds20_21.lean`, `scripts/compute_h0_20_21.py`):** pure-kernel `by decide` `H₀ = 1971 / 2217`, Euclidean (`910.72 / 1037.36`) and `DualCap+V2` (`907.94 / 1034.45`) bounds, thresholds, and `posInt_*_of_primeDivs` assemblers for `k = 20, 21`.
- **`S1`/`S2`/`S3` (`WeightedRounding.lean`, `StagedClosure.lean`, `TorusRppClosure.lean`):** ported Silver's `Rounding`, `ProductBound` T6, `Budget.AllOK`, `FlagBound` Thm G / `X2`, Babai `NearestPlane` + KZ pooling (`section_bound_R2`), `Waste` T5, `Staged` T8, `TorusPoints` (`W+`, Edmonds polytope, `L3+` contraction), `RppBound` (`Lemma R++` `withinRppQ`, `T7` `subspace_proper_flat_card_le`, non-circular two-stage `PB → PD` `staged_cells_pb_pd_closure`), and exact `RatLogCert` + `checkCellFinal_16_4_7` (`decide +kernel`).
- **`S4A` (`FlagGeometry.lean`, `6,310` lines):** ellipsoidal inclusion, `sum_bStar_gt_l2` & `sum_bStar_gt_clearance` (`1/4`/`2/9`/`L2`-center clearance avoidance, including §1b 15-piece coordinatewise `ex1_qmax_l2_cert`, `ex2`/`ex3` `D = 64` `1868/1905 × 10⁻⁴` for `n = 19, 20`, and Workstream #2B `scaled_clearance_ge_quarter_margin_of_ge_15`), Schur-complement covolume (`matrix_det_lemma`, `bordered_det_eq`, `schur_complement_covol_sq`, `projected_covol_sq_eq`), `SectionBoundHolds` bridges (including `r = 0`), and the **Workstream #1 cell-coupled sharp `U_bound` + `H₀`-free `W`-cancelled AM-GM bridge** (`prod_u_sq_div_q_W_le_cell_sharp`, `prod_u_sq_div_q_W_le_cell_amgm`, `log_prod_le_cell_sharp`, `log_prod_le_cell_amgm`).
- **`GcdShiftGen` (`GcdShiftGen.lean`, `1,343` lines):** generalized Rosenfeld `dmaxTable n` for `n = 6..20, e = 0..5` (`gcd_le_Dmax_of_table`, `gcd_le_Dmax_n`) + per-rank `min(sharp, amgm)` `rankPrefPowN` / `maxCellPrefPowN` + prime-free `D_max` closure (`checkDmaxWitnessCellSharp`, `heavy_class_closed_Dmax_of_cell_table`), eliminating small-`k` (`k ≈ n - e`) coloop failures in both Prime-Free Stage 1 (`strict_PB_Dmax`) and Stage 2 without any prime divisors.
- **`S4B` (`BudgetTablesExt.lean` `n = 15..20`, `3,071` lines; `BudgetTablesLow.lean` `n = 6..14`, `1,390` lines; `42.87s`; `scripts/gen_budget_rpp_tables.py`):** `RppAllOK` soundness + pure-kernel `decide +kernel` tables (`tableA`, `tableB`, `tableRppA`, `tableRppB` at `M = 16`, targeted `M = 64` §6/`RppM64Upgrades` `78` tuples & §2/`RppM64UpgradesLow` `9` tuples, and targeted **`M = 128`** §7/`RppM128Upgrades` `6` tuples & §3/`RppM128UpgradesLow` `5` tuples) across the full `k = 7..21` range.
- **`S4C / S4D` (`scripts/build_staged_cells.py`, `scripts/emit_staged_cells_lean.py`, `StagedCells.lean` `29,597` lines):** `RelationRankTierB` `r = 4, 5, 6` caps across `n = 15..20` + Workstream #1 cell-coupled `min(sharp, amgm)` (`checkDmaxWitnessCellSharp` / `checkPDWitnessCellSharp`) + Workstream #2 `(4, 7, 126)` Schur `H` certs (`10` theorems `schur_H_{fifteen,sixteen,seventeen,nineteen,twenty}_r4_{sum1,out}`) & `(4, 7, 171)` quarter-margin clearance + prime-free `D_max` (`GcdShiftGen`) + iterative `B_s` updating + `M = 128` `RppAllOK` (`4,930` cells `checkCellFinal`, `298` `D_max` witnesses, `3,328` PD witnesses, `44` `log_bound_of_cert_sub` certs). Prime-Free Stage 1 `strict_PB_Dmax` reaches **`451.63 / 539.45 / 635.85 / 741.12 / 856.44 / 981.03`**; **Track A `Strict → PD` (zero `hcoloop`) = Track B `AllOK → PD` (`baseLcm` and `D_forced`)** reaches the `R++(M=128)` floor everywhere at **`393.13 / 462.26 / 542.22 / 632.03 / 730.32 / 839.37`** (keeping `k = 19 p ≥ 331` at **`95` primes, `p_max = 947`**!). Attribution: David H. Silver (`github.com/silverdavi/lonely-runner`, Zenodo `10.5281/zenodo.24662550`). Summary: [`ideas/S4_staged_bounds_k16_k21.md`](../../ideas/S4_staged_bounds_k16_k21.md).
- **Lower-`k` `S4` (`scripts/build_staged_cells_low.py`, `scripts/emit_staged_cells_low_lean.py`, `StagedCellsLow.lean` `24,239` lines):** Workstream #1 cell-coupled `checkDmaxWitnessCellSharp` / `checkPDWitnessCellSharp` + prime-free `D_max` + iterative `B_s` + multi-rank `RelationRank` across `k = 7..15`: `strict_PB_Dmax` `35.07 / 56.20 / 83.78 / 117.89 / 158.64 / 204.66 / 261.51 / 322.60 / 395.78`, Track A `Strict → PD` **`31.84 / 50.99 / 73.83 / 101.56 / 134.99 / 175.81 / 223.54 / 275.52 / 333.87`**, Track B `AllOK → PD` `30.17 / 47.21 / 68.64 / 96.48 / 129.46 / 168.69 / 213.68 / 260.95 / 319.54` (`9` baseline certs, `26` Schur `H` certs, `1,931` cells `max_t=20 <= 25`, `216` `D_max` witnesses, `1,592` PD witnesses, `46` prime certs). Summary: [`ideas/S4_staged_bounds_k7_k15.md`](../../ideas/S4_staged_bounds_k7_k15.md).
- **`S5` (`ForcedPrimePowers.lean`, `scripts/find_forced_divisors.py`):** ported Silver's `LiftTree` + `D16..D20` reductions (`+4.28..+8.37` nats over `baseLcm`); proved both pure `q`-adic `find_adversary` (`2^5, 3^3, 5^2` through `M = 256, 81, 125`) AND mixed-modulus `find_mixed_adversary` (`--mixed`: `2^5 @ M=96, 192`, `3^3 @ M=54, 108`, `5^2 @ M=150`) are **100% obstructed** at all `n = 12..20` (`k = 13..21`).
- **`S6` & `CompositeTightBridge` (`CompositeTightOrbit.lean` 5,661 lines, `CompositeTightLow.lean` 14,238 lines, `RustTightLiftLog.lean`, `CompositeTightBridge.lean`):** ported Silver's composite-`K` `interval_model` + `TightCertTree`/`TightStepTree`/`TightMaskTree` across high-`k` (`hasLR_tightLift17_ge5000`) and lower-`k` (`hasLR_tightLift11_ge505`, `hasLR_tightLift15_ge881`), wired end-to-end via `rustTightLiftLog_sound` -> `dvd_speedProd_{twelve,sixteen,eighteen}_of_rustTightLift` and solver `tight_lift_only`.
- **`S7`, Solver Upgrades, & Lowered Prime Floors (`WeightedGain.lean`, `StagedPrimeFloors.lean` 10,746 lines, `build_prime_floors.py`, `wgain.rs`, `solver.rs`, `emit_rust_trust.py`):**
  - `StagedPrimeFloors.lean`: `18` verified Track A lowered-floor & screened-`q^e` variants (`k = 18` `p ≥ 173` + `289`; `k = 19` `p ≥ 163`, `p ≥ 211` + `361, 289, 343`; `k = 20` `p ≥ 211` `[211..937]` < `1025`), strictly `[propext, Classical.choice, Quot.sound]`.
  - Python `ProcessPoolExecutor --workers 4`: `3.65×` on `build_staged_cells.py --verify-only`, `2.00×` on `build_staged_cells_low.py`, `5.74×` on `gen_budget_rpp_tables.py --dry-run`.
  - `tools/emit_rust_trust.py`: bounded `--jobs`/`--max-cores` worker pool, single end-of-run log write, `--orderly-auto`, `--wgain-min-rem`, and `--mode tight-lift`.
  - `tools/solver`: `INV_F64` LUT, incremental `cv`/`deg` + forced-speed unit propagation (`LR_UNIT_PROP`), `LR_WGAIN_MIN_REM`, depth-3 Orderly `LR_ORDERLY=5` (`O5`) + `O4`/`O5` forbid propagation + `LR_ORDERLY=auto`, and `tight_lift_only` (`24/24` `cargo test --release`, `67/67` soundness configs `0` mismatches).

**Zonotope & Relation-Rank bounds (`ZonotopeL4`, `ZonotopeAssembly`, `RelationRank*`, all pure kernel `by decide`, 0 `native_decide`, standard axioms):**
- `DualCap + 2D-Voronoi` (`k = 7..21`) + unconditional `L₄` (`k = 15..19`); Tier A (`k = 6..19`), Tier A+ `RelationRankSchur` (`k = 15 → 409.29`, Schur `H_{0,r}`, `gFull`, PAV `γ(r,a)`), and **Tier B `RelationRankTierB`** (`k = 16..19 → 465.32 / 553.38 / 650.06 / 755.59`). *(Full table in [`BOUNDS.md`](BOUNDS.md); freeze-6 `ρ = 4/5` is disproved in [`HANDOFF_ZONOTOPE.md`](HANDOFF_ZONOTOPE.md).)*

**Tight-orbit Idea B + Toner `W` & `C.2`:** `TightOrbit.lean` (Prop 4.1), `LinPatternsNineteen.lean` (`p ≥ 331` for `K = 19`), `TightOrbitAssembly.lean`, `TightOrbitLrc1.lean` (`BitSet8` `p ≤ 1025` `OP_TIGHT_ORBIT = 10` replay + `tools/solver/src/cert.rs`), and `WeightedShiftC2.lean` (Toner Lemma C.3 `W` + Prop C.2 `c2Cert`, unlocking `k = 19` tight-orbit kills down to `p = 163` at `j = 2` with `useW = true`). Note for composite `k = 18`, direct `[2,3,3]` + Idea L already kills the tight orbit at `p ≥ 307`.

**`tools/solver` (`lr-solver`, 19/19 `cargo test --release`, 0 warnings):**
- `LR_CAP=2` (`Idea A`), `LR_LIFT_PRUNE=1` (`Idea L`), `CoverTables` composite `ell_primes` fix (`Idea M`, `361` usable at `k = 16`), `LR_ORDERLY=1|3|4` + `LR_ORDERLY_LEAF=1` (`Idea O`, forces `fix0` off, `LR_SHARD`, `knuth`/`klift`), `LR_WSHIFT=1` (`W`), `LR_LPCUT`/`LR_LPWARM=1`/`LR_LPRCF=1` (`R24` packing-dual LP), **`LR_LPACTIVE=1`** (`lp_active.rs`, `~2.6×` faster LP at `k = 18..19`, beats `LPWARM`), `LR_LPCUTS`/`LR_BRANCH` (`lp_cuts.rs`, `25–36%` node reduction via branching), and `LR_WGAIN=0..3` (`wgain.rs`). All experimental env levers default OFF and are ignored in `generate_cert` so Lean certs remain valid.

## Open work

1. **Lean O DFS integration (needs frozen `FastSieve.lean`):** math core (`Orderly.lean`) is DONE (`exists_orderly_canonical_*`, `orderly_O1/O3/O4`). Integrating into `FastSieve.fastCoverSearchU64` + LRC1 `OP_ORDERLY_CUT` awaits explicit user approval to edit `FastSieve.lean`. Until then, never set `LR_ORDERLY` when emitting Lean certs.
2. **Discharge remaining `S4` hypotheses (`KZ` dual-lattice basis existence / `hcoloop`):** `FlagGeometry.lean` and `StagedCells.lean` cleanly isolate KZ/HKZ basis existence (for general `m`, plus rank-1 `hcoloop` for Track B `AllOK`) matching Silver's `Master.lean` trust boundary. Optional future work: internalize KZ basis existence or extend `RelationRankTierB` directly to `k = 20, 21`.
3. **`k = 18..21` production sieve, Idea B / `W` floor runs, & GPU port:**
   - **GPU port (Metal/CUDA)** of the cover DFS is the main remaining compute multiplier (combine `A+L+O4`, active/gain pruning `wgain`, and GPU-friendly branching).
   - **`k = 19` (`K = 19` prime):** `StagedCells.lean` Track A `Strict → PD` (`D_18`, `632.03`, zero `hcoloop`) already brings the pure Idea-B list (`p ≥ 331`) down to **`95` primes with `p_max = 947 ≤ 1025`** (matching Track B inside `TightOrbitLrc1.lean`'s `BitSet8` range!); or pair Stage-1 `LR_WSHIFT=1` (`163..317`) with Prop C.2.
   - **`k = 18` (`K = 18` composite):** direct `[2,3,3]` + Idea L at `p ≥ 307` plus full-tree `W` floor screens (`scripts/screen_floor.py`) + `CompositeTightOrbit` (`hasLR_tightLift17_ge5000`). With `S4` Track A & Track B `PB → PD` (`542.22` across both `baseLcm` and `D_17`), `p ≥ 257` needs only `85` (`baseLcm`) or **`84` (`D_17`, `p_max = 797`)** primes, or `[19..571]` across all small primes.

Do not: replay Allikvere/Toner/Silver searches; chase `p²` / Idea C; recertify `H₀`; edit `FastSieve.lean`, `ProductBound.lean`, `ZonotopeKannan.lean`, or `ProductBoundQ.lean`; set `LR_ORDERLY` when emitting Lean certs.

## Conventions (easy to get wrong)

- Lean `LonelyRunnerConjecture k` = **`k` total runners**. `HasLR` / `PosInt n` = **`n` moving**, gap `1 / (n + 1)`. Papers' `k` = Lean `n`.
- `hasLR_of_gcdExcept` takes `v : Fin (n+1) → ℕ` and `PosInt n`; `lonelyRunnerConjecture_of_posInt n` needs `PosInt` for all `m ≤ n`.
- Lean `v4.37.0-rc1`: `module` + `public import` + `@[expose] public section`. Build with `lake`; freeze `let` bindings before `ring` / `field_simp`.
- Do not edit files claimed by another active agent.
