# Wave 10: Pure-Kernel Stacked `Mix(.70, .50)` + `HKZ-3` + `φ₂` Bounds for `k = 15, 16, 17` (`n = 14, 15, 16`)

## Executive Summary

We built a deterministic pure-kernel emitter [`scripts/emit_wsqrt_mid.py`](../scripts/emit_wsqrt_mid.py) (using an isolated scratch copy of `tools/wbounds`, leaving `tools/wbounds/` untouched) and emitted three self-contained Lean 4 (`v4.37.0-rc1`) certificate modules stacking:
- Sharp sqrt-metric **`Mix(.70, .50)`** (`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`) with exact `t = √u` two-sided (`λ ≥ 0` and `λ < 0`) `H_W` dual exponential grids (`SqrtMetricW.SqrtGridPt`),
- Exact `t = m/M` `W_lo`/`u₀ = 1` `R++` shift slices (`M = 512`, `Q = 256`, `ρ_min = 2`, verified via `rppPassTableFastWSqrtQ_sound`),
- 3D Hermite **`HKZ-3 (γ₃³ = 2)` + `φ₂` Voronoi DP** (`Hkz3Pooling` / `checkPoolHKZ3Nat`),
- Pure-Euclidean `RelationRankTierB` rank-4 clearance splits (`rank4_a6_extract` / `close_supp6_quarter` / `close_supp6_excep_l2` with `w = 1/2 ≤ 7/10 = 1/Q_max`, `rank4_a_eq_7`, `rank4_a_ge_8_quarter_or_29` for `n = 15, 16`), and
- `Q_max = 10/7` Stage-2 `PddWaste` / `Dmax` closure (`lonelyRunnerPosInt_of_wsqrt_hkz3_tables`).

### Headline Discoveries

1. **Unconditional Zero-`GenumCaps` Closures for `k = 16` & `k = 17` Using Existing Completed Proof Bundles:**
   - **`k = 16` (`n = 15`) Track `P`**: drops **`-9.2955` nats** (`386.2614 → 376.9659`), which is **strictly below** our already-audited 62-prime `k16_g_v2` proof bundle (`ln D = 377.1505`, `+0.1846` margin). Thus `k = 16` can now close **100% unconditionally (zero `GenumCaps`)** with zero additional sieve work!
   - **`k = 17` (`n = 16`) Track `P`**: drops **`-7.0583` nats** (`446.8025 → 439.7442`), beating even the previous Allikvere **Track `G`** bound (`441.1670`) by **`-1.4228` nats** and closing with **`+2.4107` nats margin** against our audited 71-prime `k17_g_v2` + `pp_gate = 289` bundle (`ln D = 442.1549`) — or even with **no `pp_gate = 289`** using 71 primes `[211..661]` (`ln D = 442.3126`, `+2.5684` margin)!
2. **New Track `G` Records & Measured Repro Speedups (`GenumCapsLow.genumCaps{15,16}_clean`):**
   - **`k = 16` (`n = 15`) Track `G`**: **`371.8068`** (`-3.6616` nats vs Allikvere clean `375.4684`, `-3.5125` nats vs `k16_g_v2` target `375.3193`). Drops `p = 193` (`804.1s` measured) from `k16_g_v2` with zero new primes (`61` primes, `4.92%` wall-time savings, **`1.052×` repro speedup**, `16,342.7s → 15,538.7s`).
   - **`k = 17` (`n = 16`) Track `G`**: **`435.2187`** (`-5.9483` nats vs Allikvere `441.1670`). Drops top prime **`p = 661`** (`15,982.7s = 4.44h` measured!) from `k17_g_v2` with zero new primes (`70` primes `[31, 211..659]`, `8.50%` wall-time savings, **`1.093×` repro speedup**, `52.22h → 47.78h`).
3. **`k = 15` (`n = 14`) Track `P` Record & `w10-deg2-low` Synergy:**
   - **`k = 15` (`n = 14`) Track `P`**: drops **`-8.3599` nats** (`333.0436 → 324.6837`).
   - **`k = 15` (`n = 14`) Track `G`**: currently **`318.1034`** under `GenumCapsLow.genumCaps14_clean` (`+3.2113` nats vs Allikvere clean `314.8921`) solely because two sound `mOut > 0` `a < n` cells — `(3, 6) ≤ 45` (`318.0634`, 2 surviving orbits) and `(4, 6) ≤ 225` (`316.4917`, 23 surviving orbits) — dominate under `Q_max = 10/7` where `H_3` has 11 `q(u)` factors. Every remaining cell lies at or below **`(4, 7) ≤ 276 → 311.5865`** (`-3.31` nats vs Allikvere clean `314.8921`).
   - Similarly, on `k = 16` Track `G`, tightening `(4, 7) ≤ 216` (`371.77`) and `(4, 8) ≤ 225` (`369.49`) unlocks **`365.66`** (`-9.81` nats); on `k = 17` Track `G`, refuting the single `D = 48` orbit of `(4, 6) ≤ 55` (`435.18`) unlocks **`(6, 10) → 431.74`** (`-9.42` nats, dropping a second `~643` prime for `~16%` total repro savings!). These exact targets were shared with `w10-deg2-low` (#297), and `scripts/emit_wsqrt_mid.py --extra-caps <json>` supports immediate deterministic re-emission.

---

## 1. Per-`k` Bound Comparison (`baseLcm`, Stage-2-CLOSED)

| `k` (`n`) | `baseLcm` (`D`) | Track | Baseline Allikvere `W` `B_target` | **New `WSqrt + HKZ-3` `B_scen`** | **New `WSqrt + HKZ-3` `B_target`** | **ΔB (nats)** | Exact `B_scen` / `B_target` (`ℚ`) | Intervals / `R++` Slices | Binding Cell `(r, a)` | Next Cell (Post-`deg2` Target) |
|---:|---:|---|---:|---:|---:|---:|---|---:|---|---|
| **15** (`14`) | `360,360` | **P** | `333.0436` | **`324.6439`** | **`324.6837`** | **`-8.3599`** | `42853/132` / `3246837/10000` | `21` / `27` | `(3, 5)` (`D=45`) | `(3, 4)` (`321.07`) |
| **15** (`14`) | `360,360` | **G** (`genumCaps14_clean`) | `314.8921` *(clean)* | `318.0755` | `318.1034` | `+3.2113`\* | `16858/53` / `1590517/5000` | `21` / `27` | `(3, 6)` (`D=45`) | `(4, 6)` (`316.49`) → `(4, 7)` (**`311.59`**, `-3.31`) |
| **16** (`15`) | `720,720` | **P** | `386.2614` | **`376.9351`** | **`376.9659`** | **`-9.2955`** | `29024/77` / `3769659/10000` | `19` / `28` | `(4, 6)` (`D=225` Tier-B) | `(5, 7)` (`373.81`) |
| **16** (`15`) | `720,720` | **G** (`genumCaps15_clean`) | `375.4684` *(clean)* | **`371.7734`** | **`371.8068`** | **`-3.6616`** | `47587/128` / `929517/2500` | `21` / `28` | `(4, 7)` (`D≤126` `q29`) | `(4, 8)` (`369.49`) → `(5, 7)` (**`365.66`**, `-9.81`) |
| **17** (`16`) | `12,252,240` | **P** | `446.8025` | **`439.7043`** | **`439.7442`** | **`-7.0583`** | `81785/186` / `2198721/5000` | `22` / `28` | `(5, 7)` (`D=1933`) | `(4, 8)` (`439.46`) |
| **17** (`16`) | `12,252,240` | **G** (`genumCaps16_clean`) | `441.1670` | **`435.1919`** | **`435.2187`** | **`-5.9483`** | `43084/99` / `4352187/10000` | `20` / `28` | `(4, 6)` `ex1` (`D=48`) | `(6, 10)` (**`431.74`**, `-9.42`) |

*\*On `k = 15` (`n = 14`), Track `G` is currently gated by `(14, 3, 6) ≤ 45` (`2` orbits) and `(14, 4, 6) ≤ 225` (`23` orbits), while the existing Allikvere `StagedCellsWLowG.lean` remains valid at `314.8921` and `Mix(.70, .50)` Track `P` sets a new unconditional record (`-8.36` nats).*

---

## 2. `lr-wbounds pick-primes` & Measured Repro Speedup vs Completed v2 Proof Bundles

All `20` `lr-wbounds pick-primes` runs (both model-cost and measured `proof_bundles/k{15,16,17}/primes.tsv` wall-time costs) returned **`verify_log_bound_cert_sub: PASS`**.

### 2.1 Direct Subset-Drop Reuse of Completed v2 Bundles (Zero New Sieve Primes)

| `k` (`n`) | Completed v2 Bundle (`primes.tsv`) | New Bound (`Track`) | Bundle `ln D` | Margin (`ln D - B`) | Dropped Primes | Measured Time Saved | New Repro Time | Repro Speedup |
|---:|---|---:|---:|---:|---|---:|---:|---:|
| **16** (`15`) | `k16_g_v2`: `62p [191..571]\{563}`, `16,342.7s` (`4.54h`) | **`371.8068`** (`G`) | `377.1505` | `+5.3437` → `+0.0810` | **`[193]`** (`61p` remain) | **`804.1s`** (`4.92%`) | **`15,538.7s`** (`4.32h`) | **`1.052×`** |
| **16** (`15`) | `k16_g_v2`: `62p [191..571]\{563}`, `16,342.7s` (`4.54h`) | **`376.9659`** (`P`, **0 `GenumCaps`**) | `377.1505` | **`+0.1846`** | `[]` (`62p` exact reuse) | `0.0s` *(eliminates all `GenumCaps`!)* | `16,342.7s` (`4.54h`) | Unconditional Track `P` closure |
| **17** (`16`) | `k17_g_v2` + `pp289`: `71p [31,211..661]`, `187,987.5s` (`52.22h`) | **`435.2187`** (`G`) | `442.1549` | `+6.9362` → `+0.4425` | **`[661]`** (`70p` remain) | **`15,982.7s`** (`4.44h`, `8.50%`) | **`172,004.8s`** (`47.78h`) | **`1.093×`** |
| **17** (`16`) | `k17_g_v2` + `pp289`: `71p [31,211..661]`, `187,987.5s` (`52.22h`) | **`439.7442`** (`P`, **0 `GenumCaps`**) | `442.1549` | **`+2.4107`** | `[]` (`71p` exact reuse) | `0.0s` *(eliminates all `GenumCaps`!)* | `187,987.5s` (`52.22h`) | Unconditional Track `P` closure |

### 2.2 Full `lr-wbounds pick-primes` Knapsack Table (`verify_log_bound_cert_sub: PASS` for all rows)

| `k` | Track / Variant | `D_eff` | `B_target` | `p_min` | Knapsack Count (`[min..max]`) | `ln(D_eff ∏ q)` | Margin | Model Cost (or Measured `s`) | Cert |
|---:|---|---:|---:|---:|---|---:|---:|---:|---|
| **15** | `G / baseLcm / p_gt_15` | `360,360` | `318.1034` | `17` | `63` (`[17..373]`) | `320.1066` | `+2.0032` | `11,703.8` model (`-14.47%` vs cons.) | **PASS** |
| **15** | `G / baseLcm / p_ge_191` | `360,360` | `318.1034` | `191` | `53` (`[191..509]\{499}`) | `319.8971` | `+1.7937` | `1,480.0s` meas. (`-3.60%` vs cons.) | **PASS** |
| **15** | `P / baseLcm / p_gt_15` | `360,360` | `324.6837` | `17` | `64` (`[17..373]`) | `325.9731` | `+1.2894` | `13,530.5` model (`-15.89%` vs cons.) | **PASS** |
| **15** | `P / baseLcm / p_ge_191` | `360,360` | `324.6837` | `191` | `54` (`[191..523]\{499,503}`) | `326.1567` | `+1.4730` | `1,597.2s` meas. (`-16.0%` model vs old Track `P` `274,326 → 230,389`) | **PASS** |
| **16** | `G / baseLcm / p_gt_16` | `720,720` | `371.8068` | `17` | `72` (`[17..431]`) | `374.0138` | `+2.2070` | `59,170.6` model | **PASS** |
| **16** | `G / baseLcm / p_ge_191` | `720,720` | `371.8068` | `191` | `61` (`[191..571]\{193,563}`) | `371.8878` | `+0.0810` | **`15,538.7s`** meas. (`-8.02%` vs cons., `-4.92%` vs `k16_g_v2`) | **PASS** |
| **16** | `P / baseLcm / p_gt_16` | `720,720` | `376.9659` | `17` | `72` (`[19..431]`) | `377.1441` | `+0.1782` | `67,544.0` model (`-8.60%` vs cons.) | **PASS** |
| **16** | `P / baseLcm / p_ge_191` | `720,720` | `376.9659` | `191` | `62` (`[191..571]\{563}`) | `377.1505` | `+0.1846` | **`16,342.7s`** meas. (`-18.15%` model vs old Track `P` `1,282,981 → 1,050,142`) | **PASS** |
| **17** | `G / baseLcm / p_gt_17` | `12,252,240` | `435.2187` | `19` | `81` (`[19..491]`) | `435.2462` | `+0.0275` | `411,755.5` model (`-7.80%` vs cons.) | **PASS** |
| **17** | `G / baseLcm / p_ge_211` | `12,252,240` | `435.2187` | `211` | `70` (`[211..661]\{613,631}`) | `435.8219` | `+0.6032` | `6,637,115.8` model (`-5.75%` vs cons.) | **PASS** |
| **17** | `G / v2+pp289` | `208,288,080` | `435.2187` | `211` (+`31`) | `70` (`[31,211..659]\{613,617,631}`) | `435.6612` | `+0.4425` | **`172,004.1s`** meas. (`-9.01%` vs cons., `-8.50%` vs `k17_g_v2`) | **PASS** |
| **17** | `P / baseLcm / p_gt_17` | `12,252,240` | `439.7442` | `19` | `82` (`[19..491]`) | `440.7952` | `+1.0510` | `412,662.1` model (`-7.60%` vs cons.) | **PASS** |
| **17** | `P / baseLcm / p_ge_211` | `12,252,240` | `439.7442` | `211` | `71` (`[211..661]\{613,631}`) | `442.3126` | `+2.5684` | `7,197,135.6` model (`-8.0%` model vs old Track `P` `7,821,890`) | **PASS** |
| **17** | `P / v2+pp289` | `208,288,080` | `439.7442` | `211` (+`31`) | `71` (`[31,211..661]\{613,617,631}`) | `442.1549` | `+2.4107` | **`187,986.8s`** meas. (exact reuse of completed `k17_g_v2`!) | **PASS** |

---

## 3. Emitted Artifacts & Verification Summary

### 3.1 Owned Files
- [`scripts/emit_wsqrt_mid.py`](../scripts/emit_wsqrt_mid.py) — deterministic Python + scratch-Rust emitter (`python3 -m py_compile`: **PASS**).
- [`LonelyRunner/Sieve/StagedCellsWSqrt15.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt15.lean) — `11,487` lines, `3,160` theorems (`24` `capAudit_14_*` + `11` `sqrtGridOk_14_*` + `27` `rppWSqrt_14_s*` + Track `G` & Track `P` staged tables & `6` flagship `LonelyRunnerPosInt 14` endpoints).
- [`LonelyRunner/Sieve/StagedCellsWSqrt16.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt16.lean) — `11,948` lines, `3,065` theorems (`21` `capAudit_15_*` + `11` `sqrtGridOk_15_*` + `28` `rppWSqrt_15_s*` + Track `G` & Track `P` staged tables & `6` flagship `LonelyRunnerPosInt 15` endpoints).
- [`LonelyRunner/Sieve/StagedCellsWSqrt17.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt17.lean) — `12,298` lines, `3,113` theorems (`27` `capAudit_16_*` + `11` `sqrtGridOk_16_*` + `28` `rppWSqrt_16_s*` + Track `G` & Track `P` staged tables & `6` flagship `LonelyRunnerPosInt 16` endpoints).
- [`ideas/RESULTS_w10_wsqrt_k15_k17.md`](RESULTS_w10_wsqrt_k15_k17.md) — this report.

### 3.2 Lean 4 Build & Axiom Verification (`v4.37.0-rc1`)
- **Targeted build:**
  ```
  lake build LonelyRunner.Sieve.StagedCellsWSqrt15 LonelyRunner.Sieve.StagedCellsWSqrt16 LonelyRunner.Sieve.StagedCellsWSqrt17
  Build completed successfully (18384 jobs).   [0 errors, 0 warnings]
  ```
- **Hygiene audit:** `0` `sorry`, `0` `native_decide`, `0` custom `axiom` declarations across all three modules; `module` + `public import` + `@[expose] public section` throughout.
- **Flagship `#print axioms` (all 18 `lonelyRunnerPosInt_WSqrtHkz_{14,15,16}_{G,P}_baseLcm_*` theorems):**
  Strictly `[propext, Classical.choice, Quot.sound]`.
- **Exhaustive `Lean.collectAxioms` across every single theorem in all 3 modules (`9,338` total theorems):**
  ```
  AUDIT LonelyRunner.Sieve.StagedCellsWSqrt15: theorems=3160 other_decls=439 bad=0 axioms_union=[propext, Classical.choice, Quot.sound]
  AUDIT LonelyRunner.Sieve.StagedCellsWSqrt16: theorems=3065 other_decls=479 bad=0 axioms_union=[propext, Classical.choice, Quot.sound]
  AUDIT LonelyRunner.Sieve.StagedCellsWSqrt17: theorems=3113 other_decls=509 bad=0 axioms_union=[propext, Classical.choice, Quot.sound]
  ```
