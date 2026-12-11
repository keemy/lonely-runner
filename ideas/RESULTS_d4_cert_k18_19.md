# Campaign D Wave D4 Pure-Kernel Certificates (`k = 18, 19`): `StagedCellsW17Quartic18` & `StagedCellsW17Quartic19`

## 1. Executive Summary

We emitted and pure-kernel verified **`LonelyRunner/Sieve/StagedCellsW17Quartic18.lean`** (`k = 18`, `n = 17`, `D = 12,252,240`) and **`LonelyRunner/Sieve/StagedCellsW17Quartic19.lean`** (`k = 19`, `n = 18`, `D = 232,792,560`) on top of `QuarticColoopBridge.lean` (`aea4b19`), `RelationCapsSpecConeV3.lean` (`49b1c95`), and `GenumCapsW15R6.lean`.

Both modules certify **Track `G` (`baseLcm` analytic `log B` ONLY, zero `+PP`/`+Cherry`)**, are **100% Stage-2 CLOSED** across every merged `W`-interval with **zero Stage-2 penalty above the exact Stage-1 `rppW` ceiling**, build with **0 errors / 0 warnings / 0 `sorry` / 0 `native_decide`**, and pass exhaustive `Lean.collectAxioms` across all **4,212 theorems** (`1,908` for `k = 18`, `2,304` for `k = 19`, `bad = 0`) with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

| `k` (`n`) | `D = baseLcm` | W16 (`StagedCellsW15Sharp`) `B_scen / B_target` | W17 (`StagedCellsW17Quartic`) `B_scen / B_target` | Exact `rppW` Ceiling | Analytic `Δ` vs W16 (`B_scen / B_target`) | Merged `W`-Slices (Coloop Cells) | Lines |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **18 (`17`)** | `12,252,240` | `496.7419 / 496.7581` (`15399/31`, `4967581/10000`) | **`475.4125 / 475.4364`** (`38033/80`, `1188591/2500`) | `475.4123` (`W = [1.000, 1.025]`, cell `(6, 8)`) | **`-21.3294 / -21.3217` nats** | `19` (`5,163` cells, `1,178` rows) | `6,540` |
| **19 (`18`)** | `232,792,560` | `572.5019 / 572.5121` (`299991/524`, `5725121/10000`) | **`549.4409 / 549.4647`** (`51098/93`, `5494647/10000`) | `549.4407` (`W = [1.000, 1.025]`, cell `(6, 10)`) | **`-23.0610 / -23.0474` nats** | `23` (`6,829` cells, `1,564` rows) | `7,987` |

### Note on `probe_d1_rpp_geometry.py` Exploratory Estimate vs Exact Pure-Kernel Ceiling

The exploratory probe `scripts/probe_d1_rpp_geometry.py` estimated `~467.6` (`k = 18`) and `~541.2` (`k = 19`) because `audit_campaign_a_frontier.py` linearly interpolated `q(w) = 1 + w^(1/8)` between `w = 0` and `w = 1e-3` in `ColoopLambdaShift` Case B (`k₀ ∉ F`, tiny `W_F`), underestimating the steep `W_F^(1/8)` rise near `0`. Under exact rational `QuarticSharpCore.qQuarticOfWUpQ` (`M = 1024`, `M_H = 6`, `Q = 1024`) + exact `ColoopLambdaShift`, the true Stage-1 `rppW` peaks are **`475.4123`** (`k = 18`, `-21.35` nats vs W16) and **`549.4407`** (`k = 19`, `-23.07` nats vs W16) at `W = [1.0000, 1.0250]` (matching the same `W_F^(1/8)` behavior independently confirmed by `d4-backport-k12-17`). Checking `M_H = 8` vs `M_H = 6` gave identical prime counts across all 7 variants with `+0.08..+3.00` nat margins, so `M_H = 6` was selected for faster `decide +kernel` verification.

---

## 2. Stage-2 Breakthrough: `ρ`-Coupled `T3w` + Multi-Bucket Dyadic PDD Ladder (`0.000` Nat Stage-2 Penalty)

Because `Mix(.50, 1/4)` + `Coloop λ-Shift` + `Vor2D` + `SpecConeV3` dropped the Stage-1 ceiling by `21–23` nats below W16, naive Stage-2 `Lagrange-(C, E')` from `a = 0` hit a `r = 5` ignition wall ~`6–10` nats above Stage-1 (`~481.6` for `k = 18`, `~560.1` for `k = 19`).

We eliminated the entire Stage-2 penalty via two 100% sound pure-kernel extensions (formalized inside `section Stage2Extensions` of both emitted modules, with zero edits to any existing Lean file):

1. **`ρ`-Coupled `T3w` (`theorem_G_T3w_of_qC`, `speedWeightQuartic_le_qC_of_share`, `checkStage2RhoT3wDmaxRowQ`, `stage2_rhoT3w_dmax_margin`, `checkStage2RhoT3wPddRowQ`):**
   On any rank-1 class `C` with `classWeightShareQuartic u C ≤ d^2 * th2QuarticW M j W_hi Fj 1`, every coordinate `i ∈ C` satisfies `w_i ≤ ∑_{s ∈ C} w_s ≤ min(1/2, d^2 * th2 * W_hi)`, hence
   `speedWeightQuartic (u i) ≤ qC := qQuarticOfWUpQ M (min (1/2) (d^2 * th2 * W_hi)) ≈ 1.05` (instead of global `Q_max = 2`).
   Substituting `qC` for `2` in `WeightedRounding.theorem_G_T3w` sharpens the rank-independent `T3w` threshold `qC * num^2 * (k + 1)^2 ≤ (n - k)^2 * den^2` by `~1.9×`, closing thousands of `(j, k)` branches across all ranks `r ∈ [5..11]` simultaneously.

2. **Multi-Bucket Dyadic PDD Ladder (`Stage2LagrangePddBucket`, `Stage2LagrangePddLadderRow`, `checkStage2LagrangePddLadderRowQ`, `exists_bucket_of_checkPddLadderBucketsQ`, `stage2_lagrange_pddLadder_closed`):**
   Partitions `1 ≤ d < gTop` into contiguous buckets `[dLo, dHi]` where each bucket closes `d ≤ dHi` via `Lagrange-(C, E')` against the PDD lower bound certified at `d ≥ dLo` (and `d ≥ gTop` closes via PDD against `B0` or `Subset-GCD Dmax`).

### Exact Stage-2 Audit Counts (100% `verify_w17_track_div_exact` PASS across ALL merged intervals)

| `k` (`n`) | Merged Intervals Verified | `verify_w17_track_div_exact` Time | `rhoT3wDmax` Rows | `rhoT3wPdd` Rows | `LagrangeDmax` Rows | `LagrangePdd` Rows | `LagrangePddLadder` Rows | Failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **18 (`17`)** | `19 / 19` | `28.75s` | `645` | `3,303` | `18,665` | `23,744` | `19,996` | **`0`** |
| **19 (`18`)** | `23 / 23` | `78.30s` | `794` | `4,206` | `22,076` | `34,743` | `21,637` | **`0`** |

All bottleneck-slice final-stage witnesses (`prevCells_*_ok`, `lamList_*_ok`, `stage2RhoT3wDmax_*_ok`, `stage2Dmax_*_ok`, `stage2Pdd_*_ok`, and `stage2PddLadder_*_ok` for `k = 18`) are additionally checked directly by Lean's pure kernel (`decide +kernel`).

---

## 3. Exact `lr-wbounds pick-primes` Comparison: W16 (`StagedCellsW15Sharp`) vs W17 (`StagedCellsW17Quartic`)

Generated using stock `tools/wbounds` (`lr-wbounds pick-primes --k <K> --bound <B_target> --d <D> --p-min <P>`, `verify_log_bound_cert_sub: PASS` on all 14 runs). Every W17 Knapsack DP prime list matches the corresponding `primes_*` definition in `StagedCellsW17Quartic{18,19}.lean` bit-for-bit.

### `k = 18` (`n = 17`, `D = 12,252,240`, `B_target`: `496.7581 -> 475.4364`, `Δ = -21.3217` nats)

| Variant (`p_min`) | Wave | Consec Count (`p_max`) | DP Count (`p_max`) | DP `log N` (`margin`) | DP Model Cost | Δ Primes (Consec / DP) | DP Cost Reduction |
|---|---|---:|---:|---:|---:|---:|---:|
| **`p_gt_18`** (`19`) | W16 | `92` (`523`) | `91` (`557`) | `496.7799` (`+0.0218`) | `2,185,910.0` | — | — |
| **`p_gt_18`** (`19`) | **W17** | **`88` (`499`)** | **`88` (`521`)** | `477.8241` (`+2.3877`) | **`1,326,950.4`** | **`-4p` / `-3p`** (`p_max 557→521`) | **`-39.30%`** |
| **`p_ge_163`** (`163`) | W16 | `82` (`653`) | `81` (`683`) | `496.8605` (`+0.1024`) | `18,655,261.8` | — | — |
| **`p_ge_163`** (`163`) | **W17** | **`78` (`631`)** | **`78` (`647`)** | `476.2180` (`+0.7816`) | **`13,325,542.5`** | **`-4p` / `-3p`** (`p_max 683→647`) | **`-28.57%`** |
| **`p_ge_211`** (`211`) | W16 | `80` (`701`) | `80` (`719`) | `500.8185` (`+4.0604`) | `31,632,177.8` | — | — |
| **`p_ge_211`** (`211`) | **W17** | **`77` (`677`)** | **`76` (`701`)** | `475.5204` (`+0.0840`) | **`25,436,577.8`** | **`-3p` / `-4p`** (`p_max 719→701`) | **`-19.59%`** |
| **`p_ge_257`** (`257`) | W16 | `78` (`743`) | `78` (`773`) | `496.8228` (`+0.0647`) | `52,646,182.3` | — | — |
| **`p_ge_257`** (`257`) | **W17** | **`75` (`727`)** | **`75` (`733`)** | `476.9621` (`+1.5257`) | **`40,704,878.0`** | **`-3p` / `-3p`** (`p_max 773→733`) | **`-22.68%`** |

### `k = 19` (`n = 18`, `D = 232,792,560`, `B_target`: `572.5121 -> 549.4647`, `Δ = -23.0474` nats)

| Variant (`p_min`) | Wave | Consec Count (`p_max`) | DP Count (`p_max`) | DP `log N` (`margin`) | DP Model Cost | Δ Primes (Consec / DP) | DP Cost Reduction |
|---|---|---:|---:|---:|---:|---:|---:|
| **`p_gt_19`** (`23`) | W16 | `102` (`601`) | `102` (`607`) | `572.5811` (`+0.0690`) | `16,031,837.4` | — | — |
| **`p_gt_19`** (`23`) | **W17** | **`99` (`587`)** | **`98` (`607`)** | `549.7263` (`+0.2616`) | **`11,323,015.4`** | **`-3p` / `-4p`** (`consec 601→587`) | **`-29.37%`** |
| **`p_ge_211`** (`211`) | W16 | `91` (`773`) | `91` (`797`) | `576.4940` (`+3.9819`) | `182,996,189.7` | — | — |
| **`p_ge_211`** (`211`) | **W17** | **`87` (`751`)** | **`87` (`757`)** | `549.9070` (`+0.4423`) | **`128,516,396.0`** | **`-4p` / `-4p`** (`p_max 797→757`) | **`-29.77%`** |
| **`p_ge_331`** (`331`) | W16 | `87` (`883`) | `87` (`911`) | `572.8121` (`+0.3000`) | `703,322,831.3` | — | — |
| **`p_ge_331`** (`331`) | **W17** | **`84` (`863`)** | **`84` (`911`)** | `552.4629` (`+2.9982`) | **`560,595,561.0`** | **`-3p` / `-3p`** (`consec 883→863`) | **`-20.29%`** |

---

## 4. Verification Transcript

- **Python Emitter Syntax Check:**
  - `python3 -m py_compile scripts/emit_w17_quartic_k18_19.py` → **PASS** (`0` errors).
- **Pure-Kernel Lean `v4.37.0-rc1` Build:**
  - `lake build LonelyRunner.Sieve.StagedCellsW17Quartic18` → **`Build completed successfully (18408 jobs).`** (`37m44s`, `0` errors, `0` warnings).
  - `lake build LonelyRunner.Sieve.StagedCellsW17Quartic19` → **`Build completed successfully (18408 jobs).`** (`1h8m57s`, `0` errors, `0` warnings).
  - `lake build LonelyRunner.Sieve.StagedCellsW17Quartic18 LonelyRunner.Sieve.StagedCellsW17Quartic19` → **`Build completed successfully (18410 jobs).`** (`0` errors, `0` warnings).
- **Hygiene & Privacy Audit:**
  - `grep -nE "\b(sorry|native_decide|admit|axiom)\b" LonelyRunner/Sieve/StagedCellsW17Quartic18.lean LonelyRunner/Sieve/StagedCellsW17Quartic19.lean` → **`0` code hits** (only the module docstring comment).
  - `module` + `public import` + `@[expose] public section` verified on both Lean files.
  - `PRIVACY_OK` (zero personal usernames or paths); zero edits to any existing Lean file, `tools/**`, frozen files, or `tools/fleet/fleet.db`.
- **Exhaustive `Lean.collectAxioms` & `#print axioms` Audit:**
  - `LonelyRunner.Sieve.StagedCellsW17Quartic18`: **`1,908` theorems checked, `bad=0`**.
  - `LonelyRunner.Sieve.StagedCellsW17Quartic19`: **`2,304` theorems checked, `bad=0`**.
  - All 7 flagship endpoints + `hasCapSound_capW17_{17,18}` + `tables_*_cover` + `tables_*_all_ok` + Stage-2 soundness lemmas (`theorem_G_T3w_of_qC`, `speedWeightQuartic_le_qC_of_share`, `stage2_rhoT3w_dmax_margin`, `stage2_lagrange_pddLadder_closed`, `stage2PddLadder_17_G_quartic_baseLcm_i11_s6_ok`) depend strictly on **`[propext, Classical.choice, Quot.sound]`**:
    - `LonelyRunner.StagedCellsW17Quartic18.lonelyRunnerPosInt_W17Quartic_17_G_quartic_baseLcm_p_gt_18`
    - `LonelyRunner.StagedCellsW17Quartic18.lonelyRunnerPosInt_W17Quartic_17_G_quartic_baseLcm_p_ge_163`
    - `LonelyRunner.StagedCellsW17Quartic18.lonelyRunnerPosInt_W17Quartic_17_G_quartic_baseLcm_p_ge_211`
    - `LonelyRunner.StagedCellsW17Quartic18.lonelyRunnerPosInt_W17Quartic_17_G_quartic_baseLcm_p_ge_257`
    - `LonelyRunner.StagedCellsW17Quartic19.lonelyRunnerPosInt_W17Quartic_18_G_quartic_baseLcm_p_gt_19`
    - `LonelyRunner.StagedCellsW17Quartic19.lonelyRunnerPosInt_W17Quartic_18_G_quartic_baseLcm_p_ge_211`
    - `LonelyRunner.StagedCellsW17Quartic19.lonelyRunnerPosInt_W17Quartic_18_G_quartic_baseLcm_p_ge_331`

---

## 5. Strictly Owned Deliverables

1. `scripts/emit_w17_quartic_k18_19.py`
2. `LonelyRunner/Sieve/StagedCellsW17Quartic18.lean`
3. `LonelyRunner/Sieve/StagedCellsW17Quartic19.lean`
4. `ideas/RESULTS_d4_cert_k18_19.md`
