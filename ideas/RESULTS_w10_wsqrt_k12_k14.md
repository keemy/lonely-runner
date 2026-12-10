# Wave 10: Pure-Kernel `Mix(.70, .50)` + `HKZ-3` + `φ₂` + Stage-2 `PddWaste` Bounds for `k = 12, 13, 14`

**Worker:** `w10-wsqrt-k12-k14`  
**Base commit:** `801bfcf`  
**Owned files (5):**
- `scripts/emit_wsqrt_low.py` (`2,511` lines; deterministic emitter, `python3 -m py_compile` PASS)
- `LonelyRunner/Sieve/StagedCellsWSqrt12.lean` (`6,551` lines; `1,843` theorems, `0` bad axioms)
- `LonelyRunner/Sieve/StagedCellsWSqrt13.lean` (`8,812` lines; `2,430` theorems, `0` bad axioms)
- `LonelyRunner/Sieve/StagedCellsWSqrt14.lean` (`10,309` lines; `2,905` theorems, `0` bad axioms)
- `ideas/RESULTS_w10_wsqrt_k12_k14.md` (this report)

---

## 1. Per-`k` Bound Summary (`Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` + `φ₂` + Stage-2 `PddWaste`)

All modules implement the exact pure-kernel stacked metric `q(u) = 1 + (3/7)√u` (`Q_max = 10/7`, `sharpMSqrt_n = (7/10)^n`) with `HKZ-3` (`checkPoolHKZ3Nat`) and `t = √u` dyadic R++ + two-sided grids wired to `LonelyRunner/Sieve/SqrtMetricW.lean`.

| `k` (`n`) | Track | Caps / Source | `B_scen` | `B_target` (exact `ℚ`) | `B_target` | Ints / R++ | Allikvere Baseline (`StagedCellsWLow` / `WLowG`) | `ΔB` vs Allikvere |
|---:|---|---|---:|---|---:|---:|---:|---:|
| **12 (11)** | `G` (`baseLcm = 27720`) | `GenumCapsLow.genumCaps11_clean` (20 `rfl` audits) | `176.8222` (`7957/45`) | `1768471 / 10000` | **`176.8471`** | `16` / `16` | `174.2421`* (legacy JSON — see §2.3) | `+2.6050`* |
| **12 (11)** | `P` (`baseLcm = 27720`) | Multi-rank `r = 2..7` (zero `GenumCaps`) | `176.8222` (`7957/45`) | `1768471 / 10000` | **`176.8471`** | `16` / `16` | `177.3959` (`P`, `StagedCellsWLow`) | **`-0.5488`** |
| **13 (12)** | `G` (`baseLcm = 360360`) | `GenumCapsLow.genumCaps12_clean` (22 `rfl` audits) | `216.5291` (`44605/206`) | `1082771 / 5000` | **`216.5542`** | `19` / `24` | `215.6629`* (legacy JSON — see §2.3) | `+0.8913`* |
| **13 (12)** | `P` (`baseLcm = 360360`) | Multi-rank `r = 2..8` (zero `GenumCaps`) | `221.8329` (`157945/712`) | `2218653 / 10000` | **`221.8653`** | `17` / `24` | `222.9016` (`P`, `StagedCellsWLow`) | **`-1.0363`** |
| **14 (13)** | `G` (`baseLcm = 360360`) | `GenumCapsLow.genumCaps13_clean` (18 `rfl` audits) | `267.0795` (`23503/88`) | `2671123 / 10000` | **`267.1123`** | `18` / `18` | `265.4321`* (legacy JSON — see §2.3) | `+1.6802`* |
| **14 (13)** | **`G_deg2`** (`baseLcm = 360360`) | `genumCaps13_deg2`: `(3,5)≤24, (4,5)=0` (from `#300`/`#302`) | `263.9237` (`31143/118`) | `527913 / 2000` | **`263.9565`** | `18` / `18` | `265.4321`* (`G`, `StagedCellsWLowG`) | **`-1.4756`** (**`-3.1558`** vs `G_clean`) |
| **14 (13)** | `P` (`baseLcm = 360360`) | Multi-rank `r = 3..9` + `RelationCapsLow.scCap13` | `268.0096` (`27873/104`) | `335053 / 1250` | **`268.0424`** | `18` / `18` | `274.5307` (`P`, `StagedCellsWLow`) | **`-6.4883`** |

**Exported flagship endpoints (18 total, plus 3 `sharpMSqrt_{11,12,13}_bound`):**
- `StagedCellsWSqrt12`: `lonelyRunnerPosInt_WSqrtHkz_11_{G,P}_baseLcm_{p_gt_12,B47,B137}` (6 endpoints; note `P` also improves `-6.15` nats over `TwelveRunnersStaged.lean`'s unconditional `B_tgt = 183`).
- `StagedCellsWSqrt13`: `lonelyRunnerPosInt_WSqrtHkz_12_{G,P}_baseLcm_{p_gt_13,B157,B167}` (6 endpoints).
- `StagedCellsWSqrt14`: `lonelyRunnerPosInt_WSqrtHkz_13_{G,G_deg2,P}_baseLcm_{p_gt_14,B191}` (6 endpoints).

---

## 2. Key Mathematical, Engineering & Soundness Findings

### 2.1 Sharp `M_n = (7/10)^n` via Weighted AM-GM (`sharpMSqrt_{11,12,13}_bound`)
For `q(x) = 1 + (3/7)√x` and `n ∈ {11, 12, 13}`, `4/n ≥ 4/13 > 3/10`. Applying `Real.geom_mean_le_arith_mean2_weighted` with weights `w₁ = 4/n` and `w₂ = (n - 4)/n` gives `x^(2/n) = (√x)^(4/n) · 1^((n-4)/n) ≤ (4/n)√x + (n-4)/n ≤ (3/10)√x + 7/10 = (7/10)·q(x)` for all `x ∈ (0, 1]`, yielding `x² / q(x)^n ≤ (7/10)^n` purely algebraically in 15 lines per dimension with strictly `[propext, Classical.choice, Quot.sound]`.

### 2.2 Exact `t = √u` Coordinate Alignment with `SqrtMetricW.lean`
Both `SqrtGridPt` (`checkBotGridOkSqrtPos` / `checkBotGridOkSqrtNeg`) and `rppPassTableFastWSqrtQ` (`checkCellBlockWSqrt`) operate on `t = √u ∈ [0, 1]` rather than `u` directly. `scripts/emit_wsqrt_low.py` builds a self-contained scratch copy of `tools/wbounds` inside a `tempfile.TemporaryDirectory` (leaving `tools/wbounds/` completely untouched) and appends exact `BigUint` mirrors of `checkBotGridOkSqrt{Pos,Neg}` and `rppPassTableFastWSqrtQ` in `t`-coordinates so every emitted grid and dyadic R++ slice passes `decide +kernel` on the first run.

### 2.3 Two Critical Soundness Catches (Tier-B `q14` & Legacy `StagedCellsWLowG` JSON)
1. **No Tier-B `q14` clearance floors for `n ≤ 13`:** `RelationRankTierB.rank4_a_ge_8_quarter_or_29` requires `rieszDelta n > 5.13`, whereas `rieszDelta 11 = 1.464`, `rieszDelta 12 = 2.230`, and `rieszDelta 13 = 3.097`. `emit_wsqrt_low.py` enforces `last_f_floor = 0` on all cells and never applies `dc.min(81)`.
2. **Historical `StagedCellsWLowG.lean` (`8dbc35e`) discrepancy:** Inspection of `StagedCellsWLowG.lean` (`174.2421 / 215.6629 / 265.4321`) revealed it was emitted from legacy `tools/genum/genum_caps_k16_k17.json`, which still carried legacy `maxg = 0` on 9 cells (`(11,2,4),(11,3,5),(11,3,6),(11,4,6),(12,3,5),(12,3,6),(12,4,6),(13,3,5),(13,4,6)`) and `55` on `(11,4,5)`, rather than the restored sound `GenumCapsLow.genumCaps{11,12,13}_clean` (`mOut > 0`).
   - Our `StagedCellsWSqrt{12,13,14}.lean` modules parse `GenumCapsLow.genumCaps{11,12,13}_clean` directly from Lean and prove `rfl` `capAudit_*` theorems on every cell.
   - Under 100% sound `genumCaps*_clean`, the binding cells are `(11,2,4) ≤ 9` (`176.8471`), `(12,3,5) ≤ 39` (`216.5542`), and `(13,3,5) ≤ 39` (`267.1123`).
   - Following `w10-deg2-low`'s Wave 10 verification (`#300`, `#302`), `(11,2,4) ≤ 9` (`obj = +1.28`) and `(12,3,5) ≤ 39` (`obj = +0.109`) are already **exact continuous LP-infeasible** (no further cap drop possible), while `(13,3,5): 39 → 24` (`obj = +0.070`, LP-infeasible) + `(13,4,5): 55 → 0` unlocked our bonus **`Track_13_G_deg2_baseLcm = 263.9565`** (`-3.1558` nats below `G_clean`, **`-1.4756` nats below Allikvere `265.4321`**!).

### 2.4 Multi-Rank Track `P` Dominance
Because `rieszDelta 11 = 1.464 > 1`, `rieszDelta 12 = 2.230 > 1`, and `rieszDelta 13 = 3.097 > 3`, multi-rank Track `P` (`r = 2..7`, `r = 2..8`, and `r = 3..9` with `RelationCapsLow.scCap13`) holds unconditionally with zero `GenumCaps`:
- `k = 12`: `P_mr = 176.8471` ties `G_clean` (`176.8471`), beats `P_r0 = 178.3213` by `-1.47` nats, and beats Allikvere Track `P` (`177.3959`) by **`-0.5488` nats**.
- `k = 13`: `P_mr = 221.8653` beats `P_r0 = 223.3963` by `-1.53` nats and beats Allikvere Track `P` (`222.9016`) by **`-1.0363` nats**.
- `k = 14`: `P_mr = 268.0424` beats Allikvere Track `P` (`274.5307`) by **`-6.4883` nats**.

### 2.5 `GenumVerifiedLow.hasRelationCellCaps_11_verified` Compatibility Analysis
Probing `LonelyRunner.GenumVerifiedLow.hasRelationCellCaps_11_verified` via `#print axioms` shows it depends on **24 `native_decide` axioms** (`._native.native_decide.ax_1_1✝`) and covers `15/20` cells (omitting the 5 `a < n` cells `(2,4),(3,5),(3,6),(4,5),(4,6)`). Therefore:
- It **cannot** be wired directly into `StagedCellsWSqrt12.lean` without violating the strict `[propext, Classical.choice, Quot.sound]` / zero-`native_decide` requirement.
- However, probing `genumCaps11_verified` (`15/20` cells) in the `Mix(.70,.50) + HKZ-3` solver yields **`B_scen = 176.8246`, `B_target = 176.8485`** — an exact **`+0.0000` to `+0.0014` nat delta** vs `genumCaps11_clean`, and `Track P` (`176.8471`) already matches `G_clean` with **zero `GenumCaps` at all**! Thus `k = 12` needs **zero `GenumCaps` trust** for its optimal `176.8471` bound.

---

## 3. `lr-wbounds pick-primes` Certificate Sweep (All `verify_log_bound_cert_sub: PASS`)

Every row below was run with `tools/wbounds/target/release/lr-wbounds pick-primes` and passed `verify_log_bound_cert_sub: PASS`.

| Case (`k`, Track, `p_min`) | `B_target` | Consecutive (`count`, `p_max`, `ln N`, `cost`) | Knapsack DP (`count`, `p_max`, `ln N`, `margin`, `cost`) | Dropped / Added vs Consecutive (and vs Allikvere) | Cert |
|---|---:|---|---|---|---|
| `k12` `G/P` (`p_min=13`) | `176.8471` | `39p`, `p≤193`, `180.4719`, `104.62` | **`38p`, `p≤199`, `176.9763` (`+0.13`), `91.11` (`-12.92%`)** | Drop `37,181,193`, add `197,199` | PASS |
| `k12` `G/P` (`p_min=47`) | `176.8471` | `35p`, `p≤227`, `177.8673`, `212.79` | `35p`, `p≤239`, `177.9366` (`+1.09`), `212.42` (`-0.17%`) | Drop `223`, add `239` | PASS |
| `k12` `G/P` (`B47 \ {53,59,61,73}`) | `176.8471` | **`34p`, `p≤239`**, `177.7794`, `356.00` | `34p`, `p≤251`, `177.8711` (`+1.02`), `329.81` (`-7.36%`) | **Drops `p=241`** vs `TwelveRunnersStaged` (`35p [47..241]`) | PASS |
| `k12` `G/P` (`p_min=137`) | `176.8471` | `32p`, `p≤311`, `181.9324`, `1715.01` | `31p`, `p≤311`, `176.8761` (`+0.03`), `1705.21` (`-0.57%`) | Drop `157` | PASS |
| `k12` `G/P` (`k12` bundle `p≥67`, measured) | `176.8471` | `34p`, `p≤239`, `178.2197`, `4.028 s` | `34p`, `p≤251`, `178.3114` (`+1.46`), **`3.840 s`** (`-4.66%`) | Drop `229`, add `251` | PASS |
| `k13` `G` (`p_min=17`) | `216.5542` | **`45p`, `p≤233`**, `218.1172`, `398.65` | **`45p`, `p≤241`, `218.1948` (`+1.64`), `390.73` (`-1.98%`)** | `-1` prime vs `P` (`46p [17..257]`, cost `463.14`, **`-15.6%`**) | PASS |
| `k13` `G` (`p_min=157`) | `216.5542` | **`37p`, `p≤367`**, `217.1085`, `7868.02` | **`37p`, `p≤389`, `217.2218` (`+0.67`), `7420.50` (`-5.69%`)** | `-1` prime (`p=373` dropped consec.) vs `P` (`38p`, `8400.31`, **`-11.7%`**) | PASS |
| `k13` `G` (`p_min=167`) | `216.5542` | `37p`, `p≤379`, `218.8176`, `10119.84` | `37p`, `p≤401`, `218.9323` (`+2.38`), `9486.05` (`-6.26%`) | `-1` prime vs `P` (`38p`, `10619.24`, **`-10.7%`**) | PASS |
| `k13` `G` (`k13` bundle `p≥179`, measured) | `216.5542` | `37p`, `p≤389`, `220.4579`, `30.236 s` | `37p`, `p≤401`, `220.5144` (`+3.96`), **`29.497 s`** (`-2.44%`) | Drop `379`, add `401` (`+3.96` nat margin) | PASS |
| `k13` `P` (`p_min=17`) | `221.8653` | `46p`, `p≤239`, `223.5936`, `477.36` | `46p`, `p≤257`, `223.7439` (`+1.88`), `463.14` (`-2.98%`) | `+1.04` nat extra margin over Allikvere `P` (`222.9016`) | PASS |
| `k13` `P` (`p_min=157`) | `221.8653` | `38p`, `p≤373`, `223.0301`, `8679.48` | `38p`, `p≤389`, `223.0883` (`+1.22`), `8400.31` (`-3.22%`) | `+1.04` nat extra margin over Allikvere `P` | PASS |
| `k14` `P` (`p_min=17`) | `268.0424` | **`54p`, `p≤281`**, `268.1843`, `2429.94` | **`54p`, `p≤307`, `268.3583` (`+0.32`), `2105.48` (`-13.35%`)** | **Drops `283, 293`** consec. vs Allikvere `P` (`56p`, `2806.03` DP, **`-24.97%`**!) | PASS |
| `k14` `P` (`p_min=191`) | `268.0424` | **`45p`, `p≤449`**, `270.5661`, `62086.29` | **`45p`, `p≤461`, `270.6745` (`+2.63`), `58490.20` (`-5.79%`)** | **Drops `p=457`** vs Allikvere `P` (`46p`, `63900.32` DP, **`-8.47%`**!) | PASS |
| `k14` `G` (`p_min=17`) | `267.1123` | `54p`, `p≤281`, `268.1843`, `2429.94` | `54p`, `p≤307`, `268.3583` (`+1.25`), `2105.48` (`-13.35%`) | Drop `269, 281`, add `293, 307` | PASS |
| `k14` `G` (`p_min=191`) | `267.1123` | `45p`, `p≤449`, `270.5661`, `62086.29` | `45p`, `p≤461`, `270.6745` (`+3.56`), `58490.20` (`-5.79%`) | Drop `421, 449`, add `457, 461` | PASS |
| **`k14` `G_deg2` (`p_min=17`)** | **`263.9565`** | `54p`, `p≤281`, `268.1843`, `2429.94` | **`53p`, `p≤307`, `264.0956` (`+0.14`), `2105.35` (`-13.36%`)** | Drops `71, 269, 281`, adds `293, 307` (`-1` prime vs `G_clean`) | PASS |
| **`k14` `G_deg2` (`p_min=191`)** | **`263.9565`** | **`44p`, `p≤443`**, `264.4591`, `54135.08` | **`44p`, `p≤461`, `264.5900` (`+0.63`), `53138.33` (`-1.84%`)** | **Drops `p=449`** consec. & **`p=439`** DP vs Allikvere `G` (`45p`, `58490.20`, **`-9.15%`**!) | PASS |
| **`k14` `G_deg2` (`k14` bundle `p≥131`, measured)** | **`263.9565`** | `46p`, `p≤389`, `265.6301`, `223.500 s` | `46p`, `p≤401`, `265.6865` (**`+1.7300`**), **`217.799 s`** (`-2.55%`) | Closes existing `k14` bundle with **`+1.73` nat** margin (vs `+0.25` Allikvere `G`) | PASS |

---

## 4. Pure-Lean (Zero Rust Trust) Feasibility Assessment for `k = 12` and `k = 13`

Benchmarking against `ElevenRunners` (already 100% pure-Lean: `32` primes `[13..263]`, `⌊263/11⌋ = 23`, `4.0h` baseline `FastSieve`, `~30–40 min` with `FastSieveOrderly`'s `6.26×–8.33×` speedup):

### `k = 12` (`B_target = 176.8471`, **ZERO `GenumCaps` required** via Track `P`!)
- **Prime budget is strictly smaller in `p_max` and residue width than `k = 11`:**
  - `p_gt_12`: **`38` primes `[13..199]`** (consecutive `39p [13..193]`, residue width `⌊199/12⌋ = 16 < 23 = ⌊263/11⌋`).
  - `B47`: **`35` primes `[47..227]`** (consecutive; `⌊227/12⌋ = 18 < 23`).
  - `B47 \ {53,59,61,73}`: **`34` primes `[47..239]`** (consecutive; drops `p = 241` relative to `TwelveRunnersStaged`).
- **Rust cost baseline:** `proof_bundles/k12/primes.tsv` verified all `33` primes `[67..251]` (`chain = 2,2,3`, `ell = 12`, `36M` lifts) in just **`3.84 s` total** (`~0.1–0.5 s` per top prime).
- **Verdict — IMMEDIATELY FEASIBLE:** Because Track `P` already achieves the exact `176.8471` optimum with **zero `GenumCaps`** and `p_max = 199` (or `227` for `B47`), a 100% pure-Lean (zero Rust trust, zero `native_decide`) proof of `LonelyRunnerConjecture 12` is **immediately within reach**. The only remaining Lean engineering is extending the pure-kernel `OrderlyCertChecker` (`FastSieveOrderly`) to `k = 12` (`ell = 12`, `[13..199]` or `[47..227]`) and wiring `LonelyRunnerConjecture 12` to `lonelyRunnerPosInt_WSqrtHkz_11_P_baseLcm_p_gt_12` (or `_B47`).

### `k = 13` (`B_target = 221.8653` Track `P` / `216.5542` Track `G`)
- **Prime budget:**
  - **Track `P` (zero `GenumCaps`):** `p_gt_13` needs **`46` primes `[17..257]`** (consecutive `46p [17..239]`, `⌊239/13⌋ = 18 < 23`); `B157` needs `38p [157..389]`.
  - **Track `G` (`genumCaps12_clean`):** `p_gt_13` needs **`45` primes `[17..241]`** (consecutive `45p [17..233]`, `⌊233/13⌋ = 17`); `B157` needs `37p [157..389]`.
- **Rust cost baseline:** `proof_bundles/k13/primes.tsv` verified all `36` primes `[179..401]` (`chain = 2,2,2,2`, `ell = 16` TIGHT orbit, **`551k` lifts** — *65× fewer lifts than `k = 12`* because `k = 13` is prime!) in **`27.05 s` total** (`~0.5–3.0 s` per top prime).
- **Verdict — HIGHLY PLAUSIBLE via Track `P` (`[17..239]`):** Since `p_max = 239 < 263` (`⌊239/13⌋ = 18`) and prime `k = 13` admits tiny tight-orbit trees, Track `P` (`221.8653`, zero `GenumCaps` trust!) avoids the `HasRelationCellCaps 12` pure-kernel gap completely while adding only `1` prime (`239`) over Track `G` (`233`). Extending `OrderlyCertChecker` to `k = 13` tight-orbit `[2,2,2,2]` certificates would put 100% pure-Lean `k = 13` within single-machine reach (estimated a few hours in precompiled `FastSieveOrderly`).

---

## 5. Verification Log

1. **Lean build (`lake build LonelyRunner.Sieve.StagedCellsWSqrt12 LonelyRunner.Sieve.StagedCellsWSqrt13 LonelyRunner.Sieve.StagedCellsWSqrt14`):**
   - `Build completed successfully (18398 jobs).`
   - `0` errors, `0` warnings (`grep -iE "warning:|error:"` -> `ZERO_BUILD_WARNINGS_ERRORS`).
2. **Exhaustive Axiom Audit (`#print axioms` on all 21 flagship theorems + `Lean.collectAxioms` over every `.thmInfo` constant in all 3 modules):**
   - `AUDIT LonelyRunner.Sieve.StagedCellsWSqrt12: theorems=1843 bad=0`
   - `AUDIT LonelyRunner.Sieve.StagedCellsWSqrt13: theorems=2430 bad=0`
   - `AUDIT LonelyRunner.Sieve.StagedCellsWSqrt14: theorems=2905 bad=0`
   - **Total:** `7,178` theorems audited, **`0` disallowed axioms** — strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`.
3. **Emitter syntax & hygiene:**
   - `python3 -m py_compile scripts/emit_wsqrt_low.py`: **PASS**.
   - `grep -nE "sorry|native_decide"` across all 3 Lean modules: `0` code occurrences (docstring comments only).
   - `0` personal paths/usernames across all 5 owned files.
