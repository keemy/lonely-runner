# Campaign A Wave 15 Back-Port (`k = 12..17`, `n = 11..16`): Universal `CubeSharpCore` + `RelationCapsSpecCone` + `Vor2D` Pure-Kernel Certificates

**Workstream:** `w15-backport-k12-17` (Campaign A Wave 15)  
**Scope note:** Track `G` (`GenumCapsDeg2Low` + `RelationCapsSpecCone`) applies strictly to **`k ≥ 13`** (`n = 12..16`). For **`k = 12`** (`n = 11`), the standard zero-`GenumCaps` **Track `P`** (`baseLcm = 27,720`) achieves the exact same optimal bound (`175.7721`) with zero `HasRelationCellCaps` dependency.

---

## 1. Executive Summary

We back-ported all universal zero-enumeration analytic breakthroughs from Wave 12–14 (`LonelyRunner/Sieve/CubeSharpCore.lean` `0516e59` + `LonelyRunner/Sieve/RelationCapsSpecCone.lean` `1ba51d6`) down to **`k = 12, 13, 14, 15, 16, 17`** (`n = 11..16`) with 100% pure-kernel Lean `v4.37.0-rc1` certificates:

1. **Stacked Analytic Levers (`CubeSharpCore.lean`):**
   - **`Mix(.60, 1/3)` cube-root speed-weight metric:** $q_{\mathrm{cube}}(u) = 1 + \frac{2}{3} u^{1/3}$, $Q_{\max} = 5/3$, $w_{\max} = 3/5$, universal $M_n = 531441 (n - 6)^{n - 6} / n^n$.
   - **`Voronoi2DPooling` (`ρ = 1` PAV):** Exact $L^L$ for $1 \le L \le 8$ + `HKZ-3` for $9 \le L \le 16$ via denominator-free `checkCellRowVor2D` and 7-candidate $\rho$-swept PAV lower envelope.
   - **Lever 2A — Exact 1-Variable Calculus `H_W`:** `CubeCalcPosCert` / `CubeCalcNegCert` (`checkCubeBotCalculusPos` / `checkCubeBotCalculusNeg`, `direct_W_cube_{pos,neg}_of_calc`, `schur_W_jensen_cube_{pos,neg}_of_calc`), eliminating $g = 40$ piecewise grid slack while shrinking each base proof from 40 grid points to 1 tuple.
   - **Lever 2B — Sharp `R++` $k = n$ Concavity Fix:** `phiUpNWCubeQ` + `rppPassTableFastWCubeSharpQ_sound` (`RppAllOKWCubeSharpQ`).
   - **Lever 2C/D — High-Resolution Grid:** $M = 2048$, $Q = 1024$, adaptive $1/80$ $W$-slices across $[1.05, 1.85]$ with greedy interval coarsening (`40..47` intervals per module).
   - **Lever 5C — `W`-Coupled `PddWaste` / `Dmax`:** `rankPrefPowN_W`, `checkDmaxWitnessCellRowCubeSharpQ`, `checkPddWitnessRowCubeSharpQ`.
2. **Stacked Algebraic & Enumerated Caps:**
   - **`k = 12` (`n = 11`, Track `P`):** Zero `GenumCaps`, standard `baseLcm = 27,720`, multi-rank $r = 2..7$.
   - **`k = 13..17` (`n = 12..16`, Track `G`):** Pointwise $\min$ of Theorem 3C spectral-cone `RelationCapsSpecCone.scCapCone{12..16}` (audited via `scCapCone{12..16}_audit` `decide +kernel`) and `GenumCapsDeg2Low.genumCaps{12..16}_deg2` (audited via per-cell `rfl` `capAudit_*`), plus pure-Euclidean `RelationRankTierB` rank-4 clearance splits ($w = 1/2 \le 3/5 = 1/Q_{\max}$) for `k = 16, 17` (`n = 15, 16`).

### Headline Gains vs `StagedCellsWSqrt{12..17}.lean`
- **All 6 dimensions drop by `-1.0750` to `-3.2343` nats** (`-1.08 / -1.20 / -1.40 / -1.54 / -3.23 / -1.97` nats vs the tightest `WSqrt{12..17}` `G_deg2`/`P` baseline — and up to **`-6.79` nats** vs `WSqrt15` `G_clean`!):
  - **`k = 12` (`n = 11`, Track `P`, zero `GenumCaps`):** `176.8471 → 175.7721` (**`-1.0750` nats**); `B137` consecutive drops `-1` prime (`32p → 31p`, `p_max: 311 → 307`, `-10.07%` DP model cost).
  - **`k = 13` (`n = 12`, Track `G`):** `216.5542 → 215.3517` (**`-1.2025` nats**); `p_gt_13` DP drops `-1` prime (`45p → 44p`).
  - **`k = 14` (`n = 13`, Track `G`):** `263.9565 → 262.5577` (**`-1.3988` nats** vs `G_deg2`, **`-4.5546` nats** vs `G_clean`); `p_gt_14` DP drops `p_max: 307 → 293` (`-12.66%` model cost).
  - **`k = 15` (`n = 14`, Track `G`):** `312.8515 → 311.3149` (**`-1.5366` nats** vs `G_deg2`, **`-6.7885` nats** vs `G_clean`); `p_gt_15` (`62p → 61p`) and `B211` (`52p → 51p`, `-7.81%` model cost) both save `-1` prime.
  - **`k = 16` (`n = 15`, Track `G`):** `370.8866 → 367.6523` (**`-3.2343` nats** vs `G_deg2`, **`-4.1545` nats** vs `G_clean`); ALL THREE `baseLcm` consecutive variants drop `-1` prime (`p_gt_16: 72p → 71p, p_max 397 → 389`; `p_ge_181: 62p → 61p, p_max 563 → 557`; `p_ge_191: 62p → 61p, p_max 569 → 563`), DP `p_max` drops `431 → 397` (`p_gt_16`, `-13.78%` cost) and `607 → 571` (`p_ge_191`), and **existing `k16_g_v2` bundle reuse drops the single heaviest prime `p = 547` (`1,445.5s` = `24.1 min` 1-PC / `8.0 min` 3-PC, `-8.85%`, `1.097×` repro speedup) with ZERO new primes**!
  - **`k = 17` (`n = 16`, Track `G`):** `435.2187 → 433.2450` (**`-1.9737` nats**); `p_gt_17` consecutive drops `-1` prime (`82p → 81p`, `p_max: 461 → 457`, `-11.86%` DP model cost); existing `k17_g_v2 + pp289` bundle drops `p = 661` (`15,982.7s` = `4.44h` 1-PC / `1.48h` 3-PC, `-8.50%`, `1.093×`) with `+2.42` nats extra headroom — and even **without `pp_gate = 289`**, `k17_g_v2` drops `p = 409` (`1,222.8s` 1-PC / `6.8 min` 3-PC)!

---

## 2. Old (`WSqrt{12..17}`) vs New (`W15Sharp{12..17}`) Bound Table (`baseLcm`, Stage-2-CLOSED)

| `k` (`n`) | Track & Caps (`D = baseLcm`) | Old `WSqrt` `B_scen` | Old `WSqrt` `B_target` | **New `W15Sharp` `B_scen`** | **New `W15Sharp` `B_target`** | **`ΔB_scen`** | **`ΔB_target`** | Exact `B_scen` / `B_target` (`ℚ`) | Ints / Rows | Binding Cell |
|---:|---|---:|---:|---:|---:|---:|---:|---|---:|:---:|
| **`12` (`11`)** | **P** (0 `GenumCaps`, `D = 27,720`) | `176.8222` | `176.8471` | **`175.7509`** | **`175.7721`** | **`-1.0713`** | **`-1.0750`** | `50089/285` / `1757721/10000` | `40` / `1,520` | `(2, 4)` |
| **`13` (`12`)** | **G** (`scCapCone12` + `deg2`, `D = 360,360`) | `216.5291` | `216.5542` | **`215.3308`** | **`215.3517`** | **`-1.1983`** | **`-1.2025`** | `27993/130` / `2153517/10000` | `46` / `1,748` | `(3, 5)` |
| **`14` (`13`)** | **G** (`scCapCone13` + `deg2`, `D = 360,360`) | `263.9237` *(deg2)* | `263.9565` *(deg2)* | **`262.5353`** | **`262.5577`** | **`-1.3884`** | **`-1.3988`** *(vs clean: `-4.5546`)* | `44631/170` / `2625577/10000` | `45` / `1,755` | `(3, 5)` |
| **`15` (`14`)** | **G** (`scCapCone14` + `deg2`, `D = 360,360`) | `312.8235` *(deg2)* | `312.8515` *(deg2)* | **`311.2945`** | **`311.3149`** | **`-1.5290`** | **`-1.5366`** *(vs clean: `-6.7885`)* | `45449/146` / `3113149/10000` | `47` / `2,068` | `(4, 6)` |
| **`16` (`15`)** | **G** (`scCapCone15` + `deg2` + TierB, `D = 720,720`) | `370.8468` *(deg2)* | `370.8866` *(deg2)* | **`367.6304`** | **`367.6523`** | **`-3.2164`** | **`-3.2343`** *(vs clean: `-4.1545`)* | `16911/46` / `3676523/10000` | `47` / `2,256` | `(4, 8)` |
| **`17` (`16`)** | **G** (`scCapCone16` + `deg2` + TierB, `D = 12,252,240`) | `435.1919` | `435.2187` | **`433.2237`** | **`433.2450`** | **`-1.9682`** | **`-1.9737`** | `32925/76` / `86649/200` | `47` / `2,162` | `(4, 6)` |

*Note on `k = 16` (`n = 15`) `-3.2343` nat breakthrough:* Stacking `Mix(.60, 1/3)` + `Vor2D` + `CubeSharpCore` (`M = 2048, Q = 1024`, exact calculus `H_W`, sharp $k = n$ `R++`) with `scCapCone15` (`(4, 8): 525 → 360`, `(4, 9): 675 → 360`, etc.) and pure-Euclidean `RelationRankTierB` (`w = 1/2 ≤ 3/5`) shifts the binding cell from `(4, 6)` `ex1` to `(4, 8)` and delivers a super-additive `-3.2343` nat drop over `StagedCellsWSqrt16` `G_deg2`!

---

## 3. Exact `lr-wbounds pick-primes` Savings (`baseLcm` Model Cost & Measured 3-PC Repro ETA)

### 3.1 Model-Cost `pick-primes` Across All 17 `baseLcm` Endpoints (All `verify_log_bound_cert_sub: PASS`)

| `k` (`Track`) | Endpoint (`p_min`) | `WSqrt` Consec (`#`, `p_max`) | **`W15Sharp` Consec (`#`, `p_max`)** | `WSqrt` DP (`#`, `p_max`, cost) | **`W15Sharp` DP (`#`, `p_max`, cost)** | **DP Cost `Δ%`** | `W15Sharp` Margin | Key Impact |
|---:|---|---:|---:|---:|---:|---:|---:|:---|
| `12` (`P`) | `p_gt_12` (`13`) | `39p`, `193` | `39p`, `193` | `38p`, `199`, `91.1` | **`38p`, `199`, `89.6`** | **`-1.69%`** | `+0.12` | Drops `109` (`1 mod 12`) instead of `37` |
| `12` (`P`) | `B47` (`47`) | `35p`, `227` | `35p`, `227` | `35p`, `239`, `212.4` | `35p`, `239`, `212.4` | `0.00%` | `+2.16` | `+1.08` nats extra headroom |
| `12` (`P`) | `B137` (`137`) | `32p`, `311` | **`31p`, `307`** | `31p`, `311`, `1,705.2` | **`31p`, `311`, `1,533.5`** | **`-10.07%`** | `+0.43` | **Consec `-1` prime (`p_max 311 → 307`)** |
| `13` (`G`) | `p_gt_13` (`17`) | `45p`, `233` | `45p`, `233` | `45p`, `241`, `390.7` | **`44p`, `241`, `390.7`** | `0.00%` | `+0.01` | **DP `-1` prime (`45p → 44p`)** |
| `13` (`G`) | `B157` (`157`) | `37p`, `367` | `37p`, `367` | `37p`, `389`, `7,420.5` | `37p`, `389`, `7,420.5` | `0.00%` | `+1.87` | `+1.20` nats extra headroom |
| `13` (`G`) | `B167` (`167`) | `37p`, `379` | `37p`, `379` | `37p`, `401`, `9,486.0` | `37p`, `401`, `9,486.0` | `0.00%` | `+3.58` | `+1.20` nats extra headroom |
| `14` (`G`) | `p_gt_14` (`17`) | `54p`, `281` | `54p`, `281` | `53p`, `307`, `2,105.4` | **`53p`, `293`, `1,838.8`** | **`-12.66%`** | `+0.07` | **DP `p_max 307 → 293` (`-14`)** |
| `14` (`G`) | `B191` (`191`) | `44p`, `443` | `44p`, `443` | `44p`, `461`, `53,138.3` | `44p`, `461`, `53,138.3` | `0.00%` | `+2.03` | `+1.40` nats extra headroom |
| `15` (`G`) | `p_gt_15` (`17`) | `62p`, `337` | `62p`, `337` | `62p`, `359`, `9,924.2` | **`61p`, `359`, `9,924.2`** | `0.00%` | `+0.04` | **DP `-1` prime (`62p → 61p`)** |
| `15` (`G`) | `p_ge_191` (`191`) | `52p`, `491` | `52p`, `491` | `52p`, `509`, `190,384.1` | `52p`, `509`, `190,384.1` | `0.00%` | `+2.44` | `+1.54` nats extra headroom |
| `15` (`G`) | `B211` (`211`) | `52p`, `521` | `52p`, `521` | `52p`, `523`, `274,570.4` | **`51p`, `523`, `253,113.0`** | **`-7.81%`** | `+0.01` | **DP `-1` prime (`52p → 51p`)** |
| `16` (`G`) | `p_gt_16` (`17`) | `72p`, `397` | **`71p`, `389`** | `71p`, `431`, `59,170.6` | **`71p`, `397`, `51,018.4`** | **`-13.78%`** | `+0.30` | **Consec `-1` prime (`p_max 397→389`); DP `p_max 431→397` (`-34`)** |
| `16` (`G`) | `p_ge_181` (`181`) | `62p`, `563` | **`61p`, `557`** | `62p`, `571`, `940,620.3` | **`61p`, `571`, `838,662.7`** | **`-10.84%`** | `+2.05` | **BOTH Consec & DP `-1` prime (`62p → 61p`)** |
| `16` (`G`) | `p_ge_191` (`191`) | `62p`, `569` | **`61p`, `563`** | `61p`, `607`, `956,912.5` | **`61p`, `571`, `940,591.5`** | **`-1.71%`** | `+3.19` | **Consec `-1` prime; DP `p_max 607 → 571` (`-36`)** |
| `17` (`G`) | `p_gt_17` (`19`) | `82p`, `461` | **`81p`, `457`** | `81p`, `491`, `411,755.5` | **`81p`, `491`, `362,941.4`** | **`-11.86%`** | `+1.40` | **Consec `-1` prime (`p_max 461 → 457`)** |
| `17` (`G`) | `p_ge_211` (`211`) | `70p`, `641` | `70p`, `641` | `70p`, `661`, `6,637,115.8` | `70p`, `661`, `6,637,115.8` | `0.00%` | `+2.58` | `+1.97` nats extra headroom |
| `17` (`G`) | `p_ge_257` (`257`) | `69p`, `677` | `69p`, `677` | `69p`, `691`, `11,610,848.0` | `69p`, `691`, `11,610,848.0` | `0.00%` | `+4.43` | `+1.97` nats extra headroom |

### 3.2 Measured `proof_bundles/k{12..17}/primes.tsv` Repro & 3-PC Fleet ETA Impact

Measured directly against the archived `wall_s` columns in `proof_bundles/k{12..17}/primes.tsv` (1-PC sum and 3-PC parallel fleet ETA $\approx \text{wall\_s} / 3$, all `lr-wbounds pick-primes --costs` runs `verify_log_bound_cert_sub: PASS`):

| `k` | Archived Bundle (`primes.tsv`, 1-PC / 3-PC) | `WSqrt` Reuse-Only (0 new) | **`W15Sharp` Reuse-Only (0 new)** | **3-PC ETA Impact (Reuse-Only)** | `W15Sharp` Full `pick-primes` (`--costs`) |
|---:|---|---:|---:|:---|---:|
| **`12`** | `34p`, `13.7s` / `4.6s` (`ln N = 177.871`) | `34p`, `13.7s` (`+1.02` mgn) | `34p`, `13.7s` (`+2.10` mgn) | `+1.08` nats extra margin (zero `GenumCaps`) | `34p`, **`3.1s`** (1-PC) / `1.0s` (3-PC) (drop `229`, add `239`) |
| **`13`** | `37p`, `20.4s` / `6.8s` (`ln N = 217.222`) | `37p`, `20.4s` (`+0.67` mgn) | `37p`, `20.4s` (`+1.87` mgn) | `+1.20` nats extra margin | `37p`, `20.4s` (`+1.87` mgn) |
| **`14`** | `46p`, `202.0s` / `67.3s` (`ln N = 265.687`) | `46p`, `202.0s` (`+1.73` mgn) | `46p`, `202.0s` (`+3.13` mgn) | `+1.40` nats extra margin | `46p`, `202.0s` (`+3.13` mgn) |
| **`15`** | `52p`, `1,478.4s` / `492.8s` (`ln N = 314.412`) | `52p`, `1,478.4s` (`+1.56` mgn) | `52p`, `1,478.4s` (`+3.10` mgn) | `+1.54` nats extra margin | `52p`, **`1,365.3s`** / `455.1s` (drop `467`, add `509`, `-7.65%`) |
| **`16`** | `62p`, `16,342.7s` / `5,447.6s` (`1.51h`, `ln N = 377.151`) | `61p`, `15,538.7s` (drop `193`, `-804.1s`) | **`61p`, `14,897.2s` / `4,965.7s` (`1.38h`)** (drop **`547`**, `+3.19` mgn!) | **Saves `1,445.5s` 1-PC / `8.0 min` 3-PC (`-8.85%`, `1.097×`) vs bundle; `-641.4s` 1-PC / `-3.6 min` 3-PC vs `WSqrt16`!** | **`61p`, `14,897.2s`** (exact reuse-only already achieves full-DP optimum!) |
| **`17`** (`+pp289`) | `71p`, `187,987.5s` / `62,662.5s` (`17.41h`, `ln N = 442.155`) | `70p`, `172,004.8s` (drop `661`, `+0.44` mgn) | **`70p`, `172,004.8s` / `57,334.9s` (`15.93h`)** (drop **`661`**, `+2.42` mgn) | **Saves `15,982.7s` (`4.44h`) 1-PC / `1.48h` 3-PC (`-8.50%`, `1.093×`) vs bundle** | `70p`, `172,004.1s` / `57,334.7s` (`+2.42` mgn) |
| **`17`** *(no `pp289`)* | `71p`, `187,987.5s` / `62,662.5s` (`17.41h`, `ln N = 439.322`) | `70p`, `187,986.8s` (drop `31`, `-0.7s`) | **`70p`, `186,764.7s` / `62,254.9s`** (drop **`409`**, `+0.06` mgn) | **Saves `1,222.8s` (`20.4 min`) 1-PC / `6.8 min` 3-PC with ZERO `pp_gate = 289`!** | — |

---

## 4. Owned Deliverables, Build & Exhaustive Axiom Audit (`v4.37.0-rc1`)

### 4.1 Owned Files (8)
- [`scripts/emit_w15_sharp_k12_17.py`](../scripts/emit_w15_sharp_k12_17.py) — deterministic Python 3.9+ emitter (patches only a scratch copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`, leaving `tools/wbounds/` untouched); `python3 -m py_compile` **PASS**.
- [`LonelyRunner/Sieve/StagedCellsW15Sharp12.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp12.lean) — `9,466` lines, `2,674` theorems, `3` Track `P` (`baseLcm`, zero `GenumCaps`) endpoints (`p_gt_12`, `B47`, `B137`).
- [`LonelyRunner/Sieve/StagedCellsW15Sharp13.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp13.lean) — `10,879` lines, `3,084` theorems, `3` Track `G` (`baseLcm`) endpoints (`p_gt_13`, `B157`, `B167`).
- [`LonelyRunner/Sieve/StagedCellsW15Sharp14.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp14.lean) — `11,167` lines, `3,106` theorems, `2` Track `G` (`baseLcm`) endpoints (`p_gt_14`, `B191`).
- [`LonelyRunner/Sieve/StagedCellsW15Sharp15.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp15.lean) — `11,910` lines, `3,242` theorems, `3` Track `G` (`baseLcm`) endpoints (`p_gt_15`, `p_ge_191`, `B211`).
- [`LonelyRunner/Sieve/StagedCellsW15Sharp16.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp16.lean) — `12,619` lines, `3,334` theorems, `3` Track `G` (`baseLcm`) endpoints (`p_gt_16`, `p_ge_181`, `p_ge_191`).
- [`LonelyRunner/Sieve/StagedCellsW15Sharp17.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp17.lean) — `13,055` lines, `3,437` theorems, `3` Track `G` (`baseLcm`) endpoints (`p_gt_17`, `p_ge_211`, `p_ge_257`).
- [`ideas/RESULTS_w15_backport_k12_17.md`](RESULTS_w15_backport_k12_17.md) — this report.

### 4.2 Lean 4 Build & Hygiene Verification
1. **Targeted Build (`v4.37.0-rc1`, `module` + `public import` + `@[expose] public section`):**
   ```
   lake build LonelyRunner.Sieve.StagedCellsW15Sharp12 \
     LonelyRunner.Sieve.StagedCellsW15Sharp13 \
     LonelyRunner.Sieve.StagedCellsW15Sharp14 \
     LonelyRunner.Sieve.StagedCellsW15Sharp15 \
     LonelyRunner.Sieve.StagedCellsW15Sharp16 \
     LonelyRunner.Sieve.StagedCellsW15Sharp17
   Build completed successfully (18404 jobs). [5m04s, 0 errors, 0 warnings]
   ```
2. **Hygiene Audit:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom` declarations across all 6 modules.
3. **`#print axioms` on All 17 Flagship Endpoint Theorems:**
   - `StagedCellsW15Sharp12`: `lonelyRunnerPosInt_W15Sharp_11_P_baseLcm_{p_gt_12, B47, B137}`
   - `StagedCellsW15Sharp13`: `lonelyRunnerPosInt_W15Sharp_12_G_sharp_baseLcm_{p_gt_13, B157, B167}`
   - `StagedCellsW15Sharp14`: `lonelyRunnerPosInt_W15Sharp_13_G_sharp_baseLcm_{p_gt_14, B191}`
   - `StagedCellsW15Sharp15`: `lonelyRunnerPosInt_W15Sharp_14_G_sharp_baseLcm_{p_gt_15, p_ge_191, B211}`
   - `StagedCellsW15Sharp16`: `lonelyRunnerPosInt_W15Sharp_15_G_sharp_baseLcm_{p_gt_16, p_ge_181, p_ge_191}`
   - `StagedCellsW15Sharp17`: `lonelyRunnerPosInt_W15Sharp_16_G_sharp_baseLcm_{p_gt_17, p_ge_211, p_ge_257}`
   - **Result:** All `17 / 17` strictly `[propext, Classical.choice, Quot.sound]`.
4. **Exhaustive `Lean.collectAxioms` Audit Across Every `.thmInfo` Constant in All 6 Modules (`18,877` theorems):**
   ```
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp12: theorems=2674 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp13: theorems=3084 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp14: theorems=3106 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp15: theorems=3242 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp16: theorems=3334 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp17: theorems=3437 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   ```
