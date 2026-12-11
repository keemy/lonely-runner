# Campaign A Wave 16 Final Pure-Kernel Certification (`k = 18, 19`, `n = 17, 18`): Full Stacked `CubeSharpCore` + `RelationCapsSpecConeV2` + `GenumCapsW15R6`

**Workstream:** `w16-cert-k18-k19` (Campaign A Wave 16)  
**Scope:** Strictly **Track `G`** (`baseLcm`, analytic `log B` ONLY — zero `+PP` / `+Cherry` bonus nats), 100% Stage-2 CLOSED, pure-kernel Lean `v4.37.0-rc1` verification (`module` + `public import` + `@[expose] public section`, zero `sorry`, zero `native_decide`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`).

---

## 1. Executive Summary

We stacked **all** Campaign A Wave 12–15 breakthroughs into two pure-kernel Lean 4 certification modules — [`LonelyRunner/Sieve/StagedCellsW15Sharp18.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp18.lean) (`k = 18`, `n = 17`) and [`LonelyRunner/Sieve/StagedCellsW15Sharp19.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp19.lean) (`k = 19`, `n = 18`) — emitted deterministically by [`scripts/emit_w15_sharp_k18_19.py`](../scripts/emit_w15_sharp_k18_19.py):

1. **Universal Analytic Core (`CubeSharpCore.lean`):**
   - `Mix(.60, 1/3)` cube-root speed-weight metric ($q_{\mathrm{cube}}(u) = 1 + \frac{2}{3} u^{1/3}$, $Q_{\max} = 5/3$, $w_{\max} = 3/5$, exact universal $M_n = 531441(n - 6)^{n-6}/n^n$; exact $M_{18} = 64/531441$).
   - `Voronoi2DPooling` ($\rho = 1$ PAV lower envelope swept across $\rho \in \{1.0, 0.98, 0.95, 0.90, 0.85, 0.793\}$ + raw; exact $L^L$ for $1 \le L \le 8$ and `HKZ-3` for $9 \le L \le 16$).
   - **Lever 2A:** Exact 1-variable calculus $H_W$ (`CubeCalcPosCert` / `CubeCalcNegCert`, `direct_W_cube_{pos,neg}_of_calc`, `schur_W_jensen_cube_{pos,neg}_of_calc`) on a dense 53-base rational dual table (zero $g = 40$ grid slack).
   - **Lever 2B:** Sharp `R++` $k = n$ concavity fix (`phiUpNWCubeQ`, `rppPassTableFastWCubeSharpQ_sound`) at $M = 2048, Q = 1024$.
   - **Lever 2C/D:** Adaptive $1/80$ $W$-slices across $[1.05, 1.85]$ + $1/160$ peak refinement across $[1.20, 1.65]$ with greedy interval coarsening (`67` intervals for `k = 18`, `82` intervals for `k = 19`).
   - **Lever 5C:** $W$-coupled `PddWaste` / `Dmax` Stage-2 closure (`rankPrefPowN_W`, `checkDmaxWitnessCellRowCubeSharpQ`, `checkPddWitnessRowCubeSharpQ`).
2. **Stacked Algebraic + Enumerated Relation-Cell Caps (`r = 5..11` full rank coverage):**
   - Pointwise $\min$ of `RelationCapsSpecConeV2.scCapConeV2_{17,18}` (certified for all $4 \le r \le 11$ by `rankR_det_le_scCapConeV2_{17,18}`, directly bridged via `scCapConeV2_{17,18}_sound` and kernel-audited via `scCapConeV2_{17,18}_audit`) AND `GenumCapsW15R6.genumCaps{17,18}_w15` (`30` cells for `n = 17`, `35` cells for `n = 18`, every single cell audited by `rfl`).

### Headline Certified Breakthroughs (`7 / 7` Track `G` `baseLcm` Endpoints Drop `-1` Full Consecutive Prime!)
- **`k = 18` (`n = 17`, `D = 12,252,240`):**
  - **`B_scen = 496.7419`** (`15399/31`), **`B_target = 496.7581`** (`4967581/10000`).
  - **`-6.1401` nats** (`B_scen`) / **`-6.1558` nats** (`B_target`) post-Wave-12 (`StagedCellsWCubeVor2D18.lean`: `502.8820 / 502.9139`; `-6.10` nats vs W12 analytic `502.84`).
  - **All `4 / 4` Track `G` `baseLcm` endpoints (`p_gt_18`, `p_ge_163`, `p_ge_211`, `p_ge_257`) drop `-1` full prime on BOTH consecutive and Knapsack DP prime sets** (`-7.15%` to `-8.23%` DP model cost)!
- **`k = 19` (`n = 18`, `D = 232,792,560`):**
  - **`B_scen = 572.5019`** (`299991/524`), **`B_target = 572.5121`** (`5725121/10000`) — **strictly below the `572.5578` threshold (`-0.0457` nats margin)!**
  - **`-5.7904` nats** (`B_scen`) / **`-5.8104` nats** (`B_target`) vs Wave 12 `StagedCellsWCube19.lean` (`578.2923 / 578.3225`), **`-5.47` nats** vs Wave 12 `Mix(.60,1/3)+Vor2D` analytic baseline (`577.97`), and **`-5.1929` nats** vs `StagedCellsWSqrt19Deep.lean` (`577.7050`).
  - **`p_gt_19` crosses `572.5578` = `-1` full prime on `baseLcm`** (`103p → 102p` consecutive, `p_max: 607 → 601`; DP `103p → 102p`, `p_max: 619 → 607`, **`-10.56%`** DP model cost), and **all `3 / 3` endpoints (`p_gt_19`, `p_ge_211`, `p_ge_331`) drop `-1` full consecutive prime!**

---

## 2. Wave 12 vs Wave 16 Certified Analytic Bound Table (Track `G`, `baseLcm`, Stage-2-CLOSED)

| `k` (`n`) | `baseLcm` (`D`) | Wave 12 Baseline (`B_scen` / `B_target`) | **Wave 16 `W15Sharp` `B_scen`** | **Wave 16 `W15Sharp` `B_target`** | **Post-W12 `ΔB_scen`** | **Post-W12 `ΔB_target`** | Exact `B_scen` / `B_target` (`ℚ`) | Ints / Rows (`r = 5..11`) | Binding Cell |
|---:|---:|---|---:|---:|---:|---:|---|---:|:---:|
| **`18` (`17`)** | `12,252,240` | `StagedCellsWCubeVor2D18`: `502.8820` / `502.9139` *(W12 analytic `502.84`)* | **`496.7419`** | **`496.7581`** | **`-6.1401`** *(vs `502.84`: `-6.10`)* | **`-6.1558`** | `15399/31` / `4967581/10000` | `67` / `4,154` | `(5, 9)` (`1,021`) |
| **`19` (`18`)** | `232,792,560` | `StagedCellsWCube19`: `578.2923` / `578.3225` *(W12 Vor2D analytic `577.97`; `WSqrt19Deep`: `577.6651` / `577.7050`)* | **`572.5019`** | **`572.5121`** | **`-5.7904`** *(vs `577.97`: `-5.47`; vs `WSqrtDeep`: `-5.1632`)* | **`-5.8104`** *(vs `WSqrtDeep`: `-5.1929`)* | `299991/524` / `5725121/10000` | `82` / `5,576` | `(5, 10)` (`829`) |

*Note:* Every interval across both modules (`67` for `k = 18`, `82` for `k = 19`) is 100% Stage-2 CLOSED (`1,795` `Dmax` + `6,608` `Pdd` exact witnesses for `k = 18`; `1,884` `Dmax` + `10,300` `Pdd` exact witnesses for `k = 19`), covering all active ranks `r = 5..11` (all `r = 4` cells eliminated by `genumCaps{17,18}_w15` with `maxg = 0`).

---

## 3. Exact `lr-wbounds pick-primes` Track `G` Impact (`baseLcm`, All `verify_log_bound_cert_sub: PASS`)

All runs executed directly with `lr-wbounds pick-primes --k <k> --bound <B_target> --d <baseLcm> --p-min <p_min>` (Track `G` ONLY, `pp_mult = 1`, zero bonus nats):

| `k` (`D = baseLcm`) | Endpoint (`p_min`) | Wave 12 Consec (`#`, `p_max`) | **Wave 16 Consec (`#`, `p_max`)** | Wave 12 DP (`#`, `p_max`, model cost) | **Wave 16 DP (`#`, `p_max`, model cost)** | **DP Cost `Δ%`** | Wave 16 DP `ln N` (Margin) | Key Impact |
|---:|---|---:|---:|---:|---:|---:|---:|:---|
| `18` (`12,252,240`) | `p_gt_18` (`19`) | `93p`, `541` | **`92p`, `523`** | `92p`, `571`, `2,371,898.5` | **`91p`, `557`, `2,185,910.0`** | **`-7.84%`** | `496.7799` (`+0.0218`) | **BOTH Consec (`-18` `p_max`) & DP (`-14` `p_max`) drop `-1` prime!** |
| `18` (`12,252,240`) | `p_ge_163` (`163`) | `83p`, `659` | **`82p`, `653`** | `82p`, `683`, `20,091,650.7` | **`81p`, `683`, `18,655,261.8`** | **`-7.15%`** | `496.8605` (`+0.1024`) | **BOTH Consec (`83p → 82p`) & DP (`82p → 81p`) drop `-1` prime!** |
| `18` (`12,252,240`) | `p_ge_211` (`211`) | `81p`, `709` | **`80p`, `701`** | `81p`, `719`, `34,283,595.9` | **`80p`, `719`, `31,632,177.8`** | **`-7.73%`** | `500.8185` (`+4.0604`) | **BOTH Consec (`81p → 80p`) & DP (`81p → 80p`) drop `-1` prime!** |
| `18` (`12,252,240`) | `p_ge_257` (`257`) | `79p`, `751` | **`78p`, `743`** | `79p`, `773`, `57,368,477.5` | **`78p`, `773`, `52,646,182.3`** | **`-8.23%`** | `496.8228` (`+0.0647`) | **BOTH Consec (`79p → 78p`) & DP (`79p → 78p`) drop `-1` prime!** |
| `19` (`232,792,560`) | `p_gt_19` (`23`) | `103p`, `607` | **`102p`, `601`** | `103p`, `619`, `17,923,801.1` | **`102p`, `607`, `16,031,837.4`** | **`-10.56%`** | `572.5811` (`+0.0690`) | **Crosses `572.5578`: BOTH Consec (`103p → 102p`) & DP (`103p → 102p`, `p_max -12`) drop `-1` prime!** |
| `19` (`232,792,560`) | `p_ge_211` (`211`) | `92p`, `787` | **`91p`, `773`** | `92p`, `797`, `201,425,428.0` *(WSqrtDeep: `91p`, `201,424,474.3`)* | **`91p`, `797`, `182,996,189.7`** | **`-9.15%`** | `576.4940` (`+3.9819`) | **Consec drops `-1` prime (`p_max 787 → 773`); `-9.15%` DP cost vs both `WCube19` & `WSqrt19Deep`!** |
| `19` (`232,792,560`) | `p_ge_331` (`331`) | `88p`, `887` | **`87p`, `883`** | `88p`, `911`, `754,020,736.2` | **`87p`, `911`, `703,322,831.3`** | **`-6.72%`** | `572.8121` (`+0.3000`) | **BOTH Consec (`88p → 87p`) & DP (`88p → 87p`) drop `-1` prime!** |

---

## 4. Owned Deliverables & Pure-Kernel Verification Log (`v4.37.0-rc1`)

### 4.1 Strictly Owned Files (`4`)
- [`scripts/emit_w15_sharp_k18_19.py`](../scripts/emit_w15_sharp_k18_19.py) — deterministic Python 3.9+ emitter (patches only a temporary scratch copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`, leaving `tools/wbounds/` and all frozen files untouched); `python3 -m py_compile` **PASS**.
- [`LonelyRunner/Sieve/StagedCellsW15Sharp18.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp18.lean) — `23,085` lines, `6,179` theorems, `67` intervals, `4,154` Vor2D cell rows, `4` Track `G` (`baseLcm`) endpoints (`p_gt_18`, `p_ge_163`, `p_ge_211`, `p_ge_257`).
- [`LonelyRunner/Sieve/StagedCellsW15Sharp19.lean`](../LonelyRunner/Sieve/StagedCellsW15Sharp19.lean) — `29,505` lines, `7,681` theorems, `82` intervals, `5,576` Vor2D cell rows, `3` Track `G` (`baseLcm`) endpoints (`p_gt_19`, `p_ge_211`, `p_ge_331`).
- [`ideas/RESULTS_w16_cert_k18_19.md`](RESULTS_w16_cert_k18_19.md) — this report.

### 4.2 Exact Verification Transcript
1. **Python Syntax Check:**
   ```
   python3 -m py_compile scripts/emit_w15_sharp_k18_19.py
   # exit 0
   ```
2. **Targeted Pure-Kernel Lean 4 Build (`v4.37.0-rc1`, `module` + `public import` + `@[expose] public section`):**
   ```
   lake build LonelyRunner.Sieve.StagedCellsW15Sharp18 LonelyRunner.Sieve.StagedCellsW15Sharp19
   Build completed successfully (18402 jobs).  [16m07s, 0 errors, 0 warnings]
   ```
3. **Forbidden-Token Audit (`sorry`, `admit`, `native_decide`, `axiom` in code):** `0` hits across both Lean modules.
4. **`#print axioms` on All `7 / 7` Endpoint Theorems + `scCapConeV2_{17,18}` Soundness/Audits:**
   ```
   'LonelyRunner.StagedCellsW15Sharp18.lonelyRunnerPosInt_W15Sharp_17_G_sharp_baseLcm_p_gt_18' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp18.lonelyRunnerPosInt_W15Sharp_17_G_sharp_baseLcm_p_ge_163' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp18.lonelyRunnerPosInt_W15Sharp_17_G_sharp_baseLcm_p_ge_211' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp18.lonelyRunnerPosInt_W15Sharp_17_G_sharp_baseLcm_p_ge_257' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp18.scCapConeV2_17_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp18.scCapConeV2_17_audit' does not depend on any axioms
   'LonelyRunner.StagedCellsW15Sharp19.lonelyRunnerPosInt_W15Sharp_18_G_sharp_baseLcm_p_gt_19' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp19.lonelyRunnerPosInt_W15Sharp_18_G_sharp_baseLcm_p_ge_211' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp19.lonelyRunnerPosInt_W15Sharp_18_G_sharp_baseLcm_p_ge_331' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp19.scCapConeV2_18_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LonelyRunner.StagedCellsW15Sharp19.scCapConeV2_18_audit' does not depend on any axioms
   ```
5. **Exhaustive `Lean.collectAxioms` Audit Across Every `.thmInfo` Constant in Both Modules (`13,860` theorems total):**
   ```
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp18: theorems=6179 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   AUDIT LonelyRunner.Sieve.StagedCellsW15Sharp19: theorems=7681 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
   ```
6. **Repository Hygiene:** `0` frozen files edited, `0` unowned files edited, `0` personal Windows usernames anywhere.
