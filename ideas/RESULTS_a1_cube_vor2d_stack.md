# Campaign A1 Results: Universal Stacked `Mix(.60, 1/3)` + `2D-Block Voronoi` (`CubeVor2DBridge.lean` & `StagedCellsWCubeVor2D{18,20,21}.lean`)

**Scope note:** Track `G` (`RelationCapsDeg2` / `GenumCapsDeg2High`) bounds apply strictly to **`k ≥ 13`**. Here `k = 18, 20, 21` are **fully kernel-certified in Lean 4** (`StagedCellsWCubeVor2D{18,20,21}.lean`), and `k = 19` is exact-probed and ready to plug in `GenumCapsK19Deep` via `scripts/emit_cube_vor2d.py --caps-module ...` once landed.

---

## 1. Executive Summary

We construct the universal (`∀ n`) pure-kernel Lean 4 bridge **`LonelyRunner/Sieve/CubeVor2DBridge.lean`** stacking:
1. **`CubeRootMetricW.lean`** (`Mix(.60, 1/3)`: $q_{\text{cube}}(u) = 1 + \frac{2}{3} u^{1/3}$, $Q_{\max} = 5/3$, $w_{\max} = 3/5$, universal $M_n = 531441 (n - 6)^{n - 6} / n^n$, exact $t = u^{1/3}$ two-sided $\lambda \ge 0 / \lambda < 0$ `CubeGridPt` grids, pure-$\mathbb{N}$ `rppPassTableFastWCubeQ`, `checkWCoverCube`), and
2. **`Voronoi2DPooling.lean`** (`voronoi2d_nearest_plane`, exact $L^L$ for $1 \le L \le 8$ + `HKZ-3` for $9 \le L \le 16$, denominator-free `checkPoolVor2DNat` / `checkCellRowVor2D`, optimal $\rho = 1$ greatest-convex-minorant PAV lower envelope).

Using our generalized deterministic emitter **`scripts/emit_cube_vor2d.py`** (`1/40` fine $W$-grid on $[0.85, 2.60]$ with greedy coarsening, Stage-2 optimization directly against `vor2dCert16` + `PAV(1.0)`), we certify Track `G` `baseLcm` for **`k = 18, 20, 21`** — matching or exceeding every projected gain (`-0.67` on `k = 18`, `-1.25` on `k = 20`, **`-1.46` on `k = 21`**!):

| `k` (`n`) | Caps Table (`D = baseLcm`) | `WSqrt` Baseline `B_scen` / `B_target` | `WCube+HKZ3` `B_scen` / `B_target` | **`WCube+Vor2D` (`PAV 1.0`) `B_scen` / `B_target`** | **Gain vs `WSqrt` (`ΔB_scen` / `ΔB_target`)** | Binding Cell | Status |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`18` (`17`)** | `RelationCapsDeg2.genumCaps17_deg2` (`12,252,240`) | `503.5513` / `503.5910` (`StagedCellsWSqrt18Deg2`) | — | **`502.8820` / `502.9139`** (`89513/178`, `5029139/10000`; `32` ints, `1,312` rows) | **`-0.6693` / `-0.6771` nats** | `(5, 7)` (`531`) | **Kernel-verified (`StagedCellsWCubeVor2D18.lean`)** |
| `19` (`18`) | `GenumCapsDeg2High.genumCaps18_deg2` (`232,792,560`) | `578.9452` / `578.9772` (`StagedCellsWSqrt19Deg2`) | `578.2923` / `578.3225` (`StagedCellsWCube19`) | `578.0102` / `578.0386` (`56645/98`, `2890193/5000`; `35` ints, `1,540` rows) | `-0.9350` / `-0.9386` nats | `(6, 10)` (`28149`) | Exact Rust Stage-2 probe (ready for `GenumCapsK19Deep`) |
| **`20` (`19`)** | `GenumCapsDeg2High.genumCaps19_deg2` (`232,792,560`) | `665.0872` / `665.1135` (`StagedCellsWSqrt20`, `genumCaps19_ext`) | `664.4083` / `664.4402` (probe) | **`663.8365` / `663.8675`** (`69039/104`, `265547/400`; `34` ints, `1,632` rows) | **`-1.2507` / `-1.2460` nats** | `(6, 11)` (`31799`) | **Kernel-verified (`StagedCellsWCubeVor2D20.lean`)** |
| **`21` (`20`)** | `GenumCapsDeg2High.genumCaps20_deg2` (`232,792,560`) | `758.2810` / `758.3217` (`StagedCellsWSqrt21Deg2`) | `757.6497` / `757.6754` (probe) | **`756.8171` / `756.8490`** (`62059/82`, `756849/1000`; `32` ints, `1,664` rows) | **`-1.4639` / `-1.4727` nats** | `(6, 10)` (`21999`) | **Kernel-verified (`StagedCellsWCubeVor2D21.lean`)** |

**Super-additive stacking bonus:** Optimizing Stage-2 shift chains and greedy $W$-interval coarsening directly for `Mix(.60, 1/3) + Vor2D (PAV 1.0)` yields slightly MORE than the sum of independent gains (`k = 19`: `-0.9350` vs `-0.6529 - 0.2652 = -0.9181`; `k = 21`: `-1.4639` vs `-0.6313 - 0.8094 = -1.4407`).

---

## 2. Owned Deliverables & Architecture

1. **`LonelyRunner/Sieve/CubeVor2DBridge.lean`** (`440` lines, Lean `v4.37.0-rc1` `module` / `public import` / `@[expose] public section`):
   - `theorem_G_T1_vor2d_cube_of_gs`: instantiates `Voronoi2DPooling.theorem_G_T1_voronoi2d_of_gs` under `speedWeightCube` ($1 \le q_{\text{cube}}(u) \le 5/3 \le 2$).
   - `sectionBoundHoldsVor2D_of_projected_covol_directWCube`: universal (`∀ n, r, m`) bridge connecting `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`, `HKZ-3`, 2D-Voronoi prefix covering (`tVor j ≤ dpVorPrefix t j`), and `Mix(.60, 1/3)` `DirectW` into `Voronoi2DPooling.SectionBoundHoldsVor2D`.
   - `lonelyRunnerPosInt_of_wcube_vor2d_tables`: universal (`∀ n`) pure-kernel end-to-end `LonelyRunnerPosInt n (1 / (n + 1))` closure combining `checkWCoverCube`, `checkCellRowVor2D`, and `checkPrimeCert`.
2. **`scripts/emit_cube_vor2d.py`** (Python 3.9 clean):
   - Patches only a temporary scratch copy of `tools/wbounds/` (zero edits left in `tools/wbounds/`).
   - Combines `Mix60_33` exact $t = u^{1/3}$ grids & $t = m/M$ `R++` slices with denominator-free `vor2dCert16` (`L^L` for $1 \le L \le 8$, `hkz3CertNum16` for $9 \le L \le 16$) and $\rho$-swept PAV (`{1.0, 0.98, 0.95, 0.90, 0.85, 0.793}` + raw) directly inside the Stage-2 solver and certificate verifier.
   - Generalized for all `k = 12..21` (`n = 11..20`, wiring `GenumCapsDeg2Low`, `RelationCapsDeg2`, `GenumCapsDeg2High`) with `--caps-module` / `--caps-open` / `--caps-def` / `--caps-override` hooks for plugging in `GenumCapsK19Deep` with zero code edits.
3. **Pure-Kernel Certified Track `G` Modules:**
   - `LonelyRunner/Sieve/StagedCellsWCubeVor2D18.lean` (`9,826` lines): `sharpMCube_17 = 9 / 49102`, `30` cap audits, `10` grids, `32` `W`-intervals (`480` `R++` chunks, `128` Schur theorems, `1,312` `CellRowHkz3` rows verified by `checkCellRowVor2D`), bottleneck Stage-2 `Dmax`/`PddWaste` audits (`checkDmaxWitnessCellRowCubeQ`, `checkPddWitnessRowCubeQ`), `4` `LonelyRunnerPosInt 17` endpoints (`p_gt_18`, `p_ge_163`, `p_ge_211`, `p_ge_257`).
   - `LonelyRunner/Sieve/StagedCellsWCubeVor2D20.lean` (`11,382` lines): `sharpMCube_19`, `35` cap audits, `11` grids, `34` `W`-intervals (`578` `R++` chunks, `136` Schur theorems, `1,632` `CellRowHkz3` rows), bottleneck Stage-2 `Dmax`/`PddWaste` audits, `2` `LonelyRunnerPosInt 19` endpoints (`p_gt_20`, `p_ge_347`).
   - `LonelyRunner/Sieve/StagedCellsWCubeVor2D21.lean` (`12,330` lines): `sharpMCube_20`, `40` cap audits, `11` grids, `32` `W`-intervals (`576` `R++` chunks, `128` Schur theorems, `1,664` `CellRowHkz3` rows), bottleneck Stage-2 `Dmax`/`PddWaste` audits, `3` `LonelyRunnerPosInt 20` endpoints (`p_gt_21`, `p_ge_211`, `p_ge_401`).

---

## 3. Exact `lr-wbounds pick-primes` `p_max` & Sieve Cost Impact (`baseLcm`)

Evaluated directly with `lr-wbounds pick-primes --k <k> --bound <B_target> --d <baseLcm> --p-min <p_min>` (exact `verify_log_bound_cert_sub: PASS` on every row):

| `k` (`D`) | `p_min` | `WSqrt` Consecutive (`#`, `p_max`) | **`Cube+Vor2D` Consecutive (`#`, `p_max`)** | `WSqrt` Knapsack DP (`#`, `p_max`, cost) | **`Cube+Vor2D` Knapsack DP (`#`, `p_max`, cost)** | Exact Impact |
| :---: | :---: | :--- | :--- | :--- | :--- | :--- |
| `18` (`12252240`) | `19` | `93`, `p_max = 541` | `93`, `p_max = 541` (`+6.08` margin) | `92`, `p_max = 571`, `2.609M` | **`92`, `p_max = 571`, `2.372M`** | Drops `p = 487` (`1 mod 18`) instead of `239` (**`-9.10%` model cost**) |
| `18` (`12252240`) | `163` | `83`, `p_max = 659` | `83`, `p_max = 659` (`+5.57` margin) | `83`, `p_max = 683`, `20.094M` | **`82`, `p_max = 683`, `20.092M`** | **Saves `-1` full prime (`83 → 82`)** |
| `18` (`12252240`) | `211` | `81`, `p_max = 709` | `81`, `p_max = 709` (`+4.43` margin) | `81`, `p_max = 719`, `34.284M` | `81`, `p_max = 719`, `34.284M` | `+0.677` nats headroom (`+4.44` total margin) |
| `18` (`12252240`) | `257` | `80`, `p_max = 757` | **`79`, `p_max = 751`** (`+0.47` margin) | `79`, `p_max = 809`, `60.105M` | **`79`, `p_max = 773`, `57.368M`** | **Consec `-1` prime (`p_max 757 → 751`); DP `p_max 809 → 773` (`-36`), `-4.55%` cost** |
| `20` (`232792560`) | `23` | `117`, `p_max = 691` | `117`, `p_max = 691` (`+5.78` margin) | `116`, `p_max = 739`, `149.044M` | **`116`, `p_max = 739`, `149.001M`** | Drops `p = 367` instead of `101`; `+1.246` nats headroom |
| `20` (`232792560`) | `347` | `101`, `p_max = 1009` | **`100`, `p_max = 997`** (`+0.025` margin) | `101`, `p_max = 1039`, `5.661B` | **`100`, `p_max = 1019`, `5.289B`** | **Saves `-1` full prime (`101 → 100`) on BOTH consec (`p_max < 1000`!) & DP (`p_max 1039 → 1019`, `-20`), `-6.57%` cost** |
| `21` (`232792560`) | `23` | `131`, `p_max = 797` | `131`, `p_max = 797` (`+5.42` margin) | `130`, `p_max = 839`, `1.276B` | **`130`, `p_max = 839`, `1.276B`** | Drops `p = 233` instead of `43`; `+1.473` nats headroom |
| `21` (`232792560`) | `211` | `118`, `p_max = 971` | `118`, `p_max = 971` (`+2.52` margin) | `118`, `p_max = 983`, `10.855B` | `118`, `p_max = 983`, `10.855B` | `+1.473` nats headroom (`+2.54` total margin) |
| `21` (`232792560`) | `401` | `113`, `p_max = 1153` | **`112`, `p_max = 1151`** (`+1.39` margin) | `112`, `p_max = 1171`, `62.190B` | **`112`, `p_max = 1153`, `61.929B`** | **Consec `-1` prime (`113 → 112`); DP `p_max 1171 → 1153` (`-18`, eliminates `p = 1171`)** |

---

## 4. Verification & Axiom Audit Log

1. **Python Syntax Check:**
   ```bash
   python3 -m py_compile scripts/emit_cube_vor2d.py
   ```
   - Result: **PASS (`0` errors, Python 3.9 clean)**; `tools/wbounds/` untouched (`git status` clean outside the 6 owned files).
2. **Targeted Lean 4 Build (`v4.37.0-rc1`):**
   ```bash
   lake build LonelyRunner.Sieve.CubeVor2DBridge \
     LonelyRunner.Sieve.StagedCellsWCubeVor2D18 \
     LonelyRunner.Sieve.StagedCellsWCubeVor2D20 \
     LonelyRunner.Sieve.StagedCellsWCubeVor2D21
   ```
   - Result: **`Build completed successfully (18394 jobs)`** — **`0` errors, `0` warnings**, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms.
3. **Formal Axiom Audit (`#print axioms` via `lake env lean`):**
   All `21` audited core, cover, bound, and end-to-end endpoint theorems depend strictly on **`[propext, Classical.choice, Quot.sound]`**:
   - `LonelyRunner.CubeVor2DBridge`:
     - `theorem_G_T1_vor2d_cube_of_gs`
     - `sectionBoundHoldsVor2D_of_projected_covol_directWCube`
     - `lonelyRunnerPosInt_of_wcube_vor2d_tables`
   - `LonelyRunner.StagedCellsWCubeVor2D18`:
     - `sharpMCube_17_bound`, `tables_17_G_deg2_baseLcm_cover`, `tables_17_G_deg2_baseLcm_all_ok`
     - `lonelyRunnerPosInt_WCubeVor2D_17_G_deg2_baseLcm_{p_gt_18, p_ge_163, p_ge_211, p_ge_257}`
   - `LonelyRunner.StagedCellsWCubeVor2D20`:
     - `sharpMCube_19_bound`, `tables_19_G_deg2_baseLcm_cover`, `tables_19_G_deg2_baseLcm_all_ok`
     - `lonelyRunnerPosInt_WCubeVor2D_19_G_deg2_baseLcm_{p_gt_20, p_ge_347}`
   - `LonelyRunner.StagedCellsWCubeVor2D21`:
     - `sharpMCube_20_bound`, `tables_20_G_deg2_baseLcm_cover`, `tables_20_G_deg2_baseLcm_all_ok`
     - `lonelyRunnerPosInt_WCubeVor2D_20_G_deg2_baseLcm_{p_gt_21, p_ge_211, p_ge_401}`
