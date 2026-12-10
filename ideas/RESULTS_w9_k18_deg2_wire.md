# Wave 9 Results: Wiring `RelationCapsDeg2` (`(17, 5, 7) ≤ 531`) into Pure-Kernel `WSqrt + HKZ-3 + BT#4a` & `k = 18` Floor Manifest Update

**Worker:** `w9-k18-deg2-wire` (`workspace: share`)  
**Strictly Owned Files Created / Modified (4 files):**
- [`LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean) (`2,516` lines, `752,268` bytes; `19` `W`-intervals, `0` duplicated grids or `RppAllOKWSqrtQ` slices)
- [`scripts/emit_wsqrt18_deg2.py`](../scripts/emit_wsqrt18_deg2.py) (deterministic emitter reusing all 12 proved `sqrtGridOk_17_*` grids & all 19 `rppWSqrt_17_s*` slices from `StagedCellsWSqrt18.lean`, supporting `--maxg <val>` re-emission in `~38s`)
- [`ideas/lists/k18_floor_validated.json`](lists/k18_floor_validated.json) (regenerated all `32/32` prime lists via `lr-wbounds pick-primes` with `verify_log_bound_cert_sub: PASS`, preserving Wave 8 empirical validation & unobstructed `PrimePowerGate` set `[125, 289, 343]`)
- `ideas/RESULTS_w9_k18_deg2_wire.md` *(this report)*

*(Zero edits to `FastSieve.lean`, `FastGenum.lean`, `ProductBound.lean`, `ZonotopeKannan.lean`, `ProductBoundQ.lean`, `tools/genum/src/*`, `tools/wbounds/src/*`, `scripts/validate_k18_floor.py`, or `tools/fleet/fleet.db`. `k = 18` was NOT enqueued into `fleet.db`.)*

---

## 1. Executive Summary

1. **Pure-Kernel `WSqrt + HKZ-3 + RelationCapsDeg2` (`k = 18`, `n = 17`) Built & Verified (`-5.0540` nats):**
   - Wired `LonelyRunner.RelationCapsDeg2.genumCaps17_deg2` (`(17, 5, 7) maxg ≤ 531` from Wave 8 degree-2 / parity-collision Ternary-Riesz SOS) into stacked `Mix(.70, .50)` (`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`) + `HKZ-3 (γ₃³ = 2)` + `BT#4a` in [`LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean) (Lean `v4.37.0-rc1`: `module` + `public import` + `@[expose] public section`).
   - **Exact Lean-Kernel Bounds (`Track G`, `D = baseLcm = 12,252,240`, `19` `W`-intervals):**
     - `B_scen_17_G_deg2_baseLcm = (39277 : ℚ) / 78` (**`503.5513`**)
     - `B_target_17_G_deg2_baseLcm = (503591 : ℚ) / 1000` (**`503.5910`**)
     - **Improvement:** **`-5.0540` nats** vs Wave 8 `StagedCellsWSqrt18` Track `G` (`508.6450`), **`-6.1473` nats** vs Wave 7 `StagedCellsWLinHkz18` (`509.7383`), and **`-8.8061` nats** vs Wave 1 Allikvere (`512.3971`).
   - **Zero Duplication:** Reuses `sharpMSqrt_17`, `dmaxTabSqrt_17`, all 12 kernel-verified `sqrtGridOk_17_*` two-sided grids, and all 19 `rppWSqrt_17_s*` shift tables directly from `LonelyRunner.Sieve.StagedCellsWSqrt18`, compiling cleanly in **`95.61s`** wall (`0` errors, `0` warnings).
   - **Clean Parameterization & Exhaustive Axiom Audit:** All 4 flagship theorems (`lonelyRunnerPosInt_WSqrtHkzDeg2_17_G_deg2_baseLcm_{p_gt_18, p_ge_163, p_ge_211, p_ge_257}`) are parameterized on `(hgen : GenumCaps.HasRelationCellCaps 17 RelationCapsDeg2.genumCaps17_deg2)` with all 30 cell caps audited by `rfl` (`capAudit_17_deg2_r5_a7 : GenumCaps.cellMaxg? RelationCapsDeg2.genumCaps17_deg2 5 7 = some 531 := rfl`). `Lean.collectAxioms` across **`788 / 788`** theorems confirms **`0` non-standard axioms** (strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`).

2. **`GenumVerified17Deg2.lean` Assessment — Empirical NO-GO (`> 3 hours` vs `< 3 min` threshold):**
   - Full measurement of `/tmp/cert_17_5_7_final.json` (`152` certified `ThmKMOutDeg2Cert` orbits, `185.81 MB` encoded ASCII, **`1.66B`** quadratic SOS expansion terms) and a live Lean benchmark of the **single smallest orbit** (`g = 80`, `0.39 MB` encoded / `0.65 MB` Lean source, `0.087%` of total quadratic work) hit Lean's `200,000` heartbeat limit **during elaboration alone in `25.24s`** before `decide +kernel` even began (see §3). Therefore `GenumVerified17Deg2.lean` is intentionally omitted and `StagedCellsWSqrt18Deg2.lean` remains cleanly parameterized on `HasRelationCellCaps 17 RelationCapsDeg2.genumCaps17_deg2`.

3. **`k = 18` Prime Lists & 3-GPU Cluster ETAs (`ideas/lists/k18_floor_validated.json`):**
   - All `32 / 32` `(track, pp_bundle, floor)` entries regenerated with `lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS` on `32/32`; zero obstructed `121`/`169` gates; only unobstructed `[125, 289, 343]`):
     - **Safe `p ≥ 211` + `[125, 289, 343]` (Track `G`):** drops **`719`** completely (`80p [211..719]` → **`79p [211..701]`**, consecutive `79p [211..691]`), pushing 3-GPU cluster ETA **below 10 days**: `10.22d` → **`9.62d` @ 85% (`8.51d` @ 100% headless)**!
     - **Safe `p ≥ 211` + `[289, 343]` (Track `G`):** drops **`691`** (`80p [211..719]`, consecutive `80p [211..701]`), cutting 3-GPU ETA `10.98d` → **`10.22d` @ 85% (`9.05d` @ 100%)** (`-6.92%`).
     - **Safe `p ≥ 211` + `none` (Track `G`, zero PP gates):** drops **`733`** (`82p [211..733]` → **`81p [211..719]`**, consecutive `81p [211..709]`), cutting 3-GPU ETA `11.82d` → **`10.98d` @ 85% (`9.72d` @ 100%)** (`-7.11%`).
     - **B5 GPU `lr_hybrid` `p ≥ 163` + `[125, 289, 343]` (Track `G`):** drops **`659`** (`82p` → **`81p [163..683]`**, consecutive `81p [163..647]`), cutting 3-GPU ETA `6.36d` → **`5.91d` @ 85% (`5.23d` @ 100%)** (`-7.08%`, `2.01×` vs Allikvere `p ≥ 211`).
     - **B5 GPU `lr_hybrid` `p ≥ 131` + `[125, 289, 343]` (Track `G`):** drops **`367`** (`82p [131..647]`, consecutive `83p [131..619]`), **`4.33d` @ 85% (`3.83d` @ 100%)** (`2.74×` vs Allikvere `p ≥ 211`).

---

## 2. `k = 18` Bound Progression (`n = 17`, `D = baseLcm = 12,252,240`)

| Generation / Lean Module | Track & Metric | `B_scen` | **`B_target`** | Δ vs Prior Wave | Δ vs Allikvere | `p ≥ 211 none` List |
|---|---|---:|---:|---:|---:|---|
| Wave 1 `StagedCellsW18.lean` | `G` (Allikvere) | — | `512.3971` | — | `0.0000` | `82p [211..719]` *(consec)* |
| Wave 7 `StagedCellsWLinHkz18.lean` | `G` (`WLin+HKZ3+BT4a`) | `509.6935` | `509.7383` | `-2.6588` | `-2.6588` | `82p [211..733]` *(knap)* |
| Wave 8 `StagedCellsWSqrt18.lean` | `G` (`WSqrt+HKZ3+BT4a`) | `508.6111` | `508.6450` | `-1.0933` | `-3.7521` | `82p [211..733]` *(knap)* |
| **Wave 9 `StagedCellsWSqrt18Deg2.lean`** | **`G` (`WSqrt+HKZ3+Deg2 (5,7)≤531`)** | **`503.5513`** (`39277/78`) | **`503.5910`** (`503591/1000`) | **`-5.0540`** | **`-8.8061`** | **`81p [211..719]`** *(drops `733`)* |
| *Sensitivity probe (`--maxg 452`)* | *If `(17,5,7)` `g=531` cracked `≤ 452`* | *`~502.215`* | *`~502.241`* | *`-1.350` extra* | *`-10.156`* | *Re-emittable in `~38s`* |
| Wave 8 `StagedCellsWSqrt18.lean` | `P` (Pure-kernel, zero `GenumCaps`) | `516.1038` | `516.1285` | `-1.1245` | `-6.6225` | `83p [211..733]` |

**Materialized Lean Prime Variants in `StagedCellsWSqrt18Deg2.lean` (`D = 12,252,240`, zero PP gates, kernel-checked via `checkPrimeCert`):**
- `primes_17_G_deg2_baseLcm_p_gt_18`: `92` primes `[19..571]`, `ln(D_total) = 503.8179` (`+0.2269`)
- `primes_17_G_deg2_baseLcm_p_ge_163`: `83` primes `[163..683]`, `ln(D_total) = 508.5722` (`+4.9812`)
- `primes_17_G_deg2_baseLcm_p_ge_211`: `81` primes `[211..719]`, `ln(D_total) = 507.3566` (`+3.7656`, drops `733` vs `StagedCellsWSqrt18`)
- `primes_17_G_deg2_baseLcm_p_ge_257`: `79` primes `[257..787]`, `ln(D_total) = 503.6888` (`+0.0978`)

---

## 3. Empirical Assessment of `GenumVerified17Deg2.lean` (Exact Size & Timing Audit)

We audited the Wave 8 `(17, 5, 7)` degree-2 certificate corpus `/tmp/cert_17_5_7_final.json` (`177 MB` on disk, `sha256: effabc990ccede5b91f19e0f2d48a285228dd4c628eec375e57e7fcfd879c0dc`, `157` total orbits, `152` certified via `thmk_cert_mout`, `48` binding orbits with `g > 531`) against `RelationCapsDeg2.checkThmKMOutDeg2Cert`:

| Subset of `(17, 5, 7)` Orbits | Orbits | Raw Encoded ASCII | Est. Lean Source | SOS Terms | `(m, c)` Pairs | Quadratic Terms (`∑ |pairs|²`) |
|---|---:|---:|---:|---:|---:|---:|
| **Smallest single orbit (`g = 80`)** | `1` | `391.7 KB` | **`650 KB`** | `1,540` | `33,737` | `1,450,861` (`0.087%` of all `152`) |
| **Binding orbits (`g > 531`)** | `48` | `86.98 MB` | `~145 MB` | `171,947` | `8,525,688` | `928,565,402` (`928.6M`) |
| **All certified orbits** | `152` | **`185.81 MB`** | **`~310 MB`** | `435,071` | `18,021,734` | **`1,659,542,068` (`1.66B`)** |

*Per-orbit ASCII size distribution (`152` orbits):* `min = 391.7 KB`, `median = 1,109.1 KB`, `max = 3,529.3 KB`.

**Live Lean 4 Kernel Benchmark (Single Smallest Orbit `g = 80`, Warm `.lake` Cache):**
- Emitted a standalone test module defining `smallestCert : ThmKMOutDeg2Cert` for the single smallest orbit (`g = 80`, `391.7 KB` ASCII / `650 KB` Lean source, `1,540` SOS terms, `33,737` pairs) and ran `lake env lean` with `checkThmKMOutDeg2Cert 17 5 7 smallestCert = true := by decide +kernel`.
- **Observed Result:** Hit Lean's default `200,000` heartbeat limit **during term elaboration of `def smallestCert` alone in `25.24s` wall** before `decide +kernel` was even invoked!
- **Extrapolation:** Embedding all `152` orbits (`~310 MB` Lean source, `534×` more `(m, c)` pairs and `1,144×` more quadratic expansion terms than the `g = 80` orbit) — or even just the `48` binding `g > 531` orbits (`~145 MB` Lean source, `640×` quadratic terms) — would require **`> 3 hours` of elaboration + multi-hour kernel reduction** and bloat the repository by `145–310 MB`, far exceeding the `< 3 min` clean-build threshold.
- **Decision (NO-GO on embedding):** Do **not** emit `GenumVerified17Deg2.lean` via naive `ThmKMOutDeg2Cert` AST literals. Keep `StagedCellsWSqrt18Deg2.lean` cleanly parameterized on `GenumCaps.HasRelationCellCaps 17 RelationCapsDeg2.genumCaps17_deg2` (`RelationCapsDeg2.checkThmKMOutDeg2Cert_sound` already proves the verifier's soundness in the Lean kernel; future Lean-side discharge of the `152` orbits would require either low-rank / sparse certificate compression or binary/ByteArray streaming rather than `List (List (Int × Int))` AST literals).

---

## 4. Regenerated `ideas/lists/k18_floor_validated.json` & Calibrated 3-GPU Cluster ETAs

All `32 / 32` prime lists (`Track G` @ `B = 503.5910` and `Track P` @ `B = 516.1285`, across 4 unobstructed `PrimePowerGate` bundles `none`, `pp_289`, `pp_289_343`, `pp_125_289_343` and 4 floors `safe_p211`, `hybrid_p173`, `hybrid_p163`, `hybrid_p131`) were regenerated via `lr-wbounds pick-primes` (residue-class-aware Knapsack DP; **`32 / 32` `verify_log_bound_cert_sub: PASS`**). Obstructed `q²` gates `121 = 11²` and `169 = 13²` remain 100% excluded.

Cluster ETA model matches [`tools/fleet/BENCHMARK.md`](../tools/fleet/BENCHMARK.md) (`cafe-1` RTX 5060 Ti `1.00×` + `cafe-2` RTX 5060 Ti `1.00×` + `office-1` RTX 3070 Ti `0.90×` = **`2.90×`**, live `LogCDFS` CUDA @ `85%` util; divide by `1.13×` for `100%` headless):

| Track & Unobstructed PP Bundle | Floor | Knapsack List (`Consec p_max`) | `ln(D_total)` (`Margin`) | Diff vs Wave 8 `WSqrt` (`508.645`) | **1-Node (`85%`)** | **3-GPU @ 85%** *(W8 `WSqrt`)* | **3-GPU @ 100%** | Speedup vs Allikvere `p≥211` |
|---|---|---|---:|---|---:|---:|---:|---:|
| **`G` `pp_125_289_343`** (`[125,289,343]`) | **`safe_p211`** | **`79p [211..701]`** (`..691`) | `504.185` (`+0.594`) | **`-[719]`** | `27.90d` | **`9.62d`** *(`10.22d`, `-5.9%`)* | **`8.51d`** | **`1.235×`** |
| **`G` `pp_289_343`** (`[289,343]`) | **`safe_p211`** | **`80p [211..719]`** (`..701`) | `507.543` (`+3.952`) | **`-[691] +[223]`** | `29.64d` | **`10.22d`** *(`10.98d`, `-6.9%`)* | **`9.05d`** | **`1.162×`** |
| `G` `pp_289` (`[289]`) | `safe_p211` | `80p [211..719]` (`..701`) | `503.652` (`+0.061`) | **`-[691]`** | `29.64d` | **`10.22d`** *(`10.98d`, `-6.9%`)* | **`9.05d`** | `1.162×` |
| `G` `none` (`[]`) | `safe_p211` | `81p [211..719]` (`..709`) | `507.357` (`+3.766`) | **`-[733]`** | `31.85d` | **`10.98d`** *(`11.82d`, `-7.1%`)* | **`9.72d`** | `1.082×` |
| **`G` `pp_125_289_343`** (`[125,289,343]`) | **`hybrid_p163`** | **`81p [163..683]`** (`..647`) | `505.607` (`+2.016`) | **`-[659]`** | `17.15d` | **`5.91d`** *(`6.36d`, `-7.1%`)* | **`5.23d`** | **`2.010×`** |
| `G` `pp_289_343` (`[289,343]`) | `hybrid_p163` | `81p [163..683]` (`..653`) | `503.680` (`+0.089`) | `-[181]` | `18.46d` | **`6.36d`** *(`6.36d`)* | **`5.63d`** | `1.868×` |
| **`G` `pp_125_289_343`** (`[125,289,343]`) | **`hybrid_p131`** | **`82p [131..647]`** (`..619`) | `503.601` (`+0.010`) | `-[367]` | `12.56d` | **`4.33d`** *(`4.34d`)* | **`3.83d`** | **`2.744×`** |
| `G` `pp_289_343` (`[289,343]`) | `hybrid_p131` | `83p [131..647]` (`..619`) | `506.287` (`+2.696`) | **`-[641]`** | `12.58d` | **`4.34d`** *(`4.71d`, `-7.9%`)* | **`3.84d`** | `2.737×` |
| **`P` `pp_125_289_343`** *(zero `GenumCaps`)* | **`safe_p211`** | **`81p [211..719]`** (`..709`) | `517.301` (`+1.172`) | *(W8 `WSqrt` `516.129`)* | `31.85d` | **`10.98d`** | **`9.72d`** | **`1.254×`** *(vs `P`)* |
| `P` `pp_289_343` *(zero `GenumCaps`)* | `safe_p211` | `82p [211..733]` (`..719`) | `520.679` (`+4.550`) | *(W8 `WSqrt` `516.129`)* | `34.26d` | **`11.82d`** | **`10.46d`** | `1.165×` *(vs `P`)* |
| `P` `pp_289_343` *(zero `GenumCaps`)* | `hybrid_p163` | `83p [163..701]` (`..661`) | `516.170` (`+0.041`) | *(W8 `WSqrt` `516.129`)* | `21.21d` | **`7.31d`** | **`6.47d`** | `1.884×` *(vs `P`)* |

*(Note: All Wave 8 empirical validation records — `c2_tree_pure_19_337` (61 primes), `gpu_hybrid_floor_19_211` (40 primes), `gpu_cpu_parity_checks` (6 checks), `lr_solver_and_pp_checks` (3 sections), and `concrete_q_schedule_19_773` (130 primes) — are preserved intact inside `ideas/lists/k18_floor_validated.json`.)*

---

## 5. Verification Log

1. **Emitter Syntax & Deterministic Emission:**
   - `python3 -m py_compile scripts/emit_wsqrt18_deg2.py`: PASS (`exit 0`).
   - `python3 scripts/emit_wsqrt18_deg2.py --maxg 531 --cushion 0.04`: PASS in `38.22s` (`EMIT_SUMMARY b_rppw=503.550982 b_scen=503.551282 b_target=503.591000 b_scen_rat=(39277 : ℚ) / 78 b_target_rat=(503591 : ℚ) / 1000 ints=19 extra_rpp_slices=0 lines=2516`).
2. **Targeted Lean 4 Kernel Build (`v4.37.0-rc1`):**
   - `/usr/bin/time -p lake build LonelyRunner.Sieve.StagedCellsWSqrt18Deg2`: **Build completed successfully (`18384` jobs), `0` errors, `0` warnings**, `real 95.61s` (`user 95.01s`, `sys 14.58s`).
3. **Exhaustive Axiom & Hygiene Audit:**
   - `#print axioms` on all 4 flagship theorems (`lonelyRunnerPosInt_WSqrtHkzDeg2_17_G_deg2_baseLcm_{p_gt_18, p_ge_163, p_ge_211, p_ge_257}`): strictly **`[propext, Classical.choice, Quot.sound]`**.
   - `Lean.collectAxioms` across every declaration in `LonelyRunner.Sieve.StagedCellsWSqrt18Deg2`: **`module_decls=825 theorems=788 bad=0`**.
   - Hygiene grep: **`0` `sorry`**, **`0` `admit`**, **`0` `native_decide`**, **`0` `ofReduceBool`**, **`0` custom axioms**.
4. **Manifest Validation (`ideas/lists/k18_floor_validated.json`):**
   - `lr-wbounds pick-primes` `verify_log_bound_cert_sub: PASS` on **`32 / 32`** entries (`G` and `P` across 4 unobstructed PP bundles × 4 floors).
   - Automated invariant check: `32/32` `prime_lists` + `8` `recommended_3gpu_launch` entries verified (`margin > 0`, `obstructed_removed = [121, 169]`, zero `121`/`169` in any `pp_gates`, all Wave 8 empirical validation records preserved).
5. **Ownership & Privacy Hygiene:**
   - Strictly 4 owned files staged/committed; `tools/fleet/fleet.db` and all frozen/unowned files untouched; zero personal usernames anywhere in files, diff, or commit message.
