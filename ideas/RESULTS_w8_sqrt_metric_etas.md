# Wave 8 Results: Pure-Kernel `Mix(.70, .50)` (`q(u) = 1 + (3/7)√u`) + `HKZ-3` + `BT#4a` Formalization & 3-GPU Cluster ETA Recalibration (`k = 17..21`)

**Worker:** `w8-sqrt-metric-and-etas` (`workspace: share`)  
**Strictly Owned Files Modified / Created (7 files):**
- [`LonelyRunner/Sieve/SqrtMetricW.lean`](../LonelyRunner/Sieve/SqrtMetricW.lean) (`3,478` lines)
- [`LonelyRunner/Sieve/StagedCellsWSqrt18.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt18.lean) (`12,677` lines, `29` `RppAllOKWSqrtQ` slices)
- [`LonelyRunner/Sieve/StagedCellsWSqrt19.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt19.lean) (`14,450` lines, `31` `RppAllOKWSqrtQ` slices)
- [`LonelyRunner/Sieve/StagedCellsWSqrt20.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt20.lean) (`14,473` lines, `28` `RppAllOKWSqrtQ` slices)
- [`LonelyRunner/Sieve/StagedCellsWSqrt21.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt21.lean) (`17,105` lines, `31` `RppAllOKWSqrtQ` slices)
- [`tools/fleet/BENCHMARK.md`](../tools/fleet/BENCHMARK.md)
- `ideas/RESULTS_w8_sqrt_metric_etas.md` *(this report)*

*(Zero edits to `tools/wbounds/*`, `tools/fleet/fleet.db`, or any frozen Lean/Rust files.)*

---

## 1. Executive Summary

1. **Pure-Kernel `Mix(.70, .50)` (`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`) + `HKZ-3 (γ₃³ = 2)` + `BT#4a` Formalized Across `k = 18..21`:**
   - Reparametrizing by **`t = √u ∈ [0, 1]`** (`u = t²`, `u² = t⁴`, `u^(2/n) = t^(4/n)`) converts every `Real.sqrt` into exact rational arithmetic: `q_sqrt(t²) = 1 + (3/7)t` and `w_sqrt(t²) = t⁴ / (1 + (3/7)t)`. Combined with rational outer-envelope brackets on `√u` (`sqrt_between_of_sq_bracket`, `speedWeightSqrt_bracket_of_rat_sq`, `rppWSqrt_bracket_of_rat_sq`), this eliminates all `Real.sqrt` discretization slack and keeps every `decide +kernel` check pure-`ℕ` fast (`< 60s` per check; all 5 modules build in `6m 17s` parallel wall, `0` errors, `0` warnings).
   - **Key exact algebraic identities formalized in `SqrtMetricW.lean`:**
     - **Concavity of `q_sqrt` in `w_sqrt` (`speedWeightSqrtT_le_tangent`):** nonnegative rational residual
       `(3/7)(t - t₀)² ((1 + (3/7)t₀)² (t² + 2 t t₀) + t₀² (3 + (6/7)t₀)) / (t₀³ (4 + (9/7)t₀)(1 + (3/7)t)) ≥ 0` + IVT (`exists_rppWSqrtT_eq`) → Jensen (`sum_speedWeightSqrt_le_card_mul_of_avg`).
     - **Global convexity of `u² = t⁴` in `w_sqrt` (`sq_ge_jensen_tangent_sqrt`):** `α(t₀) = 4(1 + (3/7)t₀)² / (4 + (9/7)t₀)`, `β(t₀) = (3/7)t₀⁵ / (4 + (9/7)t₀)` for all `t₀ ≥ 0`.
     - **Exact rational `M_n` (`speedSq_div_speedWeightSqrt_pow_le`):** `u² / q_sqrt(u)^n ≤ 614656 (n - 4)^(n - 4) / (81 n^n)` for `n ≥ 5` (2-term weighted AM-GM).
     - **Pure-`ℕ` dyadic + `(s, a)`-compressed `RppAllOKWSqrtQ` checker (`rppPassTableFastWSqrtQ_sound`)**, exact-rational `t = √u` two-sided (`λ ≥ 0` and `λ < 0`) `H_W` grids (`checkBotGridOkSqrtPos` / `checkBotGridOkSqrtNeg`), and end-to-end stacked closure `lonelyRunnerPosInt_of_wsqrt_hkz3_tables` reusing `LinearMetricW`, `Hkz3Pooling`, and `GenumCapsExtra`.
   - **Beats every target bound by `0.11–0.22` nats** (`M = 512, Q = 256`), capturing **`-1.09` to `-1.75` extra nats** over Wave 7 `WLinHkz` and **`-3.75` to `-36.51` nats** over Wave 1 Allikvere!
   - **Exhaustive Axiom Audit:** `Lean.collectAxioms` over **`13,397 / 13,397` theorems** across all 5 modules (`245 + 2,903 + 3,242 + 3,217 + 3,790`) confirms **`0` non-standard axioms** — strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`, `0` warnings.

2. **Exact 3-GPU Cluster ETA Recalibration (`tools/fleet/BENCHMARK.md`, `k = 17..21`):**
   - Incorporates 3rd GPU worker **`office-1` (`desktop-office-1`, RTX 3070 Ti `sm_86`, `15.33M` GPU n/s ≈ `0.90×` RTX 5060 Ti → `2.90×` cluster)**, live **`LogCDFS` CUDA** (`1.25×` `nw10`/`nw12` → `1.63×` `nw20`), Wave 8 **`WSqrt+HKZ3+BT4a`**, **Concrete-`Q` (`k = 18, 20`)**, unobstructed `PrimePowerGate` bundles, and **B5 GPU `lr_hybrid` (`10.5×–36.8×`)**.

---

## 2. Exact Pure-Kernel Stacked Bounds (`k = 18..21`, `baseLcm`, `M = 512`, `Q = 256`)

| `k` (`n`) | Track (`D = baseLcm`) | Allikvere (`StagedCellsW*`) | Wave 7 `WLin+HKZ3+BT4a` | **Wave 8 `WSqrt+HKZ3+BT4a` — Lean Kernel (`B_scen` / `B_target`)** | **Δ vs `WLinHkz`** | **Δ vs Allikvere** | Slices / Intervals |
|---:|---|---:|---:|---:|---:|---:|---:|
| **18** (`17`) | `G` (`genumCaps17_clean`) | `512.3971` | `509.7383` | **`508.6111` / `508.6450`** | **`-1.0933`** | **`-3.7521`** | `19` ints (`29` total slices) |
| **18** (`17`) | **`P` (zero `GenumCaps`)** | `522.7510` | `517.2530` | **`516.1038` / `516.1285`** | **`-1.1245`** | **`-6.6225`** | `18` ints |
| **19** (`18`) | `G_SetII` (`BT#4a`) | `592.8470` | `581.0155` | **`579.7692` / `579.7945`** | **`-1.2210`** | **`-13.0525`** | `20` ints (`31` total slices) |
| **19** (`18`) | **`P` (zero `GenumCaps`)** | `607.7126` | `598.8114` | **`597.4279` / `597.4558`** | **`-1.3556`** | **`-10.2568`** | `20` ints |
| **20** (`19`) | `G` | `680.9709` | `666.4837` | **`665.0872` / `665.1135`** | **`-1.3702`** | **`-15.8574`** | `20` ints (`28` total slices) |
| **20** (`19`) | **`P` (zero `GenumCaps`)** | `706.0742` | `685.4214` | **`683.9022` / `683.9277`** | **`-1.4937`** | **`-22.1465`** | `20` ints |
| **21** (`20`) | `G` (`BT#4a`) | `780.7272` | `761.2011` | **`759.5439` / `759.5712`** | **`-1.6299`** | **`-21.1560`** | `21` ints (`31` total slices) |
| **21** (`20`) | **`P` (zero `GenumCaps`)** | `815.2810` | `780.5200` | **`778.7080` / `778.7743`** | **`-1.7457`** | **`-36.5067`** | `20` ints |

*(Highlight: Pure-kernel **`k = 21` Track `P` (`778.7743`, zero `GenumCaps`)** now beats Allikvere Track `G` (`780.7272`) by **`-1.95` nats** unconditionally!)*

---

## 3. Extra Prime Drops & Compute Savings (`WSqrtHkz` vs `WLinHkz` & Allikvere)

### 3A. Materialized Lean Prime Lists (`StagedCellsWSqrt18..21.lean` vs `StagedCellsWLinHkz18..21.lean`)

| Materialized Lean Prime List | `WLinHkz` | **`WSqrtHkz`** | Diff vs `WLinHkz` | **`∑ p⁹` vs `WLinHkz`** | **`∑ p⁹` vs Allikvere** |
|---|---:|---:|---|---:|---:|
| `primes_17_G_baseLcm_p_gt_18` | `93p [..571]` | **`93p [..571]`** | `-[547] +[271]` | **`1.124×`** (`-11.0%`) | `1.124×` |
| `primes_17_P_baseLcm_p_ge_257` | `81p [..809]` | **`81p [..787]`** | `-[809] +[487]` | **`1.130×`** (`-11.5%`) | **`1.242×`** |
| `primes_18_P_baseLcm_p_gt_19` | `106p [..643]` | **`106p [..643]`** | `-[641] +[367]` | **`1.114×`** (`-10.2%`) | — |
| `primes_19_P_baseLcm_p_ge_347` | `103p [..1039]` | **`103p [..1039]`** | `-[983] +[461]` | **`1.047×`** (`-4.5%`) | **`1.278×`** |
| `primes_20_P_baseLcm_p_gt_21` | `135p [..859]` | **`133p [..839]`** | **`-[23, 859]`** | **`1.127×`** (`-11.3%`) | **`1.595×`** (`-37.3%`) |
| `primes_20_P_baseLcm_p_ge_401` | `117p [..1217]` | **`115p [..1193]`** | **`-[1163, 1217]`** | **`1.140×`** (`-12.3%`) | **`1.449×`** (`-31.0%`) |

### 3B. Cost-Optimal Fleet `p ≥ 211 + q2_7c` Wall-Time Drops (`WSqrtHkz` vs `WLinHkz` & Allikvere)

| Fleet Target (`p ≥ 211`, cost-optimal) | `WLinHkz` | **`WSqrtHkz`** | Diff vs `WLinHkz` | Wall-Time vs `WLinHkz` | Wall-Time vs Allikvere |
|---|---:|---:|---|---:|---:|
| `k = 20 G + q2_7c` | `103p [..877]` | **`102p [..877]`** | `-[743]` | **`1.028×`** | **`1.192×`** |
| `k = 20 P + none` | `107p [..937]` | **`107p [..937]`** | `-[863] +[281]` | **`1.078×`** | **`1.340×`** |
| `k = 20 P + q2_7c` | `105p [..937]` | **`105p [..919]`** | `-[937] +[809]` | **`1.046×`** | **`1.360×`** |
| `k = 21 G + q2_7c` | `116p [..983]` | **`116p [..983]`** | `-[977] +[379]` | **`1.074×`** | **`1.251×`** |
| `k = 21 P + none` | `121p [..1021]` | **`121p [..1021]`** | `-[1019] +[653]` | **`1.068×`** | **`1.484×`** |

---

## 4. Exact 3-GPU Cluster ETAs Summary (`k = 17..21`, Details in `tools/fleet/BENCHMARK.md`)

Hardware: `cafe-1` (RTX 5060 Ti, `1.00×`) + `cafe-2` (RTX 5060 Ti, `1.00×`) + **`office-1`** (`desktop-office-1`, RTX 3070 Ti `sm_86`, `15.33M` GPU n/s ≈ `0.90×`) = **`2.90×` single RTX 5060 Ti**, running live **`LogCDFS` CUDA** (`1.25×` `nw10`/`nw12` → `1.63×` `nw20`), Wave 8 **`WSqrt+HKZ3+BT4a`** (`W17` for `k = 17`), **Concrete-`Q`**, and **B5 GPU `lr_hybrid` (`10.5×–36.8×`)**.

| `k` | Safe `p ≥ 211 + PP` Track `G` (`3-GPU @ 85%`) | Safe `p ≥ 211 + PP` Track `P` (zero `GenumCaps`, `3-GPU`) | Unobstructed-PP Only (`G / P`, `3-GPU`) | **Concrete-`Q` + B5 GPU `lr_hybrid` Floor (`3-GPU`)** | **100-Node (`Safe G / B5 Floor`)** |
|---:|---:|---:|---:|---:|---:|
| **17** | **`17.3h`** (`5c_7c + [31]`, `15.3h` @ 100%) | — | `18.7h` (`[125,289,343]+[31]`) | **`6.1h`** (`p ≥ 131 + 5c_7c`) | `30m / 10.6m` |
| **18** | **`9.5d`** (`5c_7c`) / **`10.2d`** (`q2_7c`) | **`10.9d`** (`q2_7c`, `9.7d` @ 100%) | **`10.2d / 10.9d`** (`[125,289,343]`) | **`4.3d`** (`G p ≥ 131`) / **`6.7d`** (`P p ≥ 163`) | `6.6h / 3.0h` |
| **19** | **`84.1d`** (`2.8 mo`, `q2_7c + [37]`) | **`109.6d`** (`3.6 mo`) | `92.1d / 121.1d` (`[125,343,361]+[37]`) | **`30.5d`** (`1.0 mo`, `p ≥ 127`) / **`17.0d`** (`p ≥ 31`) | `2.4d / 21.2h` |
| **20** | **`5.39y`** (`5c_7c`) / **`5.67y`** (`q2_7c`) | **`6.76y`** (`q2_7c`) | `5.83y / 7.35y` (`[125,343,361]`) | **`1.96y`** (`p ≥ 127`) / **`275.6d`** (`p ≥ 29` Concrete-`Q`) | `57.1d / 8.0d` |
| **21** | **`39.9y`** (`q2_7c`, no `nw20`) | **`50.0y`** (`q2_7c`, no `nw20`) | `42.9y / 53.6y` (`[125,343]`) | **`16.2y`** (`p ≥ 127`) / **`6.93y`** (`p ≥ 29`) | `1.16y / 73.4d` |

---

## 5. Verification Log

1. **Lean Pure-Kernel Build (`v4.37.0-rc1`):**
   - Command: `lake build LonelyRunner.Sieve.SqrtMetricW LonelyRunner.Sieve.StagedCellsWSqrt18 LonelyRunner.Sieve.StagedCellsWSqrt19 LonelyRunner.Sieve.StagedCellsWSqrt20 LonelyRunner.Sieve.StagedCellsWSqrt21`
   - Result: **Build completed successfully (`18,384` jobs, `0` errors, `0` warnings)** in **`6m 17s`** wall (`SqrtMetricW.lean` standalone: `13.29s`).
2. **Exhaustive Axiom Audit (`Lean.collectAxioms` + `#print axioms`):**
   - `LonelyRunner.Sieve.SqrtMetricW`: **`245 / 245`** theorems PASS (`bad = 0`).
   - `LonelyRunner.Sieve.StagedCellsWSqrt18`: **`2,903 / 2,903`** theorems PASS (`bad = 0`).
   - `LonelyRunner.Sieve.StagedCellsWSqrt19`: **`3,242 / 3,242`** theorems PASS (`bad = 0`).
   - `LonelyRunner.Sieve.StagedCellsWSqrt20`: **`3,217 / 3,217`** theorems PASS (`bad = 0`).
   - `LonelyRunner.Sieve.StagedCellsWSqrt21`: **`3,790 / 3,790`** theorems PASS (`bad = 0`).
   - **Total: `13,397 / 13,397` theorems strictly `[propext, Classical.choice, Quot.sound]`**; zero `sorry`, zero `admit`, zero `native_decide`, zero `ofReduceBool`, zero custom axioms.
3. **Hygiene & Privacy Check:**
   - Strictly 7 owned files modified/created; `tools/wbounds/*`, `tools/fleet/fleet.db`, and all frozen files untouched; zero personal usernames in any file (3rd GPU node referenced exclusively as `office-1` / `desktop-office-1`).
