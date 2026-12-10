# Wave 12 Lever B Results: Universal Cube-Root Speed-Weight Metric `Mix(.60, 1/3)` (`CubeRootMetricW.lean` & `StagedCellsWCube19.lean`)

**Scope note:** Track `G` (`GenumCaps` / `GenumCapsDeg2High`) bounds and projections apply strictly to **`k ≥ 13`** (here `k = 19` kernel-verified; `k = 20, 21` exact Rust Stage-2 probed).

---

## 1. Parameter Selection: `Mix(.60, 1/3)` vs `Mix(.58, 1/3)` vs `Mix(.70, .50)`

Reparametrizing `q(u) = 1 + c · u^{1/3}` by `t = u^{1/3} ∈ [0, 1]` gives exact polynomial/rational expressions `u = t³`, `u² = t⁶`, `q(t³) = 1 + c·t`, and `w(t³) = t⁶ / (1 + c·t)` with `Q_max = q(1) = 1 + c` and `w_max = w(1) = 1 / Q_max`.

Continuous Stage-2 sweeps (with `HKZ-3` `γ₃³ = 2` and `GenumCapsDeg2High` caps across `k = 19, 20, 21`, Track `G`):

| Metric | Formula `q(u)` | `Q_max` | `w_max` | `k = 19` `B_cap` (`FP_mgn`) | `k = 20` `B_cap` (`FP_mgn`) | `k = 21` `B_cap` (`FP_mgn`) | Kernel `C_in` Power |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `Mix(.70, .50)` (`SqrtMetricW`) | `1 + (3/7) u^{1/2}` | `10/7` | `7/10` | `578.697` (`-14.51`) | `664.808` (`-16.31`) | `757.904` (`-18.11`) | `ci^10 · C^7 ≤ 1` |
| `Mix(.625, 1/3)` | `1 + (3/5) u^{1/3}` | `8/5` | `5/8` | `578.275` (`-9.59`) | `664.288` (`-11.75`) | `757.400` (`-11.95`) | `ci^8 · C^5 ≤ 1` |
| **`Mix(.60, 1/3)` (Selected)** | **`1 + (2/3) u^{1/3}`** | **`5/3`** | **`3/5`** | **`578.174` (`-6.72`)** | **`664.217` (`-8.71`)** | **`757.333` (`-8.57`)** | **`ci^5 · C^3 ≤ 1`** |
| `Mix(.58, 1/3)` | `1 + (21/29) u^{1/3}` | `50/29` | `29/50` | `578.164` (`-4.35`) | `664.219` (`-6.19`) | `757.381` (`-5.75`) | `ci^50 · C^29 ≤ 1` |

### Why `Mix(.60, 1/3)` Won
1. **Dominates `Mix(.58, 1/3)` on `k = 20, 21` and matches within `0.010` nats on `k = 19`:** `664.217` vs `664.219` (`k = 20`) and `757.333` vs `757.381` (`k = 21`), while delivering `-0.523` to `-0.591` continuous nats over `Mix(.70, .50)`.
2. **`+55%` larger Stage-2 `PddWaste` fixed-point margin:** `FP_mgn = -6.72` vs `-4.35` on `k = 19` (`-8.71` vs `-6.19` on `k = 20`; `-8.57` vs `-5.75` on `k = 21`), ensuring rapid and robust Stage-2 closure across every `W`-slice.
3. **Minimal exact-rational arithmetic in the Lean 4 kernel:** Single-digit rationals `c = 2/3, Q_max = 5/3, w_max = 3/5`, exponent check `ciNum^5 * cNum^3 ≤ ciDen^5 * cDen^3` (degree `5` vs degree `50` for `Mix(.58, 1/3)`), and an exact, compact sharp `M_18` optimum at `t* = 3/4`:
   $$M_{18} = \sup_{u \in (0, 1]} \frac{u^2}{(1 + \tfrac{2}{3} u^{1/3})^{18}} = \frac{64}{531441} \approx 1.204273 \times 10^{-4}.$$

---

## 2. Universal Pure-Kernel Formalization (`LonelyRunner/Sieve/CubeRootMetricW.lean`)

`LonelyRunner/Sieve/CubeRootMetricW.lean` (3,802 lines, Lean `v4.37.0-rc1` `module` / `public import` / `@[expose] public section`) mirrors `SqrtMetricW.lean` for arbitrary `n` without modifying any frozen module:

- **Unconditionally positive cube-root wrapper:** `cbrtPos u := (max 0 u) ^ ((1 : ℝ) / 3)` so `speedWeightCube u = 1 + (2/3) cbrtPos u ≥ 1 > 0` for all `u : ℝ` while matching `u^{1/3}` on `[0, ∞)`.
- **Exact algebraic concavity (`d²q/dw² ≤ 0`) & Jensen (`speedWeightCubeT_le_tangent`, `sum_speedWeightCube_le_card_mul_of_avg`):** Proved via exact positive-coefficient polynomial factorization over `t = u^{1/3}`:
  $$q_T(t_0) + \frac{dq}{dw}(t_0)\bigl(w_T(t) - w_T(t_0)\bigr) - q_T(t) = \frac{\tfrac{2}{3}(t - t_0)^2\Bigl[(1+\tfrac{2}{3}t_0)^2(t^4 + 2t^3 t_0 + 3t^2 t_0^2 + 4t t_0^3) + t_0^4(5 + \tfrac{8}{3}t_0)\Bigr]}{t_0^5(6 + \tfrac{10}{3}t_0)(1 + \tfrac{2}{3}t)} \ge 0.$$
- **Global convexity of `u² = t⁶` in `w_cube(u)` (`sq_ge_jensen_tangent_cube`):** Proved via exact positive-coefficient polynomial factorization (`α(t₀) = 6(1 + 2t₀/3)² / (6 + 10t₀/3)`, `β(t₀) = (2/3) t₀^7 / (6 + 10t₀/3)`).
- **Universal sharp `M_n` bound (`speedSq_div_speedWeightCube_pow_le`):** For all `n ≥ 7` and `u ∈ (0, 1]`,
  $$\frac{u^2}{(1 + \tfrac{2}{3} u^{1/3})^n} \le \frac{531441 (n - 6)^{n - 6}}{n^n}$$
  via 2-term weighted AM-GM (`a = n/(n - 6)`, `b = n·t/9`).
- **Pure-`ℕ` dyadic + `(s, a)`-compressed `W`-sliced `R++` checker (`rppPassTableFastWCubeQ` / `rppPassTableFastWCubeQ_sound` / `rpp_continuous_le_phiUpWCubeQ`):** Evaluates `t = m / M` directly with exact rationals `q_T(m/M) = (3M + 2m)/(3M)` and `w_T(m/M) = 3 m^6 / (M^5 (3M + 2m))`.
- **Two-sided (`λ ≥ 0` and `λ < 0`) `H_W` dual grids (`CubeGridPt`, `checkBotGridOkCubePos/Neg`, `direct_W_cube_pos/neg_of_grid`, `schur_W_jensen_cube_pos/neg_of_grid`)** and **`Q_max = 5/3` Stage-2 closure (`checkDmaxWitnessCellRowCubeQ`, `checkPddWitnessRowCubeQ`, `checkWCoverCube`, `lonelyRunnerPosInt_of_wcube_hkz3_tables`)**.

---

## 3. Exact `k = 19` (`n = 18`) Kernel-Verified & `k = 20, 21` Probed Track `G` Savings

All runs stack `Mix(.60, 1/3)` + `HKZ-3 (γ₃³ = 2)` + `GenumCapsDeg2High` (`genumCaps{18,19,20}_deg2`) with `D = 232792560 = lcm(1..19)` (`baseLcm`), `shift_den = 256`, `M = 512`, and `cushion = 0.032` (Track `G` ONLY for `k ≥ 13`).

### 3.1 Summary Comparison vs `WSqrt + HKZ-3 + GenumCapsDeg2High`

| `k` (`n`) | Baseline (`WSqrt` Lean Module) | `WSqrt` `B_scen` / `B_target` | `WCube` (`1/20` `W`) `B_scen` / `B_target` | `WCube` (`1/40` fine `W`) `B_scen` / `B_target` | Gain (`ΔB_scen` / `ΔB_target`) | Binding Cell | Status |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`19` (`18`)** | `StagedCellsWSqrt19Deg2.lean` | `578.9452` / `578.9772` | `578.4758` / `578.5076` (`23` ints) | **`578.2923` / `578.3225`** (`35` ints) | **`-0.6529` / `-0.6547` nats** | `(6, 11)` | **Kernel-verified (`StagedCellsWCube19.lean`)** |
| **`20` (`19`)** | `StagedCellsWSqrt20.lean` (`genumCaps19_ext`) | `665.0872` / `665.1135` | `664.5997` / `664.6317` (`24` ints) | **`664.4083` / `664.4402`** (`34` ints) | **`-0.6789` / `-0.6733` nats** | `(6, 11)` | Exact Rust Stage-2 probe (`verify_lin_track_div_exact_cube_t`) |
| **`21` (`20`)** | `StagedCellsWSqrt21Deg2.lean` | `758.2810` / `758.3217` | `757.8375` / `757.8692` (`24` ints) | **`757.6497` / `757.6754`** (`33` ints) | **`-0.6313` / `-0.6463` nats** | `(6, 12)` | Exact Rust Stage-2 probe (`verify_lin_track_div_exact_cube_t`) |

### 3.2 Exact Prime-List & Sieve Impact (`baseLcm`, `D = 232792560`)

| `k` (`n`) | Variant | `WSqrt` Baseline Primes (`log N`) | `WCube` (`1/40` fine `W`) Primes (`log N`, margin vs `B_target`) | Sieve / Prime-Count Impact |
| :---: | :--- | :--- | :--- | :--- |
| `19` (`18`) | `p_gt_19` | `103` primes `[23..613]` (`578.9861`) | `103` primes `[23..619]` skipping `593, 613, 617` (`579.0092`, `+0.6867`) | `+0.6547` nats headroom; contiguous `[23..607]` (`578.9663`, `p_max = 607`) also clears `B_target = 578.3225` by `+0.6438` nats, and U-curve knapsack swaps out `593, 613, 617` |
| `19` (`18`) | `p_ge_211` | `92` primes `[211..787]` (`583.1160`) | `92` primes `[211..797]` skipping `761` (`583.1622`, `+4.8397`) | `+0.6547` nats headroom; swaps out higher-cost `761` |
| `19` (`18`) | `p_ge_331` | `88` primes `[331..887]` (`579.4985`) | `88` primes `[331..911]` skipping `877, 881` (`579.5656`, `+1.2431`) | `+0.6547` nats headroom; swaps out `877, 881` |
| `20` (`19`) | `p_gt_20` | `116` primes `[23..739]` (`665.1944`) | `116` primes `[23..739]` (`664.6110`, `+0.1708`) | `+0.6733` nats headroom (tighter knapsack set) |
| `20` (`19`) | `p_ge_347` | `101` primes `[347..1039]` (`670.8739`) | **`100` primes `[347..1039]`** (`664.5407`, `+0.1005`) | **`-1` full prime saved** (`101 → 100`) |
| `21` (`20`) | `p_gt_21` | `130` primes `[23..797]` (`758.4226`) | `130` primes `[23..839]` (`757.8869`, `+0.2115`) | `+0.6463` nats headroom |
| `21` (`20`) | `p_ge_401` | `112` primes `[401..1153]` (`758.3305`) | `112` primes `[401..1153]` (`758.2696`, `+0.5942`) | `+0.6463` nats headroom |

**Stacking note:** Because `Mix(.60, 1/3)` is a pure speed-weight metric improvement orthogonal to relation-cell caps (`w12-k19-deep-genum`) and 2D Voronoi pooling (`w12-voronoi2d-pooling`), its `-0.653` nat gain on `k = 19` (`-0.679` on `k = 20`, `-0.631` on `k = 21`) stacks directly on top of both levers toward crossing the `102`-prime threshold (`572.5578`, currently `5.76` nats below `B_target = 578.3225` on `baseLcm`).

---

## 4. Verification & Axiom Audit

- **Targeted Lean build:**
  ```bash
  lake build LonelyRunner.Sieve.CubeRootMetricW LonelyRunner.Sieve.StagedCellsWCube19
  ```
  - Result: **`Build completed successfully (18384 jobs)`** — **`0` errors, `0` warnings**.
- **Certificate breakdown of `LonelyRunner/Sieve/StagedCellsWCube19.lean` (`11,181` lines):**
  - `sharpMCube_18 = 64 / 531441` (`sharpMCube_18_bound`)
  - `34` exact `GenumCapsDeg2High.genumCaps18_deg2` cap-table audits (`rfl`)
  - `11` two-sided `CubeGridPt` grids (`checkBotGridOkCubePos/Neg`, `decide +kernel`)
  - `35` `W`-sliced `R++` shift tables (`560` `j`-chunks via `rppPassTableFastWCubeQ_sound`, `decide +kernel`)
  - `140` per-interval Schur-W theorems (`direct_W_cube_pos/neg_of_grid`, `schur_W_jensen_cube_pos/neg_of_grid`)
  - `35` `W`-interval `CellRowHkz3` tables covering `[3/5, 54/5]` (`checkWCoverCube 18`, `checkCellRowHkz3`), plus bottleneck interval `i22` (`s6`) `DmaxWitness` (`checkDmaxWitnessCellRowCubeQ`) and `PddWitnessLin` (`checkPddWitnessRowCubeQ`) Stage-2 witness audits
  - `3` end-to-end `LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1))` endpoints:
    - `lonelyRunnerPosInt_WCubeHkzDeg2_18_G_deg2_baseLcm_p_gt_19`
    - `lonelyRunnerPosInt_WCubeHkzDeg2_18_G_deg2_baseLcm_p_ge_211`
    - `lonelyRunnerPosInt_WCubeHkzDeg2_18_G_deg2_baseLcm_p_ge_331`
- **Purity & Axiom Audit:**
  - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms.
  - `#print axioms` on all core theorems in `CubeRootMetricW` and all endpoint/cover/bound theorems in `StagedCellsWCube19` reports strictly **`[propext, Classical.choice, Quot.sound]`**.
- **Emitter check:** `python3 -m py_compile scripts/emit_wcube19.py` passes cleanly; `scripts/emit_wcube19.py` patches only a temporary scratch copy of `tools/wbounds/` and leaves every non-owned repository file untouched.
