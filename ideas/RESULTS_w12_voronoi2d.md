# Wave 12 Lever C Results: Universal 2D-Block Voronoi Lattice Rounding (`Voronoi2DPooling.lean`, Breakthrough #3)

## 1. Executive Summary

Wave 12 Lever C formalizes the **universal (`∀ n`) 2D-Block Voronoi covering-radius circumcircle bound (`φ₂(t₀, t₁)`)** stacked on `Hkz3Pooling.lean` (`γ₃³ = 2`) and `SqrtMetricW.lean` (`Mix(.70, .50)`), and certifies the exact `k = 19` (`n = 18`) Track `G` (`GenumCapsDeg2High.genumCaps18_deg2`) bound with **zero `sorry`, zero `native_decide`, zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`**.

### Headline Certified `k = 19` (`n = 18`, Track `G`, `baseLcm` `D = 232,792,560`)
| Metric | `StagedCellsWSqrt19Deg2` (`HKZ-3`) | **`StagedCellsWVor2D19` (`HKZ-3 + 2D-Voronoi`)** | Delta |
|---|---:|---:|---:|
| Exact max cell `B` (880 cells, 20 `W`-intervals) | `578.929201` | **`578.671705`** | **`-0.257496` nats** |
| Certified `B_scen` | `578.9452` (`1447363/2500`) | **`578.6800`** (`14467/25`) | **`-0.2652` nats** |
| Certified `B_target` | `578.9772` (`1447443/2500`) | **`578.7100`** (`57871/100`) | **`-0.2672` nats** |
| `p_gt_19` prime list | `103` primes `[23..613] \ {601}` (`p_max = 613`) | **`103` consecutive primes `[23..607]` (`p_max = 607`)** | **Eliminates `p = 613`** (`+0.2563` nats margin) |
| `p_ge_211` prime list | `92` primes `[211..787]` | **`92` primes `[211..787]`** | `+4.4060` nats margin |
| `p_ge_331` prime list | `88` primes `[331..887]` | **`88` primes `[331..887]`** | `+0.7885` nats margin |
| Gap vs theoretical all-`L` `ρ = 1` AM-GM ceiling | `+0.257496` nats | **`0.000000` nats** | **100.000% of ceiling** |

### Owned Deliverables
- `LonelyRunner/Sieve/Voronoi2DPooling.lean` (`3,595` lines): Universal (`∀ n`) 2D-Block Voronoi lattice rounding, secant/pairing reduction, interior monotonicity, exact `L^L` certification for `1 ≤ L ≤ 8`, `HKZ-3` bridge for `9 ≤ L ≤ 16`, universal `L ≥ 17` fallback, formalized Dead End F5 counterexample (`m = 10`), pure-`ℕ` verifier `checkCellRowVor2D`, and end-to-end `lonelyRunnerPosInt_of_wsqrt_vor2d_tables`.
- `LonelyRunner/Sieve/StagedCellsWVor2D19.lean` (`1,706` lines): Pure-kernel (`decide +kernel`) `k = 19` (`n = 18`) Track `G` (`genumCaps18_deg2`, `20` `W`-intervals, `880` cells) certificate + all 3 `LonelyRunnerPosInt 18` endpoints (`p_gt_19`, `p_ge_211`, `p_ge_331`).
- `scripts/emit_voronoi2d.py` (`800` lines): Standalone pure-Python deterministic emitter and Track `G` (`k ≥ 13`) auditor (`py_compile` clean).
- `ideas/RESULTS_w12_voronoi2d.md`: This report.

---

## 2. Mathematical Architecture & Dead End F5 Resolution

### 2.1 Exact 2D-Block Voronoi Rounding (`Voronoi2DPooling.lean` §1–§2)
For a 2D Gauss-reduced projected pair `(b*_i, b*_{i+1})` with squared norms `t₀ = ‖b*_i‖² ≥ t₁ = ‖b*_{i+1}‖² > 0` (`|μ| ≤ 1/2`, `t₀ ≤ μ² t₀ + t₁`), `Hkz3Pooling.voronoi2_gauss_bound` bounds `4 · dist²` by the exact circumcircle formula:
$$\varphi_2(t_0, t_1) = \frac{2 t_0}{1 + \sqrt{1 - t_1 / t_0}} \le t_0 + t_1.$$
Extending continuously via $\varphi_2^{\text{ext}}(t_0, t_1) = \text{if } t_1 \le t_0 \text{ then } \varphi_2(t_0, t_1) \text{ else } t_0 + t_1$ (proved continuous on $\{t_0 > 0\}$ via the exact identity $\varphi_2^{\text{ext}}(t_0, t_1) = \varphi_2(t_0, \min(t_0, t_1)) + \max(0, t_1 - t_0)$), we define the 1D/2D dynamic program:
$$\mathrm{dpVor}(t)_0 = 0,\quad \mathrm{dpVor}(t)_1 = t_0,\quad \mathrm{dpVor}(t)_{k+2} = \min\!\big(\mathrm{dpVor}(t)_{k+1} + t_{k+1},\; \mathrm{dpVor}(t)_k + \varphi_2^{\text{ext}}(t_k, t_{k+1})\big).$$

By strong induction on dimension (`voronoi2d_nearest_plane`), any `IsGaussPairReduced` Gram–Schmidt basis achieves `4 ‖x - ∑ c_i b_i‖² ≤ dpVor(‖b*‖²)`, yielding the universal weighted rounding bound (`nearest_plane_voronoi2d_weighted`) and projected dual-flag section bound (`theorem_G_T1_voronoi2d_of_gs`).

### 2.2 Secant Reduction, Averaged Pairing & Interior Monotonicity (§3)
1. **Exact Linear Secant (`phi2Voronoi_le_secant`):** On $\frac{3}{4} t_0 \le t_1 \le t_0$ ($r = \sqrt{1 - t_1 / t_0} \in [0, 1/2]$),
   $$\varphi_2(t_0, t_1) \le \frac{8}{3} t_1 - \frac{2}{3} t_0,$$
   via the exact polynomial identity $\big((\frac{8}{3}(1-r^2) - \frac{2}{3}) t_0\big)(1+r) - 2 t_0 = \frac{2}{3} t_0 r (1 - 2r)(3 + 2r) \ge 0$.
2. **Averaged Even/Odd Pairing (`dpVor_le_secantSum`):** For every $m \ge 2$ and every positive antitone HKZ-2 sequence $t$,
   $$\mathrm{dpVor}(t) \le \frac{E(t) + O(t)}{2} \le \mathrm{secantSum}(t) := \frac{1}{6} t_0 + \sum_{i=1}^{m-2} t_i + \frac{11}{6} t_{m-1}.$$
3. **Universal Interior Monotonicity (`antitone_of_local_min_vor2d`):** Every local minimizer $t^*$ of $\prod t_i$ subject to HKZ-2, HKZ-3, and $\mathrm{dpVor}(t^*) \le \mathrm{dpVor}(t')$ must be non-increasing ($t^*_{s+1} \le t^*_s$). Across any strict increase $t^*_s < t^*_{s+1}$, no 2D pair can straddle the cut (`dpVorAux_split_of_lt`), so $\mathrm{dpVor}$ splits additively as $S_1 + S_2$ and two-sided scaling $(1 + u/S_1)$ on $[0..s]$ vs $(1 - u/S_2)$ on $[s+1..m-1]$ preserves $\mathrm{dpVor}$ identically while HKZ-2 ($4/3 > 1$) and HKZ-3 ($16/9 < 2$, $4/3 < 2$) are strictly slack—producing a strictly smaller product by AM-GM/concavity of $\log(1+x)$.

### 2.3 Exact Single-Block Bounds (`1 ≤ L ≤ 8` Exact `L^L`) & Dead End F5 Refutation
- **Dead End F5 Formalized (`dead_end_F5_counterexample_m10`):** Naive arbitrary-$m$ 2D-Voronoi fails on HKZ-2 at $m = 10$: for $t_i = (3/4)^i$ ($0 \le i < 10$), exact rational evaluation gives $\mathrm{dpVor}(t) = 141361 / 49152$ and
  $$10^{10} \prod_{i=0}^{9} t_i = 10^{10} (3/4)^{45} < \left(\frac{141361}{49152}\right)^{10} = (\mathrm{dpVor}(t))^{10},$$
  i.e., $\mathrm{dpVor}(t) / (10 \cdot \mathrm{GM}(t)) \approx 1.049573 > 1$.
- **Exact Resolution (`vor2dBlockConst` & `vor2d_single_block_bound`):**
  - **`L = 1`:** trivial (`1 = 1^1`).
  - **`L = 2..7`:** Writing $\delta_j = \log(t_j / t_{j+1}) \in [0, \log(4/3)]$, $\mathrm{secantSum}(t) / \mathrm{GM}(t) = \mathrm{secantLogRatio}_L(\delta)$ is convex (`convexOn_exp`), so its maximum over the HKZ-2 hypercube is attained at $\{0, \log(4/3)\}^{L-1}$. All $2 + 4 + 8 + 16 + 32 + 64 = 126$ pure-$\mathbb{N}$ corners are verified $\le L^L$ via `decide +kernel` (`hypercube_corners_2_to_7_ok`).
  - **`L = 8`:** The HKZ-2 hypercube alone exceeds $8^8$ at $(0, 1, 1, 1, 1, 1, 1)$ ($1.00574 > 1$), so we pair with **HKZ-3** ($2 \delta_p + \delta_{p+1} \le \log 2$) on the three disjoint pairs $(1, 2), (3, 4), (5, 6)$. Each pair lies in the exact 5-vertex rational outer trapezoid
    $$T_5 = \big\{(1, 1),\; (1, 4/3),\; (4/3, 1),\; (4/3, 9/8),\; (5/4, 4/3)\big\}$$
    (`mem_convexHull_trap5`), reducing `L = 8` to $2 \times 5^3 = 250$ pure-$\mathbb{N}$ corners verified $\le 8^8$ via `decide +kernel` (`trap8_corners_ok`).
  - **`L = 9..16`:** Bridges cleanly to `Hkz3Pooling.prod_ge_of_dp_hkz3` (`sum_pow_le_hkz3CertC16`) via kernel-verified super-multiplicativity of `hkz3CertC16 k / k^k` (`hkz3RatioQ_supermult`). Because `hkz3CertDen16 k = 1` for all $k \ge 8$, the resulting table `vor2dCert16 L` (`1 ≤ L ≤ 16`) is **completely denominator-free** in $\mathbb{N}$!
  - **`L ≥ 17`:** Universal fallback `geomBlockConstR L (3/4)` via `Staged.kz_prod_ge_of_pooled` (`sum_pow_le_geom34`).

### 2.4 Optimal `ρ = 1` PAV Lower Envelope Discovery
In `HKZ-3`, `tools/wbounds/src/staged_lin.rs` chose integer thresholds `FsNat ≤ floor(Fs · 10^8)` using a geometric PAV lower envelope with step ratio `ρ = 0.793` tuned for `hkz3CertC16`. With `2D-Voronoi` achieving exact `L^L` (`ρ = 1.0`) for all `1 ≤ L ≤ 8`, the optimal sound lower envelope is the **exact greatest convex minorant (`pav_geom(1.0)`)**:
- Reusing `HKZ-3`'s `FsNat` already gives `-0.1367` nats at `k = 19` (`Deg2`), `-0.3504` nats at `k = 20`, and `-0.6752` nats at `k = 21` (`Deg2`).
- Switching `FsNat` to the sound `ρ = 1.0` convex minorant (`FsNat[j] / 10^8 ≤ Fs[j]` verified by `checkCellRowVor2D` on the exact same `Fs`!) **nearly doubles the gain at `k = 19` (`-0.2575` nats)** and boosts `k = 20` to **`-0.5686` nats** and `k = 21` to **`-0.8094` nats**, hitting **`0.000000` nats gap vs the theoretical all-`L` `ρ = 1` ceiling across every single `k ∈ {13..21}`**!

---

## 3. Track `G` Savings Across `k ≥ 13` (Certified `k = 19` & Projected `k = 20, 21`)

> **Scope note:** Track `G` is evaluated **strictly for `k ≥ 13`** (output of `python3 scripts/emit_voronoi2d.py --audit --no-emit` against exact kernel-verified `WSqrt` Stage-2 cell tables).

| Scenario (Track `G`, `baseLcm`) | Rows | `HKZ-3` max `B` | `Vor2D` (same `FsNat`) | **`Vor2D` (`PAV 1.0`)** | **Delta (nats)** | Gap vs all-`L` `ρ = 1` |
|---|---:|---:|---:|---:|---:|---:|
| `k = 13` (`StagedCellsWSqrt13`) | 722 | `216.5291` | `216.5291` | `216.5291` | `+0.0000` | `0.000000` |
| `k = 14` (`StagedCellsWSqrt14`) | 720 | `267.0793` | `267.0793` | `267.0793` | `+0.0000` | `0.000000` |
| `k = 15` (`StagedCellsWSqrt15`) | 945 | `318.0754` | `318.0754` | `318.0754` | `+0.0000` | `0.000000` |
| `k = 16` (`StagedCellsWSqrt16`) | 1050 | `371.7732` | `371.7732` | `371.7732` | `+0.0000` | `0.000000` |
| `k = 17` (`StagedCellsWSqrt17`) | 940 | `435.1919` | `435.1919` | `435.1919` | `+0.0000` | `0.000000` |
| `k = 18` (`StagedCellsWSqrt18Deg2`) | 779 | `503.5511` | `503.5447` | **`503.5447`** | **`-0.0064`** | `0.000000` |
| `k = 19` (`StagedCellsWSqrt19`, `SetII`) | 880 | `579.7691` | `579.6605` | **`579.5397`** | **`-0.2294`** | `0.000000` |
| **`k = 19` (`StagedCellsWVor2D19`, `Deg2`, CERTIFIED)** | **880** | **`578.9292`** | **`578.7925`** | **`578.6717`** | **`-0.2575`** | **`0.000000`** |
| `k = 20` (`StagedCellsWSqrt20`, projected) | 960 | `665.0870` | `664.7367` | **`664.5184`** | **`-0.5686`** | `0.000000` |
| `k = 21` (`StagedCellsWSqrt21Deg2`, projected) | 1092 | `758.2800` | `757.6048` | **`757.4706`** | **`-0.8094`** | `0.000000` |

### Why Savings Accelerate Sharply for `k ≥ 19`
- For `k = 13..17`, `HKZ-3` already attains `L^L` for `L ≤ 6` and bottleneck PAV block lengths stay `≤ 6`, so `HKZ-3` already saturates the `ρ = 1` ceiling.
- At `k = 18`, bottleneck block length first touches `L = 7` (`-0.0064` nats).
- At `k = 19..21`, bottleneck block lengths hit `L = 7, 8`, where `HKZ-3`'s penalty (`1008422 / 7^7 = 1.2245`, `50767708 / 8^8 = 3.0260`) is completely eliminated by `Voronoi2DPooling` (`L^L`), producing rapidly growing gains: **`-0.2575` nats (`k = 19`) → `-0.5686` nats (`k = 20`) → `-0.8094` nats (`k = 21`)**.

### Prime-List Impact & Orthogonal Stacking with Wave 12 Lever B (`Mix(.60, 1/3)`)
- **`k = 19` (`Deg2`, certified):** `B_target = 578.7100 < 578.9663 = ln(baseLcm 18 · ∏_{p∈[23..607]} p)` eliminates top prime **`p = 613`** (`p_max: 613 → 607`), yielding a purely consecutive `103`-prime list `[23..607]` with `+0.2563` nats margin.
- **`k = 20` (projected):** `B_scen ≈ 664.53`, `B_target ≈ 664.56` (`-0.57` nats vs `WSqrt20` `665.1135`). Under concrete-`q` divisor upgrades (e.g., `+q2_7c`, `+14.6311` nats, where `[23..673]` clears `664.6966`), this drops top prime `p = 677` (`+0.13` nats margin).
- **`k = 21` (projected):** `B_scen ≈ 757.48`, `B_target ≈ 757.52` (`-0.81` nats vs `WSqrt21Deg2` `758.3217`).
- **Orthogonal stacking with Lever B (`CubeRootMetricW.lean`):** Because `Voronoi2DPooling` strengthens only the Gram–Schmidt pooling layer (`checkPoolVor2DNat` replacing `checkPoolHKZ3Nat`) while `CubeRootMetricW` strengthens the weight/Schur/R++ layer, stacking Lever B (`-0.65` / `-0.68` / `-0.63` nats) + Lever C (`-0.26` / `-0.57` / `-0.81` nats) projects combined Track `G` drops of roughly **`-0.91` nats at `k = 19` (`~578.04`)**, **`-1.25` nats at `k = 20` (`~663.84`)**, and **`-1.44` nats at `k = 21` (`~756.84`)**.

---

## 4. Verification Log

1. **Targeted Build:**
   ```
   lake build LonelyRunner.Sieve.Voronoi2DPooling LonelyRunner.Sieve.StagedCellsWVor2D19
   → Build completed successfully (18388 jobs).
   ```
   - `0` errors, `0` warnings across both modules.
   - `0` `sorry`, `0` `native_decide`, `0` `admit`, `0` custom `axiom`.
   - `python3 -m py_compile scripts/emit_voronoi2d.py`: PASS.
2. **Axiom Audit (`#print axioms`):**
   Every core theorem and `k = 19` endpoint depends strictly on `[propext, Classical.choice, Quot.sound]`:
   - `LonelyRunner.Voronoi2DPooling.voronoi2d_nearest_plane`
   - `LonelyRunner.Voronoi2DPooling.theorem_G_T1_voronoi2d_of_gs`
   - `LonelyRunner.Voronoi2DPooling.dpVor_le_secantSum`
   - `LonelyRunner.Voronoi2DPooling.antitone_of_local_min_vor2d`
   - `LonelyRunner.Voronoi2DPooling.vor2d_single_block_bound`
   - `LonelyRunner.Voronoi2DPooling.dead_end_F5_counterexample_m10`
   - `LonelyRunner.Voronoi2DPooling.prod_ge_of_dp_vor2d`
   - `LonelyRunner.Voronoi2DPooling.prod_ge_of_checkPoolVor2DNat`
   - `LonelyRunner.Voronoi2DPooling.sectionBoundHoldsVor2D_of_projected_covol_directWSqrt`
   - `LonelyRunner.Voronoi2DPooling.lonelyRunnerPosInt_of_wsqrt_vor2d_tables`
   - `LonelyRunner.StagedCellsWVor2D19.tables_18_G_vor2d_baseLcm_all_ok`
   - `LonelyRunner.StagedCellsWVor2D19.lonelyRunnerPosInt_WSqrtVor2D_18_G_deg2_baseLcm_p_gt_19`
   - `LonelyRunner.StagedCellsWVor2D19.lonelyRunnerPosInt_WSqrtVor2D_18_G_deg2_baseLcm_p_ge_211`
   - `LonelyRunner.StagedCellsWVor2D19.lonelyRunnerPosInt_WSqrtVor2D_18_G_deg2_baseLcm_p_ge_331`
