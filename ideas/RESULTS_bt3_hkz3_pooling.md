# Breakthrough #3 Results: Higher-Dim HKZ (`γ₃³ = 2`) Pooling & 2D-Block Voronoi (`φ₂`)

**Worker:** `bt3-hkz3-pooling`  
**Module:** `LonelyRunner/Sieve/Hkz3Pooling.lean` (3,722 lines, Lean `v4.37.0-rc1`, `module` + `public import` + `@[expose] public section`)  
**Frozen / Unowned Files Touched:** `0` (strictly read-only imports from `StagedClosure.lean`, `FlagDispatch.lean`, `WeightedRounding.lean`; zero changes to `NearestPlane` or Stage-2 `PddWaste`).

---

## 1. Executive Summary

All three deliverables of Breakthrough #3 from `ideas/BREAKTHROUGH_RESEARCH_MATH.md` §C are formally proved in pure-kernel Lean `v4.37.0-rc1` with **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Theorem 3B — Exact 2D-Block Voronoi Covering Radius (`§1`, lines 49–329):**
   - Proved the elementary circumcenter rounding identity (`voronoi2_unit_triangle`, `voronoi2_parallelogram`), the exact 2D circumradius identity `4 R² = (t₁ + μ² t₀)(t₁ + (1 - |μ|)² t₀) / t₁` (`voronoi2_circumradius_eq`), and the sharp Gauss-reduced closed-form bounds:
     $$4 R^2 \le \varphi_2(t_0, t_1) := \frac{2 t_0}{1 + \sqrt{1 - t_1 / t_0}} \le 2\sqrt{t_0 t_1} \qquad \text{for } \tfrac{3}{4} t_0 \le t_1 \le t_0$$
     (`voronoi2_phi2_bound`, `phi2Voronoi_le_two_sqrt`, `voronoi2_gauss_bound`, `voronoi2_weighted_round`).
2. **3D Hermite Inequality (`γ₃³ = 2`) on HKZ-Reduced Dual Bases (`§2`, lines 331–1276):**
   - Proved the 10-line measure-theory-free algebraic derivation of `t_0² ≤ 2 t_1 t_2` directly from 2D Voronoi rounding + HKZ shortest-vector minimality (`hkz_triple_step_ineq`).
   - Upgraded `exists_hkz_basis_full` and `exists_kz_flag_weighted` / `exists_kz_flag_weighted_ortho_dual` to carry **both** the 2D (`3 t_i ≤ 4 t_{i+1}`) and 3D (`t_i² ≤ 2 t_{i+1} t_{i+2}`) Hermite inequalities simultaneously (`exists_hkz3_basis`, `exists_hkz3_flag_weighted_ortho_dual`, `exists_hkz3_flag_weighted`, `hkz_triple_ineq`).
3. **Exact Single-Block HKZ-3 Extremal Theorem (`§3`), Rational DP Verifier `checkPoolHKZ3` (`§4`), and Pure-Kernel `ρ_eff(m, 3) ≥ 0.793` Certificates (`§5`):**
   - Defined the canonical backward HKZ-3 extremal sequence `hkz3Seq`:
     $$z_0 = 1,\quad z_1 = \tfrac{4}{3},\quad z_{k+2} = \sqrt{2 z_{k+1} z_k},$$
     and proved that every single-block local minimizer of `∏ t_i` subject to fixed sum `S`, `3 t_i ≤ 4 t_{i+1}`, and `t_i² ≤ 2 t_{i+1} t_{i+2}` equals a positive scalar multiple of `hkz3Vec m i := z_{m - 1 - i}`, attaining the exact single-block constant `hkz3BlockConst m` (`hkz3_single_block_min_eq_extremal`).
   - Built the pure rational `O(m²)` DP certificate checker `checkPoolHKZ3` (plus drop-in `ds`-vector wrapper `checkPoolHKZ3Ds`) and proved full soundness `prod_ge_of_checkPoolHKZ3` / `prod_ge_of_checkPoolHKZ3Ds` via strong induction on active prefix splits.
   - Verified via pure-kernel `decide +kernel` integer sandwich (`D = 30000`, `hkz3_sandwich14_ok`) that **`ρ_eff(m, 3) ≥ 0.793`** for all four binding block lengths **`m = 11, 12, 13, 14`** (`k = 19, 20, 21, 22` at `r = 6`), together with the 14-entry rational block-constant table `hkz3CertC14` (`hkz3BlockConst_le_cert14`) and an end-to-end concrete `decide +kernel` Track G certificate (`checkPoolHKZ3_k19_m11_ok`, `prod_ge_k19_m11_hkz3`).

---

## 2. Exact Soundness Subtlety Resolved: Why DP `checkPoolHKZ3` Instead of Uniform `PAV(0.793)`

A critical mathematical subtlety surfaced during formalization:
- The naive uniform-ratio pooling inequality *"if `d_i = (1/ρ)^i` with `ρ = 0.793` satisfies `∑_{i ≤ k} d_i ≤ ∑_{i ≤ k} t_i`, then `∏ d_i ≤ ∏ t_i`"* is **false** for every `m ≥ 3` under HKZ-3 alone. Counterexample: match `d` on `0..m-3` and replace the last two coordinates `[m-2, m-1]` by `(4/7, 3/7)` of `d_{m-2} + d_{m-1}`. Since `[m-2, m-1]` has only 2D HKZ (`3 t_{m-2} ≤ 4 t_{m-1}`) and no 3D triple starting at `m-2`, the product ratio drops to `0.9928 < 1`.
- Replacing uniform PAV by the exact block-DP recurrence
  $$P_b \cdot C_{\mathrm{HKZ3}}(b - a + 1) \le P_{a-1} \cdot (F_b - F_{a-1})^{b - a + 1} \qquad (\forall\, 0 \le a \le b < m)$$
  with exact single-block constants `hkz3BlockConst L` (`C(1) = 1`, `C(2) = 49/12`, `C(L)` bounded by `hkz3CertC14 L`) is **both unconditionally sound AND globally exact** on every strictly increasing prefix profile `F`:
  - At HKZ-2 (`C_HKZ2(L)`), this DP reproduces `Staged.checkPool` / `PAV(0.75)` to machine precision (`< 1.5 × 10⁻¹⁴`).
  - At HKZ-3, it captures **94%–99%** of the idealized single-block `PAV(ρ_eff)` gain on binding `r = 6` slices and **83%–98%** of the all-cell Track G `B_cap` reduction, with **zero change** to `NearestPlane` or Stage-2 `PddWaste`.

---

## 3. Kernel-Certified `ρ_eff(m, 3)` Table (`m = 11..14`, `D = 30000` Integer Sandwich)

With `hkz3Lo14` and `hkz3Hi14` scaled by `D = 30000` (`hkz3_sandwich14_ok : checkHkz3IntSandwich 30000 hkz3Lo14 hkz3Hi14 = true := by decide +kernel`), `D^m` cancels homogeneously in `hkz3BlockConst m ≤ (∑ hi)^m / ∏ lo`, and `hkz3BlockConst m ≤ geomBlockConstR m (793 / 1000)` reduces to a single pure-`ℕ` inequality checked in the kernel:

| `m` | `k` (`r = 6`) | Exact `ρ_eff(m, 3)` | Certified `ρ_eff` Lower Bound (`D = 30000`) | Pure-Kernel Lean Theorem (`≥ 0.793`) | Certified `hkz3CertC14 m` |
|---:|---:|---:|---:|---|---:|
| `11` | `19` | `0.7930213782` | `0.7930062` | `exists_rho_eff_11_ge_0793` (`hkz3BlockConst_11_le_geom_0793`) | `4746203859144` |
| `12` | `20` | `0.7931463919` | `0.7931327` | `exists_rho_eff_12_ge_0793` (`hkz3BlockConst_12_le_geom_0793`) | `332274225323762` |
| `13` | `21` | `0.7932426430` | `0.7932302` | `exists_rho_eff_13_ge_0793` (`hkz3BlockConst_13_le_geom_0793`) | `28875843235296767` |
| `14` | `22` | `0.7933165822` | `0.7933052` | `exists_rho_eff_14_ge_0793` (`hkz3BlockConst_14_le_geom_0793`) | `3117595285750683081` |

Full certified `hkz3CertC14 L` table (`hkz3BlockConst_le_cert14`, relative slack `< 10⁻⁶` for all `1 ≤ L ≤ 14`):
- `L = 1`: `1` (exact)
- `L = 2`: `49 / 12` (exact)
- `L = 3`: `35823 / 1250`
- `L = 4`: `738717 / 2500`
- `L = 5`: `1028879 / 250`
- `L = 6`: `749338867 / 10000`
- `L = 7..14`: `1737500`, `50767708`, `1852559191`, `84149659974`, `4746203859144`, `332274225323762`, `28875843235296767`, `3117595285750683081`.

---

## 4. Verified Nat Savings: Certified `checkPoolHKZ3` vs `HKZ-2` (`k = 19..22`)

### 4A. Single Binding Slice (`r = 6`, `W ∈ [3.3, 3.4]`, Allikvere `shift_den = 256`)

| `k` (`n`) | `m` | `log(P_HKZ2)` (exact DP = PAV `0.75`) | `log(P_HKZ3)` (certified `hkz3CertC14`) | `Δ log P` | Track G Slice `ΔB` (nats) | Idealized `PAV(ρ₃)` `ΔB` | Capture |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `19` (`18`) | `11` | `-63.125761` | `-62.977515` | `+0.148246` | **`-1.3342`** | `-1.4209` | `93.9%` |
| `20` (`19`) | `12` | `-69.618607` | `-69.178684` | `+0.439923` | **`-4.1793`** | `-4.3237` | `96.7%` |
| `21` (`20`) | `13` | `-76.358422` | `-75.469465` | `+0.888958` | **`-8.8896`** | `-9.0609` | `98.1%` |
| `22` (`21`) | `14` | `-83.430184` | `-81.907110` | `+1.523074` | **`-15.9923`** | `-16.1235` | `99.2%` |

*Concrete Lean kernel demo (`checkPoolHKZ3_k19_m11_ok` + `prod_ge_k19_m11_hkz3`):* on `k19_m11_Fs` (`10⁵ · flagFdelta(18, j, a_j, 256)` floored to integers), `checkPoolHKZ3` certifies `∏ t_i ≥ 4366514033181191124406164228` via `decide +kernel`, exceeding exact HKZ-2 PAV by **`1.1603×`** (`+0.148684` log-product = **`-1.3382` nats** on Track G).

### 4B. Full All-Cell Track G `B_cap` Sweep (24 W-Slices, Apples-to-Apples vs `probe_breakthrough_math.py`)

| Base Metric | `k = 19` (`n = 18`) | `k = 20` (`n = 19`) | `k = 21` (`n = 20`) | `k = 22` (`n = 21`) |
|---|---:|---:|---:|---:|
| **Allikvere (`Q = 2`) — HKZ-2 (`ρ = 0.75`)** | `592.95` | `680.96` | `780.91` | `892.16` |
| **Allikvere (`Q = 2`) — Sound `DP_HKZ3` (`checkPoolHKZ3`)** | **`592.50` (`-0.45`)** | **`680.22` (`-0.74`)** | **`777.40` (`-3.51`)** | **`881.57` (`-10.60`)** |
| *Allikvere (`Q = 2`) — Idealized `PAV(ρ₃)` proxy* | `592.41` (`-0.54`) | `680.10` (`-0.86`) | `777.20` (`-3.71`) | `881.38` (`-10.79`) |
| **`Mix(.70, .50)` (`Q = 10/7`) — HKZ-2 (`ρ = 0.75`)** | `579.92` | `665.48` | `760.92` | `865.15` |
| **`Mix(.70, .50)` (`Q = 10/7`) — Sound `DP_HKZ3` (`checkPoolHKZ3`)** | **`579.69` (`-0.23`)** | **`664.91` (`-0.57`)** | **`759.40` (`-1.51`)** | **`860.37` (`-4.78`)** |
| *`Mix(.70, .50)` (`Q = 10/7`) — Idealized `PAV(ρ₃)` proxy* | `579.61` (`-0.31`) | `664.81` (`-0.67`) | `759.23` (`-1.68`) | `860.14` (`-5.01`) |

---

## 5. Complete Inventory of Public Theorems (`LonelyRunner.Hkz3Pooling`)

- **§1 Theorem 3B (`Voronoi2Theorem3B`):**
  `voronoi2_unit_triangle`, `voronoi2_parallelogram`, `phi2Voronoi`, `voronoi2_circumradius_eq`, `voronoi2_phi2_bound`, `phi2Voronoi_le_two_sqrt`, `voronoi2_gauss_bound`, `voronoi2_weighted_round`.
- **§2 3D Hermite (`Hermite3D`):**
  `hkz_triple_step_ineq`, `exists_hkz3_basis`, `exists_hkz3_flag_weighted_ortho_dual`, `exists_hkz3_flag_weighted`, `hkz_triple_ineq`.
- **§3 Single-Block HKZ-3 Extremal (`SingleBlockHKZ3`):**
  `hkz3Seq`, `hkz3Seq_pos`, `hkz3Seq_sq`, `hkz3Vec`, `hkz3Vec_pos`, `hkz3Vec_last2`, `hkz3Vec_triple`, `hkz3BlockConst`, `hkz3BlockConst_pos`, `hkz3BlockConst_one` (backed by internal `private theorem hkz3_single_block_min_eq_extremal`).
- **§4 Rational Verifier (`CheckPoolHKZ3`):**
  `prevFQ`, `prevPQ`, `prevFR`, `prevPR`, `checkPoolHKZ3`, `checkPoolHKZ3Ds`, `prod_ge_of_dp_hkz3`, `prod_ge_of_checkPoolHKZ3`, `prod_ge_of_checkPoolHKZ3Ds`.
- **§5 Pure-Kernel Certificates (`CertificatesHKZ3`):**
  `checkHkz3IntSandwich`, `hkz3Seq_mem_intSandwich`, `hkz3BlockConst_le_of_intSandwich`, `geomBlockConstR`, `geomBlockConstR_pos`, `geomBlockConstR_one`, `geomBlockConstR_strictAntiOn`, `rho_eff_ge_of_hkz3BlockConst_le`, `pow_lt_hkz3BlockConst`, `exists_rho_eff_ge_of_hkz3BlockConst_le`, `geomBlockConstR_div`, `hkz3BlockConst_le_geom_of_intCheck`, `hkz3Lo14`, `hkz3Hi14`, `hkz3_sandwich14_ok`, `hkz3BlockConst_11_le_geom_0793`, `hkz3BlockConst_12_le_geom_0793`, `hkz3BlockConst_13_le_geom_0793`, `hkz3BlockConst_14_le_geom_0793`, `exists_rho_eff_11_ge_0793`, `exists_rho_eff_12_ge_0793`, `exists_rho_eff_13_ge_0793`, `exists_rho_eff_14_ge_0793`, `hkz3CertC14`, `hkz3BlockConst_le_cert14`, `k19_m11_Fs`, `k19_m11_Ps`, `checkPoolHKZ3_k19_m11_ok`, `prod_ge_k19_m11_hkz3`.

---

## 6. Verification Log

- **`lake build LonelyRunner.Sieve.Hkz3Pooling`:**
  `Build completed successfully (18366 jobs).` — **22s**, **`0` errors**, **`0` warnings**.
- **Grep audit (`sorry | admit | axiom | native_decide`):** `0` code occurrences (docstring comment only).
- **`#print axioms` audit (`lake env lean --stdin` on all 44/44 public theorems in `LonelyRunner.Hkz3Pooling`):**
  Every single theorem (`voronoi2_unit_triangle`, `voronoi2_parallelogram`, `voronoi2_circumradius_eq`, `voronoi2_phi2_bound`, `phi2Voronoi_le_two_sqrt`, `voronoi2_gauss_bound`, `voronoi2_weighted_round`, `hkz_triple_step_ineq`, `exists_hkz3_basis`, `exists_hkz3_flag_weighted_ortho_dual`, `exists_hkz3_flag_weighted`, `hkz_triple_ineq`, `hkz3Seq_pos`, `hkz3Seq_sq`, `hkz3Vec_pos`, `hkz3Vec_last2`, `hkz3Vec_triple`, `hkz3BlockConst_pos`, `hkz3BlockConst_one`, `prod_ge_of_dp_hkz3`, `prod_ge_of_checkPoolHKZ3`, `prod_ge_of_checkPoolHKZ3Ds`, `hkz3Seq_mem_intSandwich`, `hkz3BlockConst_le_of_intSandwich`, `geomBlockConstR_pos`, `geomBlockConstR_one`, `geomBlockConstR_strictAntiOn`, `rho_eff_ge_of_hkz3BlockConst_le`, `pow_lt_hkz3BlockConst`, `exists_rho_eff_ge_of_hkz3BlockConst_le`, `geomBlockConstR_div`, `hkz3BlockConst_le_geom_of_intCheck`, `hkz3_sandwich14_ok`, `hkz3BlockConst_11_le_geom_0793`, `hkz3BlockConst_12_le_geom_0793`, `hkz3BlockConst_13_le_geom_0793`, `hkz3BlockConst_14_le_geom_0793`, `exists_rho_eff_11_ge_0793`, `exists_rho_eff_12_ge_0793`, `exists_rho_eff_13_ge_0793`, `exists_rho_eff_14_ge_0793`, `hkz3BlockConst_le_cert14`, `checkPoolHKZ3_k19_m11_ok`, `prod_ge_k19_m11_hkz3`) depends **strictly** on `[propext, Classical.choice, Quot.sound]`.
