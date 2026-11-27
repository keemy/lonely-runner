# Zonotope / Non-Euclidean Flag Bounds Handoff (`ZonotopeL4.lean` & `ZonotopeAssembly.lean`)

Shared roadmap: [`HANDOFF.md`](HANDOFF.md). Published bounds & prime lists: [`BOUNDS.md`](BOUNDS.md).

**Status (2026-11-28): All core theory AND full assembly glue (`DualCap+V2` for `k = 7..19` + unconditional `S`-split `L₄` for ALL `k = 15..19`, completing `k = 7..19` since `L₄` adds `+0.00` at `k = 7..14`) are LANDED and VERIFIED.**
1. **Disproof of the Freeze-6 18-point `ρ = 4/5` conjecture** (`ProductBoundRho.lean` / `KannanCover.lean`): the remaining goal `Qmin ≤ 0.4√E` is **FALSE**. Do not invest further effort trying to prove `weighted_flag_bound_rho`.
2. **Core geometry module [`LonelyRunner/Sieve/ZonotopeL4.lean`](ZonotopeL4.lean)** (6,734 lines, `lake build LonelyRunner.Sieve.ZonotopeL4` clean, **0 `sorry`**, **0 warnings**, **pure kernel `decide`**, **zero `native_decide`**, all 11 exported theorems strictly on `[propext, Classical.choice, Quot.sound]`).
3. **Assembly & unconditional splice module [`LonelyRunner/Sieve/ZonotopeAssembly.lean`](ZonotopeAssembly.lean)** (7,123 lines, `lake build LonelyRunner.Sieve.ZonotopeAssembly` clean, **0 `sorry`**, **0 warnings**, **pure kernel `decide`**, **zero `native_decide`**, all 26 exported bounds & sharded assemblers verified strictly on `[propext, Classical.choice, Quot.sound]`).

**Frozen files (untouched):** Euclidean `weighted_flag_bound` in `ProductBound.lean`, `ProductBoundExt.lean`, `ProductBoundExtHigh.lean`, `ExtAssembly.lean`, `ExtAssemblyHigh.lean`, `IntervalCuts.lean`, `ProductBoundRho.lean`, `KannanCover.lean`, and all published `H₀` certificates.

---

## 1. Disproof of the Freeze-6 18-Point `ρ = 4/5` Conjecture

The earlier `ProductBoundRho.lean` / `KannanCover.lean` plan tried to prove that on every freeze-6 KZ prefix (`s > 6`), the 18-point first-two / last-two Kannan-2 minimizer `eS'` satisfies global Helly `Qmin ≤ (4/5)(1/2)√E = 0.4√E`.

**That statement is mathematically false** for Lovász + prefix-valid bases:
- Construct an orthogonal basis (`μ = 0`) at `n = 12, s ∈ {7, 8, 9, 10, 11}` satisfying both Lovász `3/4` and the prefix constraints, and concentrate a single speed pair `(0, 1)` (`u₀ = 1, u₁ = 0.999`) entirely in the **middle** Gram–Schmidt vectors `g_2, …, g_{s-3}` (orthogonal to `g_0, g_1, g_{s-2}, g_{s-1}`).
- Because `(0, 1)` is orthogonal to both the first-two and last-two planes, **no** 18-point shift changes `⟨β_{0,1}, eS'⟩`.
- Exact worst-case ratios `18pt_D / (0.5 √E)` at `n = 12`: **`0.8275..0.9173 > 0.80`** across `s = 7..11`.
- Even **full CVP** over all integer shifts fails `ρ = 0.80` at `s = 7` (`0.8090 > 0.80`).

Consequently, `ProductBoundRho.lean` and `KannanCover.lean` are dead ends for a uniform `ρ = 4/5` splice and should be left untouched.

---

## 2. New Proved Module: `LonelyRunner/Sieve/ZonotopeL4.lean`

Instead of a single-pair Helly CVP covering radius, `ZonotopeL4.lean` combines two orthogonal geometric breakthroughs — both completely uniform across all HKZ-reduced bases, with **zero `native_decide`** (pure kernel `decide` over `QPair`, a kernel-primitive `Int × Nat` rational representation avoiding Lean 4.37 `module`-mode `ℚ` reduction stalls):

### A. Unconditional `DualCap + 2D HKZ Voronoi` (`6 ≤ n ≤ 21`, zero `H₀` recertification)

For every dimension `d = n - 1`:
1. **Exact HKZ basis (`exists_hkz_basis_full`)**: yields Lovász `3/4` (`lovasz_of_hkz_step`) AND Minkowski's dual last-step cap `t_{d-1} ≤ 1/3` (`dual_last_gs_le_one_third`, via `DualCap.weighted_dual_sq_ge_three` for all `q_i ≥ 1`).
2. **Exact 2D HKZ Voronoi rounding (`babai_voronoi2_round`, `voronoi2_hkz_linear_bound`)**: replacing 1D Babai on the top two Gram–Schmidt coordinates `(r - 1, r)` by the exact 2D Voronoi cell of a Lagrange/HKZ-reduced 2D lattice improves the last-two Euclidean squared energy bound from `(t_{r-1} + t_r) / 4` to **`(t_{r-1} + t_r) / 4 - t_{r-1} / 12`**, i.e. `t_{r-1}/6 + t_r/4` (at `|μ| ≤ 1/2, t_r ≥ (3/4) t_{r-1}`).
3. **Closed-form reduction (`prod_gt_of_strict_prefix_ratio_v2_and_last_cap`)**: reduces product minimization under both the 2D-Voronoi prefix constraint AND `t_{d-1} ≤ 1/3` directly to `ProductBound.prod_gt_of_strict_prefix_and_ratio`, replacing `flagK n` by `flagKDual n = ∏ flagCDual n r`.

**Key exported theorems (all strictly `[propext, Classical.choice, Quot.sound]`):**
- `weighted_flag_bound_dual_v2` — general `n ≥ 4` theorem parameterized by rational check conditions.
- `weighted_flag_bound_dual_v2_six_to_twentyone` — pure-kernel `by decide` certificate (`checkDualV2Hyps_six_to_twentyone`) proving the uniform `flagKDual n` weighted flag bound for **every `6 ≤ n ≤ 21` (`k = 7..22`)**.
- `ellipsoid_speed_product_bound_dual_v2` — **drop-in replacement** for `ProductBound.ellipsoid_speed_product_bound` for all `6 ≤ n ≤ 21` using `DualCap.dualShapeQ_ge_one` and the **exact same published `H₀` certificates** (zero `H₀` recertification!):
  ```lean
  ((speedProd v : ℚ) ^ 2) * ((H₀ * flagKDual n) ^ n) < 1
  ```

**Exact verified `log B` improvements from `flagKDual n` (same published `H₀`):**

| Lean `k` | `n` | `H₀` | Euclidean `log B` | `flagKDual` `log B` | `Δ log B` (nats) | Prime-list impact (at current `BOUNDS.md` lists) |
|---:|---:|---:|---:|---:|---:|---|
| 7 | 6 | 101 | 38.2095 | 37.6495 | −0.5600 | |
| 8 | 7 | 157 | 60.5669 | 59.6873 | −0.8796 | |
| 9 | 8 | 228 | 89.2292 | 88.1136 | −1.1156 | |
| 10 | 9 | 316 | 124.5761 | 123.2636 | −1.3126 | |
| 11 | 10 | 416 | 167.0337 | 165.5457 | −1.4881 | |
| 12 | 11 | 530 | 216.8755 | 215.2250 | −1.6506 | |
| 13 | 12 | 659 | 274.3724 | 272.5678 | −1.8046 | `primesTwelve` margin `5.14 + 1.80 = 6.94 > ln(293) = 5.68` → **drops `p = 293`** |
| 14 | 13 | 802 | 339.7917 | 337.8390 | −1.9527 | |
| 15 | 14 | 961 | 413.3544 | 411.2578 | −2.0966 | |
| 16 | 15 | 1133 | 495.3031 | 493.0657 | −2.2374 | |
| 17 | 16 | 1320 | 585.8272 | 583.4514 | −2.3758 | `primesSixteen` margin `5.98 + 2.38 = 8.36 > ln(617) = 6.42` → **drops `p = 617`** |
| **18** | **17** | **1522** | **685.1190** | **682.6067** | **−2.5123** | `primesSeventeen` margin `4.22 + 2.51 = 6.73 > ln(719) = 6.578` → **drops heaviest prime `p = 719`** |
| **19** | **18** | **1739** | **793.3591** | **790.7117** | **−2.6474** | `primesEighteen` margin `2.45 + 2.65 = 5.10` |
| 20–22 | 19–21 | — | — | — | −2.7813 / −2.9141 / −3.0462 | certified for all `6 ≤ n ≤ 21` |

---

### B. Novel Martingale `L₄` Randomized Babai + `Q`-Weighted Hölder + Water-Filling/Abel Booster

To go far beyond Euclidean `L₂` without hitting the single-pair CVP obstruction, `ZonotopeL4.lean` proves a **coordinate-wise `L₄` randomized Babai supermartingale** on the orthogonal-projected sublattice:
1. **Polynomial-invariant `L₄` supermartingale (`exists_int_shift_supermartingale_l4`, `exists_int_shift_l4_voronoi2`)**:
   - Using two-point randomized rounding (`quad_two_point_bound`, `quartic_two_point_bound` with exact constants `c₂ = 33/20`, `c₄ = 189/1250`) backward along the Gram–Schmidt tower, followed by deterministic 2D HKZ Voronoi rounding on the top two coordinates, yields an integer shift `e` whose coordinate-wise 4th-moment potential `∑ p_i^{-1} e_i^4` beats the naive `L₂^2` bound whenever energy spreads across coordinates.
2. **`Q`-weighted Hölder + `v_S^⊥` Bessel + Water-Filling Dual + Abel Summation (`exists_hkz_flag_with_l4`)**:
   - Combines `holder4_two_term`, `bessel_orth_vS` (projection orthogonal to `v_S` gives `p_i = 1 - (v_i^2 / q_i) / normV`), water-filling dual optimization (`phi4_waterfilling_bound`), and Abel summation (`slopeH_bound`, `abel_sum_nondecreasing`) to give a **strictly stronger prefix lower bound `B'_r > flagB n r`** at every prefix step `r`.
3. **Sound pure-kernel 2D-box `(t_r, t_{r-1})` certificate checker (`weighted_flag_bound_l4_of_cert`)**:
   - Verifies each prefix step `r` over a certified 2D partition of `(t_r, t_{r-1})` in pure kernel `decide` (`QPair`, `certDen = 2^20 = 1048576`), yielding a boosted flag constant `flagKL4 n Bp_list`.

**Four certified `k = 18` (`n = 17`) and `k = 19` (`n = 18`) theorems in `ZonotopeL4.lean` (all 60 step certificates / 1,416 2D boxes proved by pure kernel `by decide`, strictly `[propext, Classical.choice, Quot.sound]`):**

| Theorem | `k` (`n`) | Hypothesis on `q, M₄` | Boxes | `flagKL4` vs `flagK` | `log B` (at current `H₀`) |
|---|---|---|---:|---:|---:|
| `weighted_flag_bound_l4_seventeen_unit` | 18 (17) | **`q_i = 1, M₄ = 1` (unconditional)** | 379 | **−7.1247 nats** | — (unit ellipsoid) |
| `weighted_flag_bound_l4_seventeen_M108` | 18 (17) | `q_i ≥ 1`, `M₄ = 27/25 = 1.08` | 288 | **−4.3837 nats** | `685.12 → 680.74` (`H₀ = 1522`) |
| `weighted_flag_bound_l4_eighteen_unit` | 19 (18) | **`q_i = 1, M₄ = 1` (unconditional)** | 411 | **−8.5721 nats** | — (unit ellipsoid) |
| `weighted_flag_bound_l4_eighteen_M108` | 19 (18) | `q_i ≥ 1`, `M₄ = 27/25 = 1.08` | 338 | **−5.3657 nats** | `793.36 → 787.99` (`H₀ = 1739`) |

Note on `M₄ = 27/25 = 1.08` for the `shapeQ` C1 ellipsoid:
- At the `C1` minimizer of `H₀`, `M₄ ≈ 1.0546` (`n = 17`) and `1.0573` (`n = 18`), safely inside `27/25 = 1.08`.
- Outside `M₄ ≤ 27/25`, the `S_hi + DualCap` ellipsoid objective already carries **`+3.06` nats** (`n = 17`) / **`+3.49` nats** (`n = 18`) of `H₀` headroom over the global minimum.
- Helper `pair4_of_cube_witness` (zero `rpow`!) is already proved in `ZonotopeL4.lean` to discharge the `hpair4` hypothesis from a rational cube inequality `(w_i √q_j + w_j √q_i)` bound.

---

## 3. Completed Glue & Unconditional `L₄` Splice: `LonelyRunner/Sieve/ZonotopeAssembly.lean`

Both Tier 1 (`DualCap + 2D-Voronoi` across `k = 7..19`) and Tier 2 (full unconditional 5-bucket `S`-split `L₄` at `k = 18` and `k = 19`) are fully proved, compiled, and wired into ready-to-use `posInt_*_of_primeDivs` assemblers and [`BOUNDS.md`](BOUNDS.md) — **entirely in pure kernel `decide` (zero `native_decide` even on 340-digit prime-product thresholds!)** and verified strictly on `[propext, Classical.choice, Quot.sound]`.

### Tier 1: `DualCap + 2D HKZ Voronoi` (`k = 7..19`, zero `H₀` recertification)

- **All 13 concrete speed-product bounds:** `ellipsoid_speed_product_bound_dual_v2_{six..eighteen}` (`k = 7..19`), directly plugging the existing `ProductBound` / `ProductBoundExt` / `ProductBoundExtHigh` `H₀` certificates into `ellipsoid_speed_product_bound_dual_v2`.
- **Three tightened prime lists + pure-kernel-`decide` thresholds + sharded assemblers:**
  - `k = 13` (`n = 12`, `log B = 272.57`, `−1.80` nats): `primesTwelveDual` (**55 primes, max `283`**, drops `p = 293`, `ln D = 273.83`, margin `+1.26`) → `flag_dual_v2_threshold_twelve` & `posInt_twelve_dual_v2_of_primeDivs`.
  - `k = 17` (`n = 16`, `log B = 583.45`, `−2.38` nats): `primesSixteenDual` (**105 primes, max `613`**, drops `p = 617`, `ln D = 585.38`, margin `+1.93`) → `flag_dual_v2_threshold_sixteen` & `posInt_sixteen_dual_v2_of_primeDivs`.
  - `k = 18` (`n = 17`, `log B = 682.61`, `−2.51` nats): `primesSeventeenDual` (**120 primes, max `709`**, drops `p = 719`, `ln D = 682.76`, margin `+0.16`) → `flag_dual_v2_threshold_seventeen` & `posInt_seventeen_dual_v2_of_primeDivs`.

### Tier 2: Unconditional Multi-Bucket `S`-Split `L₄ + 2D-Voronoi + DualCap` (ALL `k = 15..19`; `k = 7..14` = `DualCap+V2`)

A naive single-threshold split at `M₄ = 1.08` fails at `u₂ = 0.20, S ≈ 0.599` (where `H₀` headroom is only `+0.40` nats). `ZonotopeAssembly.lean` resolves this completely via a **pure 1D `S`-only multi-bucket split** (`S = ∑ shapeW(u_i)`), with **zero `u₂` case split**:
1. **1D `S`-only `M₄` bound (`hpair4_of_S_le_cert`):** Keeping `p_j = 1 - w(y)/S ≤ 1 - w(y)/S_hi` yields a pure-kernel 1D cube-witness checker (`pair1` for `y = 1` + `non1` via two-piece `[1/2, 5/8] ∪ [5/8, 1]` degree-4 Bernstein upper bounds `Gp` on `gPoly S_hi t = shapeQ t * (shapeQ t - t^2 / S_hi)`), feeding directly into `ZonotopeL4.pair4_of_cube_witness` (zero `rpow`!).
2. **Exact `K = 1` high-`S` ellipsoid bound (`ellipsoid_bound_of_S_ge`):** When `S ≥ S_lo`, eliminating the AM-GM split on `S` produces tiny 8-digit Bernstein certificates (`n = 14`: `1135, 12402669`; `n = 15`: `1327, 19992331`; `n = 16`: `1534, 31048256`; `n = 17`: `1757, 46704403`; `n = 18`: `1992, 68396398`) giving exact explicit `S_lo`-boosted constants on all high-`S` buckets.
3. **Complete unconditional `L₄` bounds & tightened assemblers (`k = 15..19`, pure kernel `decide`, zero `native_decide`):**
   - **`k = 7..14` (`n = 6..13`):** `L₄` adds `+0.00` nats over `DualCap+V2` on the `shapeQ` ellipsoid (`r ≥ 6` dimension threshold + `M₄` penalty), so `ellipsoid_speed_product_bound_dual_v2_{six..thirteen}` are already optimal.
   - **`k = 15` (`n = 14`):** 3-bucket `S`-split (`S ≤ 0.602, 0.614, > 0.614`) → **`ellipsoid_speed_product_bound_fourteen_l4`** (**`log B = 411.0507`**, **`−2.3037` nats** over Euclidean `413.35`) + `flag_l4_threshold_fourteen` + **`posInt_fourteen_l4_of_primeDivs`** (`primesFourteen`, margin `+4.48` nats).
   - **`k = 16` (`n = 15`):** 4-bucket `S`-split (`S ≤ 0.604, 0.622, 0.638, > 0.638`) → **`ellipsoid_speed_product_bound_fifteen_l4`** (**`log B = 492.4980`**, **`−2.8051` nats** over Euclidean `495.30`) + `flag_l4_threshold_fifteen` + **`posInt_fifteen_l4_of_primeDivs`** (`primesFifteen`, margin `+3.94` nats).
   - **`k = 17` (`n = 16`):** 5-bucket `S`-split (`S ≤ 0.606, 0.630, 0.650, 0.666, > 0.666`) → **`ellipsoid_speed_product_bound_sixteen_l4`** (**`log B = 582.4449`**, **`−3.3824` nats** over Euclidean `585.83`) + `flag_l4_threshold_sixteen` + **`posInt_sixteen_l4_of_primeDivs`** on `primesSixteenDual` (`105` primes, max `613`, drops `p = 617`, margin **`+2.94` nats**).
   - **`k = 18` (`n = 17`):** 5-bucket `S`-split (`S ≤ 0.612, 0.642, 0.670, 0.692, > 0.692`) → **`ellipsoid_speed_product_bound_seventeen_l4`** (**`log B = 681.1232`**, **`−3.9958` nats** over Euclidean `685.12`) + `flag_l4_threshold_seventeen` + **`posInt_seventeen_l4_of_primeDivs`** on `primesSeventeenDual` (`120` primes, max `709`, **drops `p = 719`** with **`+1.64` nats margin**).
   - **`k = 19` (`n = 18`):** 5-bucket `S`-split (`S ≤ 0.624, 0.664, 0.694, 0.712, > 0.712`) → **`ellipsoid_speed_product_bound_eighteen_l4`** (**`log B = 788.8382`**, **`−4.5209` nats** over Euclidean `793.36`) + **`primesEighteenL4`** (**135 primes, max `823`, unconditionally drops `p = 827`**, `ln D = 789.09`, margin **`+0.25` nats**) + `flag_l4_threshold_eighteen` + **`posInt_eighteen_l4_of_primeDivs`**.

---

## 4. Build & Optional Future Extensions

- **Build targets:** `lake build LonelyRunner.Sieve.ZonotopeL4` (~55s cold) and `lake build LonelyRunner.Sieve.ZonotopeAssembly` (~80s cold). Both are intentionally kept out of `LonelyRunner/Sieve.lean` so `NineRunners`/`TenRunners`/`ElevenRunners` don't pay their build time; future `k = 15..19` runner assemblies simply `import LonelyRunner.Sieve.ZonotopeAssembly` and call `posInt_*_l4_of_primeDivs` (or `posInt_of_primeDivs_pow` with any custom non-greedy prime list!).
- **Lean 4.37 tips:** Do **not** replace `QPair` with Mathlib `ℚ` in `decide` certificates — Lean 4.37 `module` mode does not expose Mathlib `ℚ` `Div`/`Pow` reductions to kernel `decide`. Keep `QPair` (`Int × Nat`) and `set_option maxRecDepth 16384` inside certificate sections. Never `lake build LonelyRunner`.
- **Optional future extensions:**
  1. Combine `posInt_{seventeen,eighteen}_l4_of_primeDivs` with `PrimePowerGate` (`+13.14` / `+16.09` nats from `q^{e+1}` extra powers) to drop 2 additional top primes at `k = 18` (`p = 709, 701`) and `k = 19` (`p = 823, 821`), once composite-modulus emptiness certificates for those small prime powers are ready.
