# Campaign A Frontier Audit & Ranked Nat-Budget Waterfall: Shaving 5.0–10.0+ Additional Analytic Nats (`k = 18, 19, 20, 21`, Track `G`)

**Author:** `a1-frontier-audit`  
**Scope:** Strictly **Track `G`** (`k ≥ 13`, focus `k = 18, 19, 20, 21` ⇔ `n = 17, 18, 19, 20`) post-Wave-12 stacked baseline (`Mix(.60, 1/3)` [`CubeRootMetricW.lean`](../LonelyRunner/Sieve/CubeRootMetricW.lean) + `Voronoi2DPooling.lean` `ρ = 1` + `GenumCapsDeg2High` / `RelationCapsDeg2.genumCaps17_deg2`). Analytic `log B` cuts are strictly separated from `+PP` / `+Cherry` bonus nats.  
**Reproducible Scripts (`python3 -m py_compile` clean, single-threaded, read-only on Lean/Rust/fleet):**
- [`scripts/audit_campaign_a_frontier.py`](../scripts/audit_campaign_a_frontier.py) — Exact calibrated post-Wave-12 frontier audit.
- [`scripts/probe_campaign_a_levers.py`](../scripts/probe_campaign_a_levers.py) — Falsification-first probes for Levers 1–5, separate-track `+PP` gates, and stacked Nat-Budget Waterfall.

---

## 1. Executive Summary & Strict GO / NO-GO Scorecard

### Key Findings
1. **Why Wave 12 Alone Hits a Wall at `r = 7` (`-2.24` to `-4.45` nats below peak):**
   On `Mix(.60, 1/3) + Vor2D + GenumCapsDeg2High`, the `r = 7` `scCap` wall (`(7, 10) = 517,270` and `(7, 11) = 660,861`) sits only **`-4.45` nats (`k=19`)**, **`-3.17` nats (`k=20`)**, and **`-2.24` nats (`k=21`)** below the current `r = 6` peak (`-7.68` nats at `k=18`). Even driving every `r = 5, 6` cell to `0` cannot reach `5.0+` nats on `k = 19..21` without **both** universal analytic upgrades (lowering *all* ranks simultaneously) **and** shattering the `r = 7` `scCap` wall.
2. **Three Zero-Enumeration Universal Breakthroughs Discovered (All Back-Port to `k = 12..17`):**
   - **Lever 2B — `R++` `k = n` Concavity Fix (`CubeRootMetricW.lean:644`, 10-line Lean fix!):** `rppRadWCubeQ` still contains the legacy `if k = n then (5/3) * n * min(ρ, j)` shortcut from before `W`-slicing existed, throwing away `~25%` of `F_1 = 4 r_1²` on the #1 binding `R++` constraint (`j = 1, s = 0, k = n, ρ = 2`). Applying existing `sum_speedWeightCube_le_card_mul_of_avg` (`Q_F(k = n) ≤ 5/3 + (n - 1) q_cube((W_hi - 3/5)/(n - 1))`, `∑ h_i ≤ min(ρ - 1, j)`) delivers **`-0.68 / -0.73 / -0.79 / -0.84` FREE universal analytic nats** (`k = 18..21`, Stage-2 CLOSED).
   - **Lever 2A — Exact / Calculus `H_W` (Eliminating `target_g = 40` `CubeGridPt` Discretization Slack):** Calibration against [`StagedCellsWCube19.lean`](../LonelyRunner/Sieve/StagedCellsWCube19.lean) exposed that 40-point piecewise-constant `CubeGridPt` boxes lose `0.42%` per factor (`× 17..19` factors × `n/2`), costing **`-0.53 / -0.59 / -0.66 / -0.74` FREE universal analytic nats** (`k = 18..21`; `target_g = 160` already recovers `89%`, and a 1-variable stationary-point calculus bound recovers `100%` in `O(1)` kernel time!).
   - **Lever 3C — NEW Spectral-Cone (`λ₁, λ₂`) Multi-Vector Gram-Determinant Cap (`|S| = 3, 5`, Zero Enumeration!):** Inside [`RelationCapsCore.lean`](../LonelyRunner/Sieve/RelationCapsCore.lean), `r6_count_odd` replaces all `r` eigenvalues of normalized Gram matrix `M = D^{-1/2} G D^{-1/2}` by the single smallest eigenvalue `λ_min` (`13,600×` determinant slack!). Using the exact spectral decomposition `M ⪰ λ₁ u₁ u₁ᵀ + λ₂ (I - u₁ u₁ᵀ)`, every odd combination `y = D^{1/2} c / √w` with `‖y‖² > 1` must lie in the narrow rank-1 cone `(u₁ · y)² ≥ (λ₂ ‖y‖² - 1) / (λ₂ - λ₁)` whenever `λ₂ > 1/‖y‖²`, capping weight-3 combinations sharply and limiting weight-5 combinations to **`≤ 1` pair (`±c`)** by spherical packing (`cos²(θ/2) = 0.90 < 0.963`). This **shatters `scCap` with zero enumeration**:
     - **`(6, 11)`**: `56,178 → 34,190` (`n=17`), `40,127 → 29,413` (`n=18`, beats `GenumCapsExtra` `36,249`!), `36,220 → 27,698` (`n=19`, beats `genumCaps19` `31,799` for an immediate **`-0.73` nats** at `k=20`!), `36,220 → 24,798` (`n=20`, beats Wave 9 `deg2` `27,999`!).
     - **`(7, 10)`**: `660,861 → 371,829` (`n=17`, `-43.7%`), `517,270 → 307,707` (`n=18`, `-40.5%`), **`517,270 → 298,371`** (`n=19, 20`, **`-42.3%`, `-5.23` to `-5.50` cell nats!**).
     - **`(7, 11)`**: `807,719 → 454,458` (`n=17`), `660,861 → 376,087` (`n=18`), **`660,861 → 371,829`** (`n=19, 20`, **`-43.7%`, `-5.46` to `-5.75` cell nats!**).
     - **`(8, 10)`**: `4,655,428 → 2,686,337 / 2,685,333` (`-42.3%`, **`-5.23` to `-5.50` cell nats!**).
3. **Combined Path to 5.4–9.7+ Analytic Nats (100% Stage-2 CLOSED):**
   - **Zero-Enumeration Universal Stack (`S0 → S4`):** **`-1.45 / -1.56 / -2.46 / -1.93` nats** across `k = 18..21` while clearing `4.7–5.5` nats of headroom above the `r = 7` `scCap` wall.
   - **Wave 14 Target (`S5`, + Deep `r = 5, 6` & `0`-orbit `(7, 9)` `lr-genum` / SOS):** **`-7.08 / -5.58 / -5.40 / -6.97` analytic nats** (`k = 19` hits **`572.38 < 572.5578`**, crossing the `102`-prime threshold on `baseLcm` with **zero PP gates**!).
   - **Campaign A Stretch (`S6`, deeper `r = 5, 6, 7` `genum`/SOS):** **`-9.68 / -7.69 / -8.09 / -9.46` analytic nats** (`100%` Stage-2 CLOSED).

### Strict GO / NO-GO Classification Table

| Lever | Description | `k=18` | `k=19` | `k=20` | `k=21` | Stage-2 `FP_mgn` | Back-Port `k=12..17` | Verdict |
|---|---|---:|---:|---:|---:|---:|:---:|:---:|
| **Lever 2B** | **`R++` `k = n` Concavity Fix** (`CubeRootMetricW.lean:644`) | **`-0.68`** | **`-0.73`** | **`-0.79`** | **`-0.84`** | `-5.0..-2.8` (CLOSED) | **YES (∀n)** | **GO (P0)** |
| **Lever 2A** | **Exact / Calculus `H_W`** (eliminates `g = 40` grid slack) | **`-0.53`** | **`-0.59`** | **`-0.66`** | **`-0.74`** | `-5.8..-8.2` (CLOSED) | **YES (∀n)** | **GO (P0)** |
| **Lever 3C** | **Spectral-Cone (`λ₁, λ₂`, `|S|=3,5`) Algebraic `scCap`** | `0.00`* (`r7: -4.9`) | `0.00`* (`r7: -4.7`) | **`-0.73`** (`r7: -5.2`) | `0.00`* (`r7: -5.5`) | `-4.9..-2.9` (CLOSED) | **YES (∀n)** | **GO (P0 — Unlocks `r=7`!)** |
| **Lever 4** | **Deep `lr-genum` + `deg3`/Putinar SOS (`r = 5, 6` & `(7,9)`)** | **`-5.64`** | **`-4.02`** | **`-2.94`** | **`-5.04`** | `-5.6..-0.75` (CLOSED) | `0`-orbit transfers! | **GO (P1)** |
| **Lever 2C/D** | **Finer `R++` (`M=2048`), `Q=1024`, Fine `1/80` `W`-slices** | `-0.23` | `-0.25` | `-0.28` | `-0.36` | `-5.0..-2.9` (CLOSED) | YES (emitter only) | **GO (P2 — bundled w/ 2A+2B)** |
| **Lever 5C** | **`W`-Coupled `PddWaste` `∏_{i∈R} q(u_i)`** (safety booster) | `0.00` | `0.00` | `0.00` | `0.00` | **`+0.2..+0.5` safer** | YES (∀n) | **GO (P2 — Stage-2 margin)** |
| **Lever 3B** | Fischer support-`|S|` eigenvalue bound (subsumed by 3C) | `0.00` | `0.00` | `-0.41` | `0.00` | CLOSED | YES | **SUBSUMED BY 3C** |
| **Lever 1** | New concave-in-`w` metrics beyond `Mix(.60, 1/3)` (`31` tested) | `-0.17` | `-0.11` | `-0.16` | `-0.18` | `α<1/3` hits `FP-WALL` | — | **NO-GO (`<0.2` nats)** |
| **Lever 2E / 5A** | Joint `(W, S₂)` / higher-moment `H_W` dual (`∑u⁴, ∑w²`) | `-0.08` | `-0.09` | `-0.11` | `-0.14` | — | — | **NO-GO (`<0.15` ceiling)** |
| **Lever 3A** | `𝔽₂` `codim ≥ 2, 3` `w = 3` caps alone | `<0.01` | `<0.01` | `<0.01` | `<0.01` | — | — | **NO-GO (`j₃=0` on `r=7`)** |
| **Lever 5B** | Global non-`ℤ^L` projected dual-lattice covolume gap | `0.00` | `0.00` | `0.00` | `0.00` | — | — | **NO-GO (fails on hierarchical `u`)** |

*\*Note on Lever 3C: Standalone overall impact on `k = 18, 19, 21` is `0.00` only because `r = 5, 6` cells currently sit above `r = 7`, while `SpecCone` immediately cuts `(6, 11)` on `k = 18..21` (delivering `-0.73` nats immediately on `k = 20`) and drops `(7, 10)` & `(7, 11)` by `-4.7` to `-5.75` cell nats, which is **mandatory** to unlock `5.0–9.7` nats in Lever 4.*

---

## 2. Exact Post-Wave-12 Frontier Audit (`Mix(.60, 1/3)` + `Vor2D` + `GenumCapsDeg2High`)

### 2.1 Calibration Against Kernel-Verified Lean 4 Certificates (`scripts/audit_campaign_a_frontier.py --calibrate`)

| Benchmark | Model (`audit_campaign_a_frontier.py`) | Lean Kernel Certificate | Diff (nats) | Exact-`H_W` Model | Exposed `H_W` Grid Slack |
|---|---:|---:|---:|---:|---:|
| `k = 19` `WCube + HKZ-3` (`1/40 W`, `g = 40`) | `578.2487` | `578.2923` ([`StagedCellsWCube19.lean`](../LonelyRunner/Sieve/StagedCellsWCube19.lean)) | **`-0.0436`** | `577.6665` | **`-0.5822` nats** |
| `k = 19` `WSqrt + Vor2D` (`1/20 W`, `g = 32`) | `578.7481` | `578.6717` ([`StagedCellsWVor2D19.lean`](../LonelyRunner/Sieve/StagedCellsWVor2D19.lean)) | **`+0.0764`** | `578.1074` | **`-0.6407` nats** |
| `k = 21` `WCube + HKZ-3` (`1/40 W`, `g = 40`) | `757.6035` | `757.6497` (`emit_wcube19.py` exact Rust probe) | **`-0.0462`** | `756.8606` | **`-0.7429` nats** |

### 2.2 Post-Wave-12 Stacked Summary (`Mix(.60, 1/3)` + `Vor2D ρ = 1`, `M = 512`, `Q = 256`, `1/40 W`, `g = 40`)

| `k` (`n`) | `WCube+HKZ3` (`g40`) | **`WCube+Vor2D` (`g40` Base)** | `Vor2D` Δ | Gap vs all-`L` `ρ=1` | `FP_mgn` (Binder `(j,k,e)`) | Binding `L_max` | Global `L_max` (`# L ≥ 9`) | Peak Cell @ `[W_lo, W_hi]` |
|---:|---:|---:|---:|---:|---|---:|---:|---|
| **18 (`17`)** | `502.851` | **`502.8444`** | `-0.006` | **`0.000000`** | **`-6.294`** `(1, 14, 3)` | `2` | `2` (`0` `L ≥ 9`) | `(5, 7)` `deg2` @ `[1.350, 1.375]` |
| **19 (`18`)** | `578.249` | **`577.9684`** | `-0.280` | **`0.000000`** | **`-6.733`** `(1, 15, 3)` | `2` | `2` (`0` `L ≥ 9`) | `(6, 10)` `deg2` @ `[1.425, 1.450]` |
| **20 (`19`)** | `664.372` | **`663.7993`** | `-0.573` | **`0.000000`** | **`-9.024`** `(1, 16, 3)` | `2` | `10` (`46` `L ≥ 9`, all `>20` nats below peak) | `(6, 11)` `genum` @ `[1.325, 1.350]` |
| **21 (`20`)** | `757.604` | **`756.7771`** | `-0.826` | **`0.000000`** | **`-8.834`** `(1, 17, 3)` | `2` | `11` (`460` `L ≥ 9`, all `>11` nats below peak) | `(6, 10)` `genum` @ `[1.425, 1.450]` |

**Explicit `L ≥ 9` PAV Block-Length Verification:**
- On `k = 18` and `k = 19`: **ZERO** `L ≥ 9` blocks occur anywhere (`global L_max = 2`).
- On `k = 20` (`46` occurrences, `global L_max = 10`, e.g., `(6, 18)` at `W = [6.0, 7.0]` `B = 643.26`, `-20.5` nats below peak) and `k = 21` (`460` occurrences, `global L_max = 11`, e.g., `(6, 17)` at `W = [1.425, 1.450]` `B = 745.52`, `-11.25` nats below peak): **every single `L ≥ 9` block sits `> 11` nats below peak**, and **binding `L_max = 2` (`gap vs all-L ρ = 1 ceiling = 0.000000` nats across all `k = 18..21`)**! Extending `Voronoi2DPooling` to `L = 9` therefore yields **`0.0000` nats** for `k ≤ 21`.

### 2.3 Exact Per-Rank Floors (`r = 0..11`, Post-Wave-12 `WCube+Vor2D`, `g = 40`)

| Rank `r` | Status (`Track G`) | `k = 18` Peak (`Δ`, cell, src) | `k = 19` Peak (`Δ`, cell, src) | `k = 20` Peak (`Δ`, cell, src) | `k = 21` Peak (`Δ`, cell, src) |
|---:|---|---|---|---|---|
| `0` | *Eliminated (`rieszDelta`)* | `536.73` (`+33.89`, `(0,17)` ref) | `619.25` (`+41.28`, `(0,18)` ref) | `708.46` (`+44.66`, `(0,19)` ref) | `804.38` (`+47.61`, `(0,20)` ref) |
| `1` | *Eliminated (`rieszDelta`)* | `534.00` (`+31.15`, `(1,2)` ref) | `616.35` (`+38.38`, `(1,2)` ref) | `705.36` (`+41.56`, `(1,2)` ref) | `801.06` (`+44.28`, `(1,2)` ref) |
| `2` | *Eliminated (`rieszDelta`)* | `528.03` (`+25.19`, `(2,3)` ref) | `610.03` (`+32.06`, `(2,3)` ref) | `698.67` (`+34.87`, `(2,3)` ref) | `794.09` (`+37.31`, `(2,3)` ref) |
| `3` | *Eliminated (`rieszDelta`)* | `527.17` (`+24.32`, `(3,4)` ref) | `609.03` (`+31.06`, `(3,4)` ref) | `697.54` (`+33.74`, `(3,4)` ref) | `792.93` (`+36.16`, `(3,4)` ref) |
| `4` | *Eliminated (`genum = 0`)* | `515.34` (`+12.50`, `(4,7)` `scCap` ref) | `596.59` (`+18.63`, `(4,7)` `scCap` ref) | `680.72` (`+16.92`, `(4,7)` `scCap` ref) | `775.26` (`+18.48`, `(4,7)` `scCap` ref) |
| **`5`** | **ACTIVE** | **`502.84`** (`+0.00`, `(5,7)` `deg2`) | `577.39` (`-0.58`, `(5,8)` `deg2`) | `659.42` (`-4.38`, `(5,10)` `genum`) | `750.66` (`-6.12`, `(5,10)` `genum`) |
| **`6`** | **ACTIVE** | `500.85` (`-2.00`, `(6,11)` `scCap`) | **`577.97`** (`+0.00`, `(6,10)` `deg2`) | **`663.80`** (`+0.00`, `(6,11)` `genum`) | **`756.78`** (`+0.00`, `(6,10)` `genum`) |
| **`7`** | **ACTIVE (`scCap` wall)** | `495.16` (**`-7.68`**, `(7,10)` `scCap`) | `573.52` (**`-4.45`**, `(7,10)` `scCap`) | `660.62` (**`-3.17`**, `(7,10)` `scCap`) | `754.54` (**`-2.24`**, `(7,10)` `scCap`) |
| **`8`** | **ACTIVE (`scCap`)** | `489.86` (`-12.98`, `(8,12)` `scCap`) | `568.13` (`-9.83`, `(8,13)` `scCap`) | `651.69` (`-12.11`, `(8,10)` `scCap`) | `745.35` (`-11.43`, `(8,10)` `scCap`) |
| `9` | ACTIVE (`scCap`) | `476.06` (`-26.78`, `(9,12)` `scCap`) | `555.15` (`-22.82`, `(9,13)` `scCap`) | `640.42` (`-23.38`, `(9,13)` `scCap`) | `731.93` (`-24.85`, `(9,13)` `scCap`) |
| `10` | ACTIVE (`scCap`) | `465.09` (`-37.75`, `(10,15)` `scCap`) | `546.09` (`-31.88`, `(10,15)` `scCap`) | `629.58` (`-34.22`, `(10,15)` `scCap`) | `719.09` (`-37.68`, `(10,15)` `scCap`) |
| `11` | ACTIVE (`scCap`) | `448.84` (`-54.01`, `(11,15)` `scCap`) | `529.50` (`-48.46`, `(11,15)` `scCap`) | `614.85` (`-48.95`, `(11,15)` `scCap`) | `706.43` (`-50.35`, `(11,15)` `scCap`) |

### 2.4 Top 25 Binding `(r, a)` Cells per Dimension (`WCube+Vor2D`, `g = 40`)

#### `k = 18` (`n = 17`, Peak = `502.8444`)

| # | `(r, a)` | Peak `B` | `Δ` vs `#1` | Peak `W`-Interval | `d_cell` | `scCap` | Cap Source | `L_max` |
|---:|---|---:|---:|---|---:|---:|---|---:|
| 1 | **(5, 7)** | **502.8444** | +0.0000 | `[1.350, 1.375]` | 531 | 1,933 | `deg2` | 1 |
| 2 | **(6, 11)** | 500.8451 | -1.9993 | `[1.450, 1.475]` | 56,178 | 56,178 | `scCap` | 1 |
| 3 | **(6, 10)** | 500.8132 | -2.0312 | `[1.425, 1.450]` | 41,999 | 56,178 | `genum` | 2 |
| 4 | **(5, 8)** | 500.4697 | -2.3747 | `[1.400, 1.425]` | 960 | 2,667 | `genum` | 1 |
| 5 | (5, 9) | 499.2282 | -3.6163 | `[1.400, 1.425]` | 1,149 | 2,667 | `genum` | 1 |
| 6 | (6, 12) | 498.4175 | -4.4269 | `[1.425, 1.450]` | 56,178 | 56,178 | `scCap` | 2 |
| 7 | (5, 10) | 498.3457 | -4.4987 | `[1.400, 1.425]` | 1,399 | 2,667 | `genum` | 1 |
| 8 | (6, 8) | 498.1300 | -4.7144 | `[1.450, 1.475]` | 9,499 | 18,666 | `genum` | 1 |
| 9 | (6, 9) | 497.9667 | -4.8777 | `[1.525, 1.550]` | 21,999 | 36,220 | `genum` | 1 |
| 10 | (5, 11) | 497.0184 | -5.8260 | `[1.525, 1.550]` | 1,599 | 2,779 | `genum` | 2 |
| 11 | (6, 13) | 495.9544 | -6.8901 | `[1.425, 1.450]` | 56,178 | 56,178 | `scCap` | 2 |
| 12 | **(7, 10)** | 495.1623 | -7.6821 | `[1.525, 1.550]` | 660,861 | 660,861 | `scCap` | 1 |
| 13 | (5, 12) | 494.6093 | -8.2351 | `[1.525, 1.550]` | 1,599 | 2,779 | `genum` | 1 |
| 14 | (7, 11) | 494.2627 | -8.5817 | `[1.450, 1.475]` | 807,719 | 807,719 | `scCap` | 1 |
| 15 | (7, 9) | 494.1228 | -8.7216 | `[1.525, 1.550]` | 249,999 | 325,975 | `genum` | 1 |
| 16 | (6, 7) | 493.8390 | -9.0054 | `[1.450, 1.475]` | 5,364 | 13,528 | `genum` | 1 |
| 17 | (6, 14) | 493.4573 | -9.3871 | `[1.425, 1.450]` | 56,178 | 56,178 | `scCap` | 1 |
| 18 | (5, 13) | 492.1552 | -10.6892 | `[1.525, 1.550]` | 1,599 | 3,284 | `genum` | 1 |
| 19 | (7, 12) | 491.8555 | -10.9889 | `[1.450, 1.475]` | 807,719 | 807,719 | `scCap` | 2 |
| 20 | (6, 15) | 490.9001 | -11.9443 | `[1.425, 1.450]` | 56,178 | 56,178 | `scCap` | 1 |
| 21 | (5, 14) | 490.0434 | -12.8010 | `[1.525, 1.550]` | 1,672 | 3,284 | `genum` | 1 |
| 22 | (8, 12) | 489.8612 | -12.9832 | `[1.450, 1.475]` | 27,163,265 | 27,163,265 | `scCap` | 2 |
| 23 | (7, 13) | 489.4237 | -13.4207 | `[1.450, 1.475]` | 807,719 | 807,719 | `scCap` | 2 |
| 24 | (6, 16) | 488.3484 | -14.4960 | `[1.425, 1.450]` | 56,838 | 56,838 | `scCap` | 2 |
| 25 | (5, 15) | 488.1494 | -14.6950 | `[1.525, 1.550]` | 1,819 | 3,790 | `genum` | 1 |

#### `k = 19` (`n = 18`, Peak = `577.9684`)

| # | `(r, a)` | Peak `B` | `Δ` vs `#1` | Peak `W`-Interval | `d_cell` | `scCap` | Cap Source | `L_max` |
|---:|---|---:|---:|---|---:|---:|---|---:|
| 1 | **(6, 10)** | **577.9684** | +0.0000 | `[1.425, 1.450]` | 28,149 | 40,127 | `deg2` | 1 |
| 2 | **(6, 11)** | 577.7584 | -0.2100 | `[1.425, 1.450]` | 36,249 | 40,127 | `genum(extra)` | 2 |
| 3 | **(6, 8)** | 577.6235 | -0.3450 | `[1.425, 1.450]` | 8,499 | 13,528 | `deg2` | 1 |
| 4 | **(5, 8)** | 577.3931 | -0.5753 | `[1.425, 1.450]` | 645 | 1,933 | `deg2` | 1 |
| 5 | **(5, 9)** | 576.9718 | -0.9966 | `[1.425, 1.450]` | 849 | 2,667 | `genum` | 2 |
| 6 | (6, 9) | 576.6940 | -1.2745 | `[1.425, 1.450]` | 17,999 | 27,910 | `deg2` | 1 |
| 7 | (5, 10) | 576.6678 | -1.3006 | `[1.425, 1.450]` | 1,099 | 2,667 | `genum` | 1 |
| 8 | (6, 12) | 575.3413 | -2.6272 | `[1.425, 1.450]` | 36,249 | 40,127 | `genum(extra)` | 1 |
| 9 | (5, 11) | 574.9655 | -3.0029 | `[1.425, 1.450]` | 1,199 | 2,779 | `genum` | 2 |
| 10 | (6, 13) | 573.8038 | -4.1647 | `[1.425, 1.450]` | 40,127 | 40,127 | `scCap` | 1 |
| 11 | **(7, 10)** | 573.5176 | -4.4508 | `[1.450, 1.475]` | 517,270 | 517,270 | `scCap` | 1 |
| 12 | **(7, 11)** | 573.0622 | -4.9062 | `[1.500, 1.525]` | 660,861 | 660,861 | `scCap` | 2 |
| 13 | (5, 12) | 572.5484 | -5.4201 | `[1.425, 1.450]` | 1,199 | 2,779 | `genum` | 1 |
| 14 | (6, 14) | 571.8687 | -6.0998 | `[1.425, 1.450]` | 42,692 | 42,692 | `scCap` | 1 |
| 15 | (7, 9) | 571.6229 | -6.3456 | `[1.475, 1.500]` | 180,075 | 254,813 | `genum` | 1 |
| 16 | (6, 7) | 571.2990 | -6.6695 | `[1.425, 1.450]` | 4,209 | 13,528 | `genum` | 1 |
| 17 | (7, 12) | 570.6464 | -7.3220 | `[1.500, 1.525]` | 660,861 | 660,861 | `scCap` | 2 |
| 18 | (6, 15) | 570.4921 | -7.4763 | `[1.425, 1.450]` | 49,260 | 49,260 | `scCap` | 1 |
| 19 | (5, 13) | 570.1067 | -7.8617 | `[1.500, 1.525]` | 1,199 | 3,284 | `genum` | 2 |
| 20 | (6, 16) | 568.7861 | -9.1824 | `[1.350, 1.375]` | 56,838 | 56,838 | `scCap` | 1 |
| 21 | (7, 13) | 568.2113 | -9.7572 | `[1.500, 1.525]` | 660,861 | 660,861 | `scCap` | 2 |
| 22 | (8, 13) | 568.1345 | -9.8339 | `[1.550, 1.575]` | 27,163,265 | 27,163,265 | `scCap` | 1 |
| 23 | (5, 14) | 567.6034 | -10.3651 | `[1.425, 1.450]` | 1,199 | 3,284 | `genum` | 1 |
| 24 | (7, 8) | 565.8386 | -12.1299 | `[1.475, 1.500]` | 94,696 | 94,696 | `scCap` | 1 |
| 25 | (7, 14) | 565.6969 | -12.2716 | `[1.425, 1.450]` | 660,861 | 660,861 | `scCap` | 1 |

#### `k = 20` (`n = 19`, Peak = `663.7993`)

| # | `(r, a)` | Peak `B` | `Δ` vs `#1` | Peak `W`-Interval | `d_cell` | `scCap` | Cap Source | `L_max` |
|---:|---|---:|---:|---|---:|---:|---|---:|
| 1 | **(6, 11)** | **663.7993** | +0.0000 | `[1.325, 1.350]` | 31,799 | 36,220 | `genum` | 2 |
| 2 | **(6, 10)** | 663.0576 | -0.7417 | `[1.525, 1.550]` | 22,499 | 36,220 | `deg2` | 2 |
| 3 | **(6, 12)** | 662.5605 | -1.2388 | `[1.325, 1.350]` | 36,220 | 36,220 | `scCap` | 1 |
| 4 | **(6, 9)** | 661.9029 | -1.8964 | `[1.475, 1.500]` | 14,799 | 25,871 | `genum` | 1 |
| 5 | (6, 8) | 660.9854 | -2.8139 | `[1.350, 1.375]` | 5,749 | 13,528 | `genum` | 1 |
| 6 | **(7, 10)** | 660.6248 | -3.1745 | `[1.425, 1.450]` | 517,270 | 517,270 | `scCap` | 1 |
| 7 | **(7, 11)** | 660.2074 | -3.5918 | `[1.425, 1.450]` | 660,861 | 660,861 | `scCap` | 2 |
| 8 | (6, 13) | 660.1206 | -3.6787 | `[1.475, 1.500]` | 36,220 | 36,220 | `scCap` | 2 |
| 9 | (5, 10) | 659.4229 | -4.3763 | `[1.425, 1.450]` | 699 | 2,575 | `genum` | 2 |
| 10 | (5, 11) | 659.2476 | -4.5517 | `[1.425, 1.450]` | 899 | 2,575 | `genum` | 2 |
| 11 | (5, 9) | 658.9324 | -4.8669 | `[1.425, 1.450]` | 499 | 2,575 | `genum` | 2 |
| 12 | (7, 9) | 658.5798 | -5.2194 | `[1.425, 1.450]` | 180,075 | 232,839 | `genum` | 1 |
| 13 | (7, 12) | 657.7502 | -6.0490 | `[1.425, 1.450]` | 660,861 | 660,861 | `scCap` | 2 |
| 14 | (6, 14) | 657.6630 | -6.1362 | `[1.475, 1.500]` | 36,220 | 36,220 | `scCap` | 2 |
| 15 | (5, 8) | 657.4671 | -6.3322 | `[1.425, 1.450]` | 312 | 1,933 | `genum` | 1 |
| 16 | (6, 7) | 656.2682 | -7.5311 | `[1.350, 1.375]` | 3,499 | 13,528 | `genum` | 1 |
| 17 | (5, 12) | 656.2468 | -7.5525 | `[1.425, 1.450]` | 849 | 2,575 | `genum` | 2 |
| 18 | (6, 15) | 655.7219 | -8.0774 | `[1.325, 1.350]` | 38,611 | 38,611 | `scCap` | 1 |
| 19 | (7, 13) | 655.3350 | -8.4642 | `[1.425, 1.450]` | 660,861 | 660,861 | `scCap` | 1 |
| 20 | (5, 13) | 653.8316 | -9.9677 | `[1.425, 1.450]` | 849 | 2,575 | `genum` | 1 |
| 21 | (6, 16) | 652.9961 | -10.8032 | `[1.325, 1.350]` | 38,611 | 38,611 | `scCap` | 1 |
| 22 | (7, 14) | 652.8764 | -10.9228 | `[1.425, 1.450]` | 660,861 | 660,861 | `scCap` | 2 |
| 23 | (7, 8) | 652.4742 | -11.3251 | `[1.425, 1.450]` | 94,696 | 94,696 | `scCap` | 1 |
| 24 | (8, 10) | 651.6900 | -12.1093 | `[1.525, 1.550]` | 4,655,428 | 4,655,428 | `scCap` | 1 |
| 25 | (5, 14) | 651.3730 | -12.4263 | `[1.425, 1.450]` | 849 | 2,575 | `genum` | 2 |

#### `k = 21` (`n = 20`, Peak = `756.7771`)

| # | `(r, a)` | Peak `B` | `Δ` vs `#1` | Peak `W`-Interval | `d_cell` | `scCap` | Cap Source | `L_max` |
|---:|---|---:|---:|---|---:|---:|---|---:|
| 1 | **(6, 10)** | **756.7771** | +0.0000 | `[1.425, 1.450]` | 21,999 | 36,220 | `genum` | 2 |
| 2 | **(6, 12)** | 756.5588 | -0.2183 | `[1.425, 1.450]` | 35,999 | 36,220 | `genum(extra)` | 2 |
| 3 | **(6, 11)** | 756.5501 | -0.2270 | `[1.425, 1.450]` | 27,999 | 36,220 | `deg2` | 2 |
| 4 | **(6, 9)** | 755.5201 | -1.2570 | `[1.375, 1.400]` | 14,499 | 23,167 | `genum` | 1 |
| 5 | **(7, 10)** | 754.5360 | -2.2411 | `[1.425, 1.450]` | 517,270 | 517,270 | `scCap` | 1 |
| 6 | **(7, 11)** | 754.1628 | -2.6143 | `[1.450, 1.475]` | 660,861 | 660,861 | `scCap` | 2 |
| 7 | (6, 13) | 754.1614 | -2.6157 | `[1.425, 1.450]` | 36,220 | 36,220 | `scCap` | 2 |
| 8 | (6, 8) | 753.4331 | -3.3440 | `[1.450, 1.475]` | 5,049 | 13,528 | `genum` | 1 |
| 9 | (7, 9) | 752.3557 | -4.4214 | `[1.375, 1.400]` | 180,075 | 197,993 | `genum` | 1 |
| 10 | (6, 14) | 751.7319 | -5.0452 | `[1.425, 1.450]` | 36,220 | 36,220 | `scCap` | 2 |
| 11 | (7, 12) | 751.6408 | -5.1363 | `[1.525, 1.550]` | 660,861 | 660,861 | `scCap` | 2 |
| 12 | (5, 10) | 750.6613 | -6.1159 | `[1.425, 1.450]` | 549 | 1,933 | `genum` | 2 |
| 13 | (5, 11) | 750.4380 | -6.3391 | `[1.425, 1.450]` | 699 | 1,933 | `genum` | 2 |
| 14 | (6, 15) | 749.2390 | -7.5381 | `[1.425, 1.450]` | 36,220 | 36,220 | `scCap` | 1 |
| 15 | (7, 13) | 749.1906 | -7.5865 | `[1.450, 1.475]` | 660,861 | 660,861 | `scCap` | 2 |
| 16 | (6, 7) | 748.8602 | -7.9169 | `[1.450, 1.475]` | 3,196 | 13,528 | `genum` | 1 |
| 17 | (5, 9) | 748.0269 | -8.7502 | `[1.375, 1.400]` | 319 | 1,933 | `genum` | 1 |
| 18 | (5, 12) | 747.9335 | -8.8436 | `[1.425, 1.450]` | 699 | 1,933 | `genum` | 2 |
| 19 | (7, 14) | 746.7644 | -10.0127 | `[1.450, 1.475]` | 660,861 | 660,861 | `scCap` | 2 |
| 20 | (6, 16) | 746.7185 | -10.0586 | `[1.425, 1.450]` | 36,499 | 38,007 | `genum` | 2 |
| 21 | (7, 8) | 745.9287 | -10.8485 | `[1.375, 1.400]` | 94,696 | 94,696 | `scCap` | 1 |
| 22 | (6, 17) | 745.5234 | -11.2538 | `[1.425, 1.450]` | 39,999 | 43,075 | `genum` | **9** |
| 23 | (5, 13) | 745.4805 | -11.2966 | `[1.375, 1.400]` | 699 | 2,196 | `genum` | 1 |
| 24 | (8, 10) | 745.3496 | -11.4275 | `[1.425, 1.450]` | 4,655,428 | 4,655,428 | `scCap` | 1 |
| 25 | (6, 18) | 744.3116 | -12.4655 | `[1.300, 1.325]` | 48,818 | 48,818 | `scCap` | **9** |

---

## 3. Falsification & Quantification of All Candidate Levers (`scripts/probe_campaign_a_levers.py`)

### 3.1 Lever 1 — Optimal Concave-in-`w` Speed-Weight Metrics Beyond `Mix(.60, 1/3)` → **NO-GO**

We swept **31 concave-in-`w` metrics** (`d²q/dw² ≤ 0` verified across every entry) including `Mix(c₀, α)` for `α ∈ {1/2, 0.42, 0.38, 1/3, 1/4, 1/5, 1/6, 1/8}`, `c₀ ∈ [0.54, 0.70]`, 2-term power sums `Mix2`, rational Michaelis-Menten `RatMM`, direct concave-in-`w` powers `WPower`, and extreme-point concave hinges `WHinge` — **all with exact Stage-2 `PddWaste` `FP_mgn` checking** (on exact-`H_W` + `Vor2D` baseline):

| Metric | `Q_max` | `max d²q/dw²` | `k=18` (`Δ`) | `k=19` (`Δ`) | `k=20` (`Δ`) | `k=21` (`Δ`) | `FP_mgn` (`18/19/20/21`) | Status |
|---|---:|---:|---:|---:|---:|---:|---|---|
| **`Mix(.60, 1/3)` [BASE]** | `1.667` | `-0.27` | `502.24` (`+0.00`) | `577.28` (`+0.00`) | `663.02` (`+0.00`) | `755.87` (`+0.00`) | `-5.9 / -6.3 / -8.5 / -8.2` | **OK (Optimal Saddle)** |
| `Mix(.70, 1/2)` [`WSqrt`] | `1.429` | `-0.17` | `502.77` (`+0.52`) | `577.85` (`+0.56`) | `663.60` (`+0.58`) | `756.49` (`+0.63`) | `-13.1 / -14.2 / -16.0 / -17.8` | OK |
| `Mix(.58, 1/3)` | `1.724` | `-0.31` | `502.16` (`-0.09`) | `577.22` (`-0.06`) | `662.99` (`-0.02`) | `755.86` (`-0.01`) | `-3.7 / -3.8 / -5.9 / -5.5` | OK (`<0.1` nats) |
| `Mix(.56, 1/3)` | `1.786` | `-0.37` | `502.07` (`-0.17`) | `577.25` (`-0.03`) | `663.05` (`+0.03`) | `756.00` (`+0.13`) | `-1.5 / -1.4 / -3.3 / -2.5` | OK (worse `k≥20`) |
| `Mix(.54, 1/3)` | `1.852` | `-0.43` | `502.08` (`-0.17`) | `577.30` (`+0.02`) | `663.20` (`+0.18`) | `756.20` (`+0.33`) | `+0.8 / +1.3 / -0.6 / +0.5` | **FP-WALL** |
| `Mix(.60, 1/4)` | `1.667` | `-0.21` | `502.66` (`+0.41`) | `577.66` (`+0.37`) | `663.36` (`+0.34`) | `756.18` (`+0.31`) | `-2.5 / -2.2 / -4.0 / -3.0` | OK (worse all `k`) |
| `Mix(.60, 1/5)` | `1.667` | `-0.17` | `503.21` (`+0.97`) | `578.17` (`+0.89`) | `663.91` (`+0.89`) | `756.78` (`+0.91`) | `-0.4 / +0.3 / -1.3 / +0.1` | **FP-WALL** |
| `Mix(.60, 1/6)` | `1.667` | `-0.15` | `503.68` (`+1.44`) | `578.67` (`+1.39`) | `664.47` (`+1.45`) | `757.43` (`+1.57`) | `+1.0 / +2.0 / +0.5 / +2.2` | **FP-WALL** |
| `Mix(.54, 1/4)` | `1.852` | `-0.34` | `502.23` (`-0.01`) | `577.25` (`-0.03`) | `663.02` (`-0.00`) | `755.80` (`-0.07`) | `+5.0 / +6.3 / +4.9 / +7.1` | **FP-WALL** |
| `Mix2(.60, .5u^.25+.5u^.5)` | `1.667` | `-0.29` | `502.26` (`+0.02`) | `577.35` (`+0.07`) | `663.06` (`+0.04`) | `755.93` (`+0.06`) | `-7.0 / -7.6 / -9.8 / -9.9` | OK (worse) |
| `RatMM(.60, α=.5, δ=.5)` | `1.667` | `-0.17` | `502.19` (`-0.06`) | `577.17` (`-0.11`) | `662.86` (`-0.16`) | `755.69` (`-0.18`) | `-0.7 / -0.3 / -2.1 / -1.0` | OK (`<0.18` nats!) |
| `WPower(c₀=.58, γ=.20)` | `1.724` | `-0.35` | `502.09` (`-0.15`) | `577.24` (`-0.04`) | `663.07` (`+0.05`) | `755.97` (`+0.11`) | `-5.4 / -5.9 / -8.2 / -8.0` | OK (`<0.15` nats) |
| `WHinge(c₀=.60, wk=.20)` | `1.667` | `0.00` | `524.79` (`+22.55`) | `603.22` (`+25.94`) | `691.50` (`+28.48`) | `788.71` (`+32.84`) | `-12.2 / -13.2 / -14.2 / -15.3` | OK (`+22..+33` worse) |

**Diagnosis:** Pushing `α < 1/3` inflates `q(u)` near `u = 0`, hurting `R++` (`Q_F(w_F)`) faster than it helps `H_W` while burning `FP_mgn` into a Stage-2 wall. Even with `W`-coupled `PddWaste` + adaptive `a₁` (Lever 5C), `c₀ < 0.60` degrades `k = 19..21`. **Verdict: NO-GO** — keep [`CubeRootMetricW.lean`](../LonelyRunner/Sieve/CubeRootMetricW.lean) (`Mix(.60, 1/3)`)!

### 3.2 Lever 2 — Sharper `R++` / `H_W` / `SchurShapeW` / `W`-Slicing → **STRONG UNIVERSAL GO (`-1.48` to `-1.96` nats!)**

All rows on `Mix(.60, 1/3) + Vor2D` (zero enumeration, universal `∀ n`, back-ports to `k = 12..17`):

| Sub-Lever Configuration | `k = 18` (`Δ`) | `k = 19` (`Δ`) | `k = 20` (`Δ`) | `k = 21` (`Δ`) | `FP_mgn` (`18/19/20/21`) | Verdict |
|---|---:|---:|---:|---:|---:|:---:|
| `0.` Wave-12 Base (`g=40, M=512, Q=256, 1/40 W`) | `502.844` (`+0.000`) | `577.968` (`+0.000`) | `663.799` (`+0.000`) | `756.777` (`+0.000`) | `-6.3 / -6.7 / -9.1 / -8.9` | Base |
| `2A-i.` `H_W` grid `target_g = 80` | `502.487` (`-0.358`) | `577.565` (`-0.403`) | `663.354` (`-0.445`) | `756.268` (`-0.509`) | `-6.0 / -6.4 / -8.6 / -8.6` | GO |
| `2A-ii.` `H_W` grid `target_g = 160` | `502.376` (`-0.469`) | `577.441` (`-0.527`) | `663.217` (`-0.583`) | `756.111` (`-0.666`) | `-5.9 / -6.3 / -8.5 / -8.4` | GO |
| **`2A-iii.` Exact / Calculus `H_W` (`g = ∞`)** | **`502.311` (`-0.534`)** | **`577.383` (`-0.586`)** | **`663.140` (`-0.660`)** | **`756.035` (`-0.742`)** | `-5.8 / -6.2 / -8.4 / -8.2` | **GO (P0)** |
| **`2B.` + `R++` `k = n` Concavity Fix (on `2A-iii`)** | **`501.634` (`-1.211`)** | **`576.656` (`-1.312`)** | **`662.351` (`-1.448`)** | **`755.198` (`-1.579`)** | `-4.9 / -5.2 / -4.6 / -2.7` | **GO (P0)** |
| `2C-i.` `R++` `M = 2048` (on `2A-iii`) | `502.254` (`-0.591`) | `577.321` (`-0.648`) | `663.060` (`-0.740`) | `755.916` (`-0.862`) | `-5.8 / -6.2 / -8.4 / -8.3` | GO (inc `-0.06..-0.12`) |
| `2C-iii.` Shift `Q = 1024` (on `2A-iii`) | `502.218` (`-0.627`) | `577.292` (`-0.676`) | `663.027` (`-0.773`) | `755.879` (`-0.898`) | `-5.8 / -6.3 / -8.4 / -8.2` | GO (inc `-0.09..-0.16`) |
| `2D-i.` Fine `1/80` `W`-slices (on `2A-iii`, `M=∞`) | `502.146` (`-0.698`) | `577.185` (`-0.783`) | `662.919` (`-0.880`) | `755.781` (`-0.997`) | `-5.8 / -6.2 / -8.4 / -8.2` | GO (inc `-0.10..-0.12`) |
| **`2-ALL` (`g=∞ + k=n + M=∞ + Q=1024 + 1/80 W`)** | **`501.367` (`-1.477`)** | **`576.379` (`-1.590`)** | **`662.041` (`-1.758`)** | **`754.815` (`-1.962`)** | **`-4.9 / -5.2 / -4.5 / -2.7`** | **STRONG GO** |
| `2E.` Joint nonlinear `H_true(r, W)` vs decoupled `H_dual` | `-0.078` ceiling | `-0.090` ceiling | `-0.112` ceiling | `-0.140` ceiling | — | **NO-GO (`<0.15`)** |

**Mathematical Proof Sketch for Lever 2B (`CubeRootMetricW.lean:644, 1965`):**
In `sum_sqrt_cost_sq_le_rppWCube`, Cauchy–Schwarz (`hCS`) and `TorusRpp.sum_leverageScore_projOff_subset_le` (`hlev_min`) are **already proved** for `k = n` (`F = Finset.univ`)! When `k = n`, `∑_{i ∈ F} w(u_i) = totalWCube u = W`, so `hlev_min` directly yields `∑_{i ∈ F} leverageScore ≤ min(ρ - 1, j)`. Meanwhile, since `k₀ ∈ Finset.univ` (`u k₀ = 1`, `w(u k₀) = 3/5`, `q(u k₀) = 5/3`), applying the already-proved `sum_speedWeightCube_le_card_mul_of_avg` on `Finset.univ.erase k₀` gives:
$$\sum_{i=0}^{n-1} q_{\text{cube}}(u_i) \le \frac{5}{3} + (n - 1)\, q_{\text{cube}}\!\left(w_{\text{cube}}^{-1}\!\left(\min\!\left(\frac{3}{5},\, \frac{W_{\text{hi}} - 3/5}{n - 1}\right)\right)\right).$$
Replacing line 644 (`if k = n then cap`) by `min cap (phiUpNWCubeQ n ρ j M W_hi)` is a **~15-line pure-kernel change** in `CubeRootMetricW.lean` and immediately unlocks `-0.68` to `-0.84` universal nats across ALL `k = 12..21`!

### 3.3 Lever 3 — Algebraic `scCap` / `RelationCapsCore` Upgrades → **BREAKTHROUGH GO (`SpecCone |S|=3,5`, Zero Enumeration!)**

Inspecting the exact surviving profiles that set `scCap17..20` in [`RelationCapsCore.lean`](../LonelyRunner/Sieve/RelationCapsCore.lean) revealed why `𝔽₂` `codim ≥ 2, 3` `w = 3` caps alone yield `< 0.01` nats: the binding `r = 6, 7, 8` profiles are **`[5, 5, 7, 7, 7, 7]`**, **`[7, 7, 7, 7, 7, 7, 7]`**, **`[7, 7, 7, 7, 7, 7, 9]`**, and **`[9, 9, 9, 9, 9, 9, 9, 9]`**, all of which have **`j₃ = 0` (zero weight-3 basis vectors!)**. Instead, their Gram cap is bottlenecked by `r6_count_odd` replacing all `r` eigenvalues of `M = D^{-1/2} G D^{-1/2}` by `λ_min`.

**Theorem 3C (Spectral-Cone Multi-Vector Gram-Determinant Cap — Zero Enumeration):**
Let $M = D^{-1/2} G D^{-1/2} \succ 0$ have $\mathrm{tr}(M) = j$ and $\det(M) \ge D_0 := T / \prod_{i=1}^j s_i$, with eigenvalues $0 < \lambda_1 \le \lambda_2 \le \dots \le \lambda_j$ and unit eigenvector $u_1$ for $\lambda_1$.
1. **(Fischer Support-`|S|` Bound):** Any odd combination $c \in \mathbb{Z}^j$ with support $S$ of size $k = |S| \ge 2$ and $c^T G c \le w$ satisfies $\lambda_{\min}(M_S) \le \lambda_S := w / \sum_{i \in S} s_i c_i^2$, so by Fischer's inequality $\det(M_S) \ge \det(M) \ge D_0$:
   $$\lambda_S \left(\frac{k - \lambda_S}{k - 1}\right)^{k - 1} \ge D_0.$$
2. **(Rank-1 Spectral-Cone Bound):** Setting $y = D^{1/2} c / \sqrt{w}$ ($\|y\|_2^2 = \frac{1}{w} \sum s_i c_i^2 > 1$), spectral decomposition $M \succeq \lambda_1 u_1 u_1^T + \lambda_2 (I - u_1 u_1^T)$ yields:
   $$(\lambda_2 - \lambda_1)(u_1 \cdot y)^2 \ge \lambda_2 \|y\|_2^2 - 1 \implies (u_1 \cdot c)^2 \ge \frac{w}{\max_i s_i} \cdot \min_{\substack{0 < \lambda_1 \le \lambda_2 \\ \lambda_1 \lambda_2 \left(\frac{j - \lambda_1 - \lambda_2}{j - 2}\right)^{j - 2} \ge D_0}} \frac{\lambda_2 \|y\|_2^2 - 1}{\lambda_2 - \lambda_1} =: \theta^2.$$
   Whenever $D_0 > \|y\|_2^{-2} \left(\frac{j - 2\|y\|_2^{-2}}{j - 2}\right)^{j - 2}$ (e.g., $D_0 > 0.3623$ for $j = 7, \|y\|^2 = 3$), we have $\theta^2 > 0$:
   - For $|S| = 3$ ($c \in \{-1, 0, 1\}^j$), the count is bounded by the exact finite combinatorial constant $N_3(j, \theta^2) := \max_{\|u\|=1} |\{c \in \{-1,0,1\}^j : \|c\|_1 = 3,\; (u \cdot c)^2 \ge \theta^2\}|$ (finite `decide +kernel` lookup table).
   - For $|S| = 5$ ($c \in \{-1, 0, 1\}^j$), any two non-opposite weight-5 vectors satisfy $|c_1 \cdot c_2| \le 4 \implies \cos\angle(c_1, c_2) \le 4/5 \implies \cos^2(\angle/2) = 0.90$, so whenever $\theta^2 > 4.50$ (`90%` of `5`), **at most ONE pair `±c` (`≤ 2` vectors total!)** can lie in the cone (5-line Cauchy–Schwarz proof in Lean 4!).

| Cell `(n, r, a)` | Current `Lean scCap` | `3A: F₂ c≥2,3` | `3B: Fischer` | `3C: SpecCone (|S|=3)` | **`3C+: SpecCone (|S|=3,5)`** | **Total Cut %** | **Cell Δ nats** | Current `genum` Cap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `(17, 6, 11)` | `56,178` | `56,119` | `53,602` | `36,592` | **`34,190`** | **`-39.1%`** | **`-4.22`** | *(none — `scCap`)* |
| `(17, 6, 12)` | `56,178` | `56,119` | `53,602` | `36,592` | **`35,937`** | **`-36.0%`** | **`-3.80`** | *(none — `scCap`)* |
| `(17, 7, 10)` | `660,861` | `659,930` | `627,462` | `439,123` | **`371,829`** | **`-43.7%`** | **`-4.89`** | *(none — `scCap`)* |
| `(17, 7, 11)` | `807,719` | `806,581` | `766,898` | `536,706` | **`454,458`** | **`-43.7%`** | **`-4.89`** | *(none — `scCap`)* |
| `(18, 6, 11)` | `40,127` | `40,085` | `38,287` | `29,413` | **`29,413`** | **`-26.7%`** | **`-2.80`** | `36,249` (**BEATS genum!**) |
| `(18, 6, 12)` | `40,127` | `40,085` | `38,287` | `35,937` | **`35,937`** | **`-10.4%`** | **`-0.99`** | `36,249` (**BEATS genum!**) |
| `(18, 7, 10)` | `517,270` | `516,548` | `488,026` | `341,540` | **`307,707`** | **`-40.5%`** | **`-4.68`** | *(none — `scCap`)* |
| `(18, 7, 11)` | `660,861` | `659,930` | `627,462` | `439,123` | **`376,087`** | **`-43.1%`** | **`-5.07`** | *(none — `scCap`)* |
| `(18, 8, 13)` | `27,163,265` | `27,125,554` | `25,509,169` | `17,852,337` | **`17,852,337`** | **`-34.3%`** | **`-3.78`** | *(none — `scCap`)* |
| `(19, 6, 11)` | `36,220` | `36,207` | `34,771` | `27,698` | **`27,698`** | **`-23.5%`** | **`-2.55`** | `31,799` (**`-0.73` nats instant!**) |
| `(19, 6, 12)` | `36,220` | `36,207` | `34,771` | `34,151` | **`34,151`** | **`-5.7%`** | **`-0.56`** | *(none — `scCap`)* |
| `(19, 7, 10)` | `517,270` | `516,548` | `488,026` | `341,540` | **`298,371`** | **`-42.3%`** | **`-5.23`** | *(none — `scCap`)* |
| `(19, 7, 11)` | `660,861` | `659,930` | `627,462` | `439,123` | **`371,829`** | **`-43.7%`** | **`-5.46`** | *(none — `scCap`)* |
| `(19, 8, 10)` | `4,655,428` | `4,648,925` | `4,392,230` | `3,073,858` | **`2,686,337`** | **`-42.3%`** | **`-5.23`** | *(none — `scCap`)* |
| `(20, 6, 11)` | `36,220` | `36,207` | `34,771` | `24,798` | **`24,798`** | **`-31.5%`** | **`-3.79`** | `27,999` (**BEATS deg2!**) |
| `(20, 6, 12)` | `36,220` | `36,207` | `34,771` | `32,185` | **`32,185`** | **`-11.1%`** | **`-1.18`** | `35,999` (**BEATS genum!**) |
| `(20, 7, 10)` | `517,270` | `516,548` | `488,026` | `341,540` | **`298,371`** | **`-42.3%`** | **`-5.50`** | *(none — `scCap`)* |
| `(20, 7, 11)` | `660,861` | `659,930` | `627,462` | `439,123` | **`371,829`** | **`-43.7%`** | **`-5.75`** | *(none — `scCap`)* |
| `(20, 8, 10)` | `4,655,428` | `4,648,925` | `4,392,230` | `3,073,858` | **`2,685,333`** | **`-42.3%`** | **`-5.50`** | *(none — `scCap`)* |

### 3.4 Lever 4 — Deep `lr-genum` & Upgraded Rational SOS (`deg3`/`deg4`/Putinar) → **GO (Unlocked by Lever 3C!)**

Because `rieszDelta(n)` is strictly increasing in `n`, every `0`-orbit `lr-genum` certificate verified at `n₀` transfers **verbatim** to all `n ≥ n₀`! Key peel targets unlocked once Lever 3C shatters `(7, 10)` and `(7, 11)`:
- **`k = 18` (`n = 17`):** Cracking the lone surviving orbit `(17, 5, 7)` `g = 531` via `deg3`/Putinar SOS (`531 → 452` = `-1.37` nats; `531 → 0` = `-1.99` nats!), then pushing `(5, 8..10)` and `0`-orbit `(6, 10..11)` yields **`-5.64` additional nats** on top of Lever 2+3.
- **`k = 19` (`n = 18`):** Once `w12-k19-deep-genum` pushes `(6, 10) → ~23k`, `(6, 11) → ~28k`, `(6, 8) → ~6.5k`, `(5, 8) → 499` (`~-1.01` nats), the immediate next bottleneck shifts to **`(5, 9) = 849`**, **`(5, 10) = 1099`**, **`(6, 9) = 17,999`**, and **`(5, 11) = 1199`**. Pushing `r = 5, 6` by `~35%` (now unobstructed by `r = 7` thanks to `SpecCone`!) yields **`-4.02` additional nats** (reaching `572.38 < 572.5578`, dropping a full prime on `baseLcm`!).
- **`k = 20` (`n = 19`) & `k = 21` (`n = 20`):** `0`-orbit caps on `(6, 10), (6, 11), (6, 12), (6, 9), (6, 8)` transfer directly from `n = 18/19 → n = 20`, and pushing the single `0`-orbit cell **`(7, 9)`** (`180,075 → 135,000`) unlocks the entire `-5.2` to `-5.75` nat `SpecCone` `r = 7` drop — delivering **`-2.94` (`k=20`)** and **`-5.04` (`k=21`)** additional nats!

### 3.5 Lever 5 — Novel / Out-of-the-Box Analytic Prototypes

| Prototype | Idea Tested | Exact Quantitative Result | Verdict |
|---|---|---|---|
| **5A** | Higher-moment / exact joint `(W, S₂)` `H_W` dual (`∑ uᵢ⁴`, `∑ wᵢ²`) | Exact nonlinear SLSQP KKT infimum `H_true(r, W)` vs current decoupled `H_dual(r, W)` at `W = 1.4375`: hard ceiling **`-0.078 / -0.090 / -0.112 / -0.140` nats** (`k = 18..21`) | **NO-GO** (`<0.15` nats) |
| **5B** | Non-`ℤ^L` projected dual-lattice covolume / covering-radius gap (`Λ_v ≠ ℤ^m`) | Equal speeds give `Λ_v = A_m^*` (`2.2×` smaller covering radius), **but** hierarchical speeds (`u₁ ≫ u₂ ≫ … ≫ u_m`) make `Λ_v → diag(q_i^{-1/2}) ℤ^m`, saturating Babai/`L^L`! | **NO-GO** (false globally) |
| **5C** | **`W`-Coupled `PddWaste` `∏_{i∈R} q(uᵢ) ≤ Q_max · q((W_hi - w_max)/(r - 1))^{r-1}`** | Sound `∀ n` concavity upgrade inside `rankPrefPowN`; improves `FP_mgn` by `+0.2..+0.5` nats on `Mix(.60, 1/3) + k=n` (keeping `k = 21` safely closed even at `B = 747.3`!) | **GO (P2 — Stage-2 safety)** |

### 3.6 Separate Track (Bonus Nats — Strictly Excluded from Analytic `log B`): Higher Prime-Power Gates

| Gate | `k = 18` (`p_max ≈ 571`) | `k = 19` (`p_max ≈ 607`, **PRIME**) | `k = 20` (`p_max ≈ 739`) | `k = 21` (`p_max ≈ 797`) |
|---|---|---|---|---|
| **`2^{10} = 1024`** | `+4.16` (inc `+0.69` vs `512`, ROI `~0.4×`) | `+4.16` (inc `+0.69`, ROI `~0.6×`) | **TAKE** (`+4.16`, inc `+0.69`, ROI `~2.5×`) | **TAKE** (`+4.16`, inc `+0.69`, ROI `~6.0×`) |
| **`23² = 529`** | **TAKE** (`+6.27`, ROI `~2.0×`) | NO (tight `v₂₃(18!)=0<2`) | **TAKE** (`+6.27`, ROI `~19.2×`) | **TAKE** (`+6.27`, ROI `~37.5×`) |
| `29² = 841` | NO (`q²/p_max = 1.47`) | NO (tight `v₂₉(18!)=0<2`) | MARG (`+6.73`, ROI `~0.3×`) | MARG (`+6.73`, ROI `~0.6×`; Wave 11 measured `2.6×` w/ `p_max` floor) |
| `31² = 961` | NO (`1.68×`) | NO (tight) | NO (`+6.87`, ROI `~0.1×`) | NO (`+6.87`, ROI `~0.2×`) |
| `7⁴ = 2401`, `11³ = 1331`, `13³ = 2197`, `37² = 1369` | NO (`q^e/p_max ≥ 2.33`) | NO (tight `v_q(18!) < e`) | NO (`q^e/p_max ≥ 1.80`) | NO (`q^e/p_max ≥ 1.67`) |

*(Takeaway: Among new higher gates beyond Wave 11's `512, 625, 729, 343, 529, 841`, only **`2^{10} = 1024`** via the specialized `pow2` solver has `ROI > 1×` on `k = 20, 21` (`+0.69` incremental bonus nats over `2⁹ = 512`); all odd `q^e ≥ 961` have `ROI < 1×` vs `p_max`.)*

---

## 4. Ranked Stacked Analytic Nat-Budget Waterfall (`k = 18, 19, 20, 21`)

All entries strictly Track `G`, analytic `log B` ONLY (zero `+PP` / `+Cherry` bonus nats), 100% Stage-2 CLOSED (`FP_mgn < 0` at every stage):

| Stage | Stacked Lever Description | `k = 18` (`step / cum`) | `k = 19` (`step / cum`) | `k = 20` (`step / cum`) | `k = 21` (`step / cum`) | `FP_mgn` (`18/19/20/21`) |
|---|---|---:|---:|---:|---:|---|
| **S0** | Wave-12 Base (`Mix(.60,1/3)+Vor2D`, `g=40, M=512, Q=256, 1/40 W`) | `502.84` (`+0.00 / +0.00`) | `577.97` (`+0.00 / +0.00`) | `663.80` (`+0.00 / +0.00`) | `756.78` (`+0.00 / +0.00`) | `-6.3 / -6.7 / -9.1 / -8.9` |
| **S1** | **+ Lever 2A:** Exact / Calculus `H_W` (eliminates `g=40` grid slack) | `502.31` (`-0.53 / -0.53`) | `577.38` (`-0.59 / -0.59`) | `663.14` (`-0.66 / -0.66`) | `756.03` (`-0.74 / -0.74`) | `-5.8 / -6.2 / -8.4 / -8.2` |
| **S2** | **+ Lever 2B:** `R++` `k = n` Concavity Fix + `W`-Coupled `PddWaste` | `501.63` (`-0.68 / -1.21`) | `576.66` (`-0.73 / -1.31`) | `662.35` (`-0.79 / -1.45`) | `755.20` (`-0.84 / -1.58`) | `-5.0 / -5.3 / -5.0 / -2.8` |
| **S3** | **+ Lever 2C/D:** `M = 2048`, `Q = 1024`, Fine `1/80` `W`-slices | `501.40` (`-0.23 / -1.45`) | `576.41` (`-0.25 / -1.56`) | `662.07` (`-0.28 / -1.73`) | `754.84` (`-0.36 / -1.93`) | `-5.0 / -5.4 / -4.9 / -2.9` |
| **S4** | **+ Lever 3C:** Spectral-Cone `|S|=3,5` `scCap` (**ZERO enum!**) | `501.40` (`+0.00 / -1.45`) | `576.41` (`+0.00 / -1.56`) | `661.34` (`-0.73 / -2.46`) | `754.84` (`+0.00 / -1.93`) | `-5.0 / -5.4 / -4.9 / -2.9` |
| **S5** | **+ Lever 4 (Wave 14 Target):** Deep `r = 5, 6` + `(7, 9)` Genum/SOS | **`495.76` (`-5.64 / -7.08`)** | **`572.38` (`-4.02 / -5.58`)** | **`658.40` (`-2.94 / -5.40`)** | **`749.80` (`-5.04 / -6.97`)** | **`-5.1 / -5.6 / -3.3 / -0.75`** |
| **S6** | **+ Lever 4 (Campaign A Stretch):** Deep `r = 5, 6, 7` Genum/SOS | **`493.16` (`-2.60 / -9.68`)** | **`570.28` (`-2.10 / -7.69`)** | **`655.71` (`-2.69 / -8.09`)** | **`747.32` (`-2.49 / -9.46`)** | **`-5.0 / -6.5 / -2.1 / -0.88`** |

**Milestone Crossings:**
- **`k = 19` (`baseLcm`, zero PP gates):** `S5 = 572.38 < 572.5578` drops **`-1` full top prime** (`103p → 102p`) purely analytically!
- **Back-port to `k = 12..17`:** Stages `S1 + S2 + S3 + S4` are 100% universal (`∀ n`) and zero-enumeration, projecting **`-1.0` to `-1.5` free analytic nats** across `k = 12..17` (plus `-3.5` to `-4.5` nats on `r = 6, 7` `scCap` floors!).

---

## 5. Concrete Wave 14 Lean 4 / Rust Implementation Specs (Zero-Conflict Parallel Workstreams)

1. **Workstream W14-A — Universal `R++` `k = n` Concavity + Exact/Calculus `H_W` + `W`-Coupled `PddWaste` (`CubeVor2DSharp.lean`, `~350` lines):**
   - **Lean 4:** New non-frozen module `LonelyRunner/Sieve/CubeVor2DSharp.lean` (importing `CubeVor2DBridge.lean`):
     - `rppRadWCubeSharpQ` replacing `if k = n then cap` with `min cap (phiUpNWCubeQ n ρ j M W_hi)` using `sum_speedWeightCube_le_card_mul_of_avg` on `Finset.univ.erase k₀` (`~40` lines).
     - Exact 1-variable calculus lower bound `checkCubeBotCalculusPos/Neg` (proving `q(t) t^{-6/n} d^{w(t)} ≥ cb` and `t^{-6/n} d^{w(t)} ≥ ci` directly at the unique stationary point `t*`, OR `target_g = 160` adaptive grid fallback if simpler — recovering `89%–100%` of `-0.53..-0.74` nats!).
     - `W`-coupled `PddWaste` `rankPrefPowN_W` replacing `Q_max^r` by `Q_max · q_cube((W_hi - 3/5)/(r - 1))^{r-1}` (`~60` lines).
   - **Rust/Python Emitter:** Update `scripts/emit_cube_vor2d.py` (or `emit_cube_vor2d_sharp.py`) with `k = n` `R++` check, `M = 2048`, `Q = 1024`, `1/80` adaptive `W`-slices, and re-emit `k = 18..21` + back-port `k = 12..17`.
   - **Immediate Payoff:** **`-1.45 / -1.56 / -1.73 / -1.93` FREE universal analytic nats** (`k = 18..21`) + `k = 12..17` back-port!

2. **Workstream W14-B — Universal Spectral-Cone (`|S| = 3, 5`) Algebraic `scCap` Upgrade (`RelationCapsSpecCone.lean` + `tools/wbounds/src/sc_caps.rs`, `~450` lines):**
   - **Lean 4:** New non-frozen module `LonelyRunner/Sieve/RelationCapsSpecCone.lean` (importing `RelationCapsCore.lean`):
     - Prove Fischer support-`|S|` inequality (`det(M_S) ≥ det(M)`) via Mathlib's `Matrix.PosDef.det_le_prod_diag` (`~50` lines).
     - Prove rank-1 spectral-cone inequality `(λ₂ - λ₁)(u₁ · y)² ≥ λ₂ ‖y‖² - 1` via symmetric eigendecomposition `Matrix.IsHermitian.spectral_theorem` (`~70` lines).
     - Prove `|S| = 5` spherical-packing bound (`|c₁ · c₂| ≤ 4 ⇒ ≤ 2` vectors when `θ² > 4.50`, `~40` lines) + certified rational lookup table `coneWt3Cap (j : ℕ) (num den : ℕ) : ℕ` for `|S| = 3` (`decide +kernel`).
     - Emit kernel-verified `scCapCone{17,18,19,20}` tables (`(6,11) = 34190 / 29413 / 27698 / 24798`, `(7,10) = 371829 / 307707 / 298371 / 298371`, `(7,11) = 454458 / 376087 / 371829 / 371829`).
   - **Rust (`tools/wbounds/src/sc_caps.rs`):** Add `--spec-cone` mode mirroring `RelationCapsSpecCone.lean`.
   - **Immediate Payoff:** **`-0.73` instant nats on `k = 20`**, beats `lr-genum` on `(6, 11)` across `k = 18..21`, and **shatters the `r = 7` & `r = 8` walls by `-4.7` to `-5.75` cell nats across all `k = 12..21`!**

3. **Workstream W14-C — Targeted `0`-Orbit `lr-genum` + `deg3`/Putinar SOS (`k = 18..21`, Now Unobstructed by `r = 7`!):**
   - **`k = 18` (`n = 17`):** Upgrade `thmk_deg2.rs` → `thmk_deg3.rs` / sparse Putinar SOS to crack `(17, 5, 7)` `g = 531` (`-1.99` nats!), plus `0`-orbit `(6, 10..11)` & `(5, 8..10)` (`-5.64` total).
   - **`k = 19..21` (`n = 18..20`):** Run `0`-orbit `lr-genum` on **`(7, 9)` (`180,075 → ≤ 135,000`, transfers `n = 18 → 19 → 20`!)** and deep `r = 6` (`(6, 8..13)`) + `r = 5` (`(5, 8..11)` on `n = 18`), unlocking the full **`-5.4` to `-7.1` nats (`S5`)** and **`-7.7` to `-9.7` nats (`S6`)**!
