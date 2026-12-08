# Workstream 3a Results — Tighter W-Sliced Geometry Bounds for `k = 20` and `k = 21`

All headline bounds, prime drops, and search-cost savings below are strictly on **`baseLcm = 232,792,560`** (zero reliance on `D_forced` or the `W*` conjecture). All Lean updates are strictly pure-kernel (`decide +kernel`, zero `sorry`, zero new `native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).

---

## 1. Headline Bounds (`baseLcm = 232,792,560`, `Q = 128`, `M = 512`, sound `∀ s < j`)

| Case | Track | S5 (`PLAN_k20_k21.md`) | S6 HEAD (`c3236b2`) | **New (`3a`)** | `B_scen` | `R++` floor (`rppW`) | Δ vs S6 | Δ vs S5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`k = 20`** (`n = 19`) | **Track `G`** | `693.20` | `687.8362` | **`681.0533`** | `681.0505` | `681.0483` | **`-6.7829`** | **`-12.1467`** |
| **`k = 20`** (`n = 19`) | **Track `P`** | `710.76` | `706.2780` | **`706.2535`** | `706.2123` | `701.4324` | `-0.0245` | **`-4.5065`** |
| **`k = 21`** (`n = 20`) | **Track `G`** | `794.07` | `789.9294` | **`781.7276`** | `781.6915` | `781.1781` | **`-8.2018`** | **`-12.3424`** |
| **`k = 21`** (`n = 20`) | **Track `P`** | `819.38` | `815.3423` | **`815.3228`** | `815.1400` | `804.1898` | `-0.0195` | **`-4.0572`** |

*(Secondary `D_forced` tracks in `StagedCellsW20/W21` also tightened cleanly: `k = 20 G`: `692.1239 → 686.5053` (`-5.6186`), `k = 20 P`: `712.1641 → 712.1396`; `k = 21 G`: `795.8155 → 789.4055` (`-6.4100`), `k = 21 P`: `821.2285 → 821.2090`.)*

Key structural result:
- On **`k = 20` Track `G` / `baseLcm`**, the Stage-2 bound **`681.0533`** collapses all the way onto the **`R++` (`M = 512`) floor `681.0483`** (gap `+0.0050` nats; `15` intervals, `157` stages, `313` `D_max` witnesses, `3,565` PD witnesses).
- On **`k = 21` Track `G` / `baseLcm`**, breaking the `r = 5` (`a = 8..20`) and `r = 6` (`a = 7..11, 16, 17`) Stage-2 pinch point drops the bound by **`-8.2018` nats** to **`781.7276`** (within `+0.55` nats of the `R++` floor `781.1781`; `9` intervals, `98` stages, `166` `D_max` witnesses, `2,530` PD witnesses), clearing the `782.1936` threshold with `-0.466` nats to spare.
- On **Track `P`**, pure-kernel hyperplane + dedup caps tightened **91/92** `scCap19` cells and **97/100** `scCap20` cells; Stage-2 `PD` remains pinned by the `(4, 7, D = 126)` / `(4, 7, D = 169)` cells, while Stage-0 `b_init` + fine-cushion optimization shaved `-0.0245` / `-0.0195` nats vs S6 (`-4.51` / `-4.06` nats vs S5).

---

## 2. Exact Primes Dropped & Search-Cost Savings (`baseLcm = 232,792,560`)

### 2a. Practical Floor Prime Lists (`ideas/FLOOR_small_primes_k20_k21.md`)

- **`k = 20` floor** (`p ≥ 29 \ {41, 43, 61}`):
  - **Track `G`**: **`119` primes (`[29..739]`, `ln D = 694.4110`) → `117` primes (`[29..727]`, `ln D = 681.2086`, margin `+0.1553`)**
  - **Top primes dropped (vs both S6 and S5)**: **`{739, 733}`** (`2` top primes!)
  - **Search-cost savings under $\sum p^\alpha$**:
    - `α = 8.5`: **`-16.26%`**
    - `α = 9.0`: **`-17.09%`**
    - `α = 9.5`: **`-17.92%`**
    - `α = 10.0`: **`-18.74%`**
  - **Track `P`**: `122` primes (`p ≤ 757`, S5) → `121` primes (`p ≤ 751`, `ln D = 707.6431`, S6 & 3a; drops `{757}` vs S5: `-8.01% .. -9.25%`).

- **`k = 21` floor** (`p ≥ 29 \ {43}`):
  - **Track `G`**: **`135` primes (`[29..829]`, `ln D = 795.6316`) → `133` primes (`[29..823]`, `ln D = 782.1936`, margin `+0.4660`)**
  - **Top primes dropped (vs both S6 and S5)**: **`{829, 827}`** (`2` top primes!)
  - **Search-cost savings under $\sum p^\alpha$**:
    - `α = 8.5`: **`-13.97%`**
    - `α = 9.0`: **`-14.63%`**
    - `α = 9.5`: **`-15.27%`**
    - `α = 10.0`: **`-15.91%`**
  - **Track `P`**: `139` primes (`p ≤ 859`, S5) → `138` primes (`p ≤ 857`, `ln D = 815.8660`, S6 & 3a; drops `{859}` vs S5: `-7.03% .. -8.06%`).

### 2b. Canonical `StagedCellsW20` / `StagedCellsW21` Lists (`Track G / baseLcm`)

| List | Consecutive S5 → S6 → **New** | Consecutive Primes Dropped (vs S6 / vs S5) | Consecutive Savings (`α = 8.5..10.0`, vs S6 / vs S5) | Emitted U-Curve Knapsack in Lean (`StagedCellsW*`) |
|---|---|---|---|---|
| `k = 20` `p_gt_20` | `121 [..727]` → `120 [..719]` → **`119 [..709]`** (`682.76`) | **`{719}`** / **`{719, 727}`** | `8.71%..10.16%` / `16.69%..19.31%` | `119` primes `[23..739]` (`ln D = 682.87`, `+1.81`) |
| `k = 20` `p_ge_347` | `105 [..1031]` → `104 [..1021]` → **`103 [..1019]`** (`684.66`) | **`{1021}`** / **`{1021, 1031}`** | `6.08%..6.96%` / `11.90%..13.60%` | `103` primes `[347..1039]` (`ln D = 684.71`, `+3.66`) |
| `k = 21` `p_gt_21` | `136 [..827]` → `136 [..827]` → **`134 [..821]`** (`782.38`) | **`{823, 827}`** / **`{823, 827}`** | `14.58%..16.69%` / `14.58%..16.69%` | `134` primes `[23..839]` (`ln D = 782.40`, `+0.67`; `-13.16%..-14.76%` vs S6 `StagedCellsW21`) |
| `k = 21` `p_ge_401` | `118 [..1193]` → `117 [..1187]` → **`116 [..1181]`** (`786.49`) | **`{1187}`** / **`{1187, 1193}`** | `5.69%..6.62%` / `10.98%..12.70%` | `116` primes `[401..1217]` (`ln D = 786.54`, `+4.81`) |

*(Note: `lr-wbounds` `knapsack_prime_list` emits U-curve-cost-optimal prime sets in `StagedCellsW20/W21` favoring smooth `p - 1` residue classes; both the U-curve Lean sets and consecutive sets shrink by 1–2 primes.)*

---

## 3. Technical Improvements Implemented

1. **`tools/genum` (`lr-genum-v2.0.0`, `enum_search.rs`, `riesz.rs`, `main.rs`)**:
   - Upgraded row-symmetry branch-and-bound + Riesz pruning and verified bit-for-bit regression equivalence against `v1.0.0` via `lr-genum crosscheck18` (all 30 `n18_SetII` cells exact match) and `cargo test --release` (`2/2` pass).
   - Computed deep zero-admitted-basis (`admitted_bases = 0`) cell caps across **18 cells for `n = 19`** and **21 cells for `n = 20`** (`tools/genum/genum_caps_k18_k21.json`, emitted to `LonelyRunner/Sieve/GenumCaps.lean`):
     - **`n = 19` (`k = 20`)**: `(5, 8): 449 → 312`, `(5, 9): 549 → 499`, `(5, 10): 1349 → 699`, `(5, 11): 1593 → 899`, `(5, 12..19): 1599..1999 → 849`, `(6, 7): 4999 → 3499`, `(6, 8): 9999 → 5749`, `(6, 9): 31999 → 14799`, `(6, 10): 39375 → 23499`, `(6, 11): 37125 → 31799`, `(7, 9): 420175 → 180075`.
     - **`n = 20` (`k = 21`)**: `(5, 8): 299 → 139`, `(5, 9): 449 → 319`, `(5, 10): 1199 → 549`, `(5, 11): 1415 → 699`, `(5, 12..20): 1149..1799 → 699`, `(6, 7): 4999 → 3196`, `(6, 8): 8499 → 5049`, `(6, 9): 28999 → 14499`, `(6, 10): 36499 → 21999`, `(6, 11): 37125 → 32999`, `(6, 16): NONE → 36499`, `(6, 17): NONE → 39999`, `(7, 9): 293119 → 180075`.
   - Crucially, capping the previously high large-`a` `r = 5` cells (`a = 11..20`) and `(5, 8)` / `(6, 8)` shattered the `st = 4..10` Stage-2 pinch point that had previously stalled Track `G` 6–8 nats above `rppW`.

2. **Pure-Kernel `RelationCaps` (`LonelyRunner/Sieve/RelationCapsCore.lean`, `tools/wbounds/src/sc_caps.rs`)**:
   - Formalized two new unconditional pure-kernel support/Gram-cap bounds in `RelationCapsCore.lean`:
     1. **`hyperplaneOddWtCap` (`card_supps_le_hyperplaneOddWtCap`)**: GF(2) orthogonal-complement hyperplane double-counting over $\mathbb{F}_2^a$ bounding odd-weight supports inside `span_ℚ(h_0..h_{j-1})` whenever `a - j ≥ 1`.
     2. **`checkSeq333_dedup_20` (`checkSeq333_dedup_20_sound`)**: deduplicated weight-3 support counting for `(3, 3, 3, ...)` prefixes via linear independence of `vecQ (h_0..h_2)`.
   - Tightened **91/92** `scCap19` cells and **97/100** `scCap20` cells (`RelationCaps19.lean` and `RelationCaps20.lean` verified cleanly via `decide +kernel` with zero errors and zero warnings).

3. **`tools/wbounds` Stage-2 Optimization (`tools/wbounds/src/staged_w.rs`)**:
   - Added Stage-0 `W`-slice `b_init_rat` initialization (`cells_cur_is_init_w`), increased `max_stages` to `48`, tightened `solve_interval_stage2_sound` `b_prior` slack (`0.02 → 0.002`) and `step_shifts_pdd` target slack (`0.001 → 0.0002`), and refined the adaptive cushion ladder (`0.005`, `+0.005`, `+0.01`, `+0.025`, `+0.10`, `cm = (cushion * 0.4).clamp(0.002, 0.02)`).
   - Verified `cargo test --release` (`7/7` pass) and `lr-wbounds verify-w` (`8/8` tracks exact-rational PASS in `7.47s`).

---

## 4. Verification Summary

- **Lean Build (`lake build`)**:
  ```
  lake build LonelyRunner.Sieve.RelationCapsCore LonelyRunner.Sieve.RelationCaps17 \
    LonelyRunner.Sieve.RelationCaps18 LonelyRunner.Sieve.RelationCaps19 \
    LonelyRunner.Sieve.RelationCaps20 LonelyRunner.Sieve.RelationCaps \
    LonelyRunner.Sieve.GenumCaps LonelyRunner.Sieve.StagedCellsW20 \
    LonelyRunner.Sieve.StagedCellsW21
  Build completed successfully (18424 jobs).
  ```
  **0 errors, 0 warnings, 0 `sorry`, 0 new `native_decide`.**

- **Axiom Audit (`lake env lean --stdin`)**:
  ```
  'LonelyRunner.RelationCaps.rankR_det_le_scCap19' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.RelationCaps.rankR_det_le_scCap20' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.StagedCellsW20.lonelyRunnerPosInt_W_19_G_baseLcm_p_gt_20' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.StagedCellsW20.lonelyRunnerPosInt_W_19_G_baseLcm_p_ge_347' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.StagedCellsW20.lonelyRunnerPosInt_W_19_P_baseLcm_p_gt_20' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.StagedCellsW21.lonelyRunnerPosInt_W_20_G_baseLcm_p_gt_21' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.StagedCellsW21.lonelyRunnerPosInt_W_20_G_baseLcm_p_ge_401' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.StagedCellsW21.lonelyRunnerPosInt_W_20_P_baseLcm_p_gt_21' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

- **Rust Tooling & Exact-Rational Verifier**:
  - `cargo test --release --manifest-path tools/genum/Cargo.toml`: `2 passed, 0 failed` (`0` warnings) + `lr-genum crosscheck18`: 30/30 `n18_SetII` cells bit-for-bit identical to `v1.0.0`.
  - `cargo test --release --manifest-path tools/wbounds/Cargo.toml`: `7 passed, 0 failed` (`0` warnings).
  - `lr-wbounds verify-w`: `All 8 W-sliced tracks verified cleanly in 7.47s!`

- **Scope Compliance**: Zero touches to frozen files (`FastSieve.lean`, `ProductBound.lean`, `ZonotopeKannan.lean`, `ProductBoundQ.lean`) or out-of-scope files (`CompositeTight*.lean`, `PrimePowerGate.lean`, `tools/solver/`, `tools/fleet/`).

