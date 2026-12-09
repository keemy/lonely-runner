# Lean Closures: Band-1 Small-Modulus Tight-Lift Analysis (`k = 20 p = 37`, `k = 21 p = 41`) & `tools/genum` `thmk_cert_n_eq_a` Bug Fix

## Executive Summary

1. **Band-1 Small-Modulus Analysis (`k = 20 p = 37` and `k = 21 p = 41`):**
   - Added pure-kernel additive Lean 4 modules [`LonelyRunner/Sieve/CompositeTightK20Small.lean`](../LonelyRunner/Sieve/CompositeTightK20Small.lean) and [`LonelyRunner/Sieve/CompositeTightK21Small.lean`](../LonelyRunner/Sieve/CompositeTightK21Small.lean) (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
   - **Proved Band-1 level-1 tight-orbit uniqueness & pure-kernel divisibility gates** (`isTightLift_19_37_of_not_hasLR`, `dvd_37_of_not_hasLR_of_tightLift`; `isTightLift_20_41_of_not_hasLR`, `dvd_41_of_not_hasLR_of_tightLift`), completely discharging the `l1_covers = 1` search in pure kernel Lean with zero solver axiom.
   - **Formally proved exact mathematical obstructions** explaining why `Q = 37` (`k = 20`) and `Q = 41` (`k = 21`) cannot be closed by `CompositeTight`-style `HypTightH` (or even the full `1 / (20 · 37)` grid + `few_exc` + `W`-rule for `k = 20 p = 37`):
     - `not_diagLift_19_4_at_37`, `not_diagLift_19_5_at_37` $\implies$ `not_hypTightH_19_37 : ¬ HypTightH 19 37`.
     - `exists_primitive_witnessFree_19_740`: explicit injective, positive, primitive (`speedGcd = 1`) tight lift modulo `37` that is witness-free on all `740` grid points of `1 / (20 · 37)` while passing `few_exc` (`2` odd coordinates, `18` non-multiples of `5`) and the `d = 4` weighted-shift rule.
     - `not_diagLift_20_3_at_41`, `not_diagLift_20_7_at_41` $\implies$ `not_hypTightH_20_41 : ¬ HypTightH 20 41`.
2. **`tools/genum` `thmk_cert_n_eq_a` (`a < n`) Soundness Bug Fix & Clean Low Track `G` Re-Emission:**
   - Fixed [`tools/genum/src/main.rs`](../tools/genum/src/main.rs) via `thmk_n_eq_a_sound(n, a) := (a == n)`, enforcing `mOut = n - a = 0` before applying `n = a` Theorem-K refutation in `run_and_serialize_cell` and the `cell` CLI subcommand.
   - Added Rust regression test `test_thmk_enforces_a_eq_n_rejects_a_lt_n` covering `a < n` (`n = 11 (2,4)` and `n = 15 (4,6)`); `cargo test --release --manifest-path tools/genum/Cargo.toml` passes **3/3** (`0` warnings, `42.38s`).
   - Re-ran fixed `lr-genum` on all **19** affected cells (`n = 11..17`), added clean tables `genumCaps11_clean..genumCaps16_clean` in [`LonelyRunner/Sieve/GenumCapsLow.lean`](../LonelyRunner/Sieve/GenumCapsLow.lean) (preserving legacy `genumCaps11..16` for unowned modules), re-emitted clean [`scripts/staged_cells_w_low_data.json`](../scripts/staged_cells_w_low_data.json) and [`LonelyRunner/Sieve/StagedCellsWLowG.lean`](../LonelyRunner/Sieve/StagedCellsWLowG.lean), and added full-table clean verification theorems in [`LonelyRunner/Sieve/GenumVerifiedLow.lean`](../LonelyRunner/Sieve/GenumVerifiedLow.lean) (`hasRelationCellCaps_{11,13,14}_clean`: `15/15`, `16/16`, `21/21` = **100%** verified; `0` `thmk_cert_n_eq_a`-excluded cells across all of `n = 11..16`).

---

## 1. Band-1 Small-Modulus Analysis (`k = 20 p = 37`, `k = 21 p = 41`)

### Pure-Kernel Theorems Landed

| Module | Theorem | Statement Summary | Axioms |
|---|---|---|---|
| `CompositeTightK20Small.lean` | `isTightLift_19_37_of_not_hasLR` | `¬ 37 ∣ speedProd v → ¬ HasLR v → IsTightLift 19 37 v` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK20Small.lean` | `dvd_37_of_not_hasLR_of_tightLift` | Any `Q = 37` tight-lift closure forces `37 ∣ speedProd v` (no solver axiom) | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK20Small.lean` | `not_diagLift_19_4_at_37` | `∃ m, WitnessFreeLift 19 37 4 m ∧ ¬ DiagLift 19 4 m` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK20Small.lean` | `not_diagLift_19_5_at_37` | `∃ m, WitnessFreeLift 19 37 5 m ∧ ¬ DiagLift 19 5 m` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK20Small.lean` | `not_hypTightH_19_37` | `¬ HypTightH 19 37` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK20Small.lean` | `exists_primitive_witnessFree_19_740` | Primitive tight lift mod `37` witness-free on all `740` points of `1/(20·37)` passing `few_exc` (`2` odd, `18` non-5) | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK21Small.lean` | `isTightLift_20_41_of_not_hasLR` | `¬ 41 ∣ speedProd v → ¬ HasLR v → IsTightLift 20 41 v` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK21Small.lean` | `dvd_41_of_not_hasLR_of_tightLift` | Any `Q = 41` tight-lift closure forces `41 ∣ speedProd v` (no solver axiom) | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK21Small.lean` | `not_diagLift_20_3_at_41` | `∃ m, WitnessFreeLift 20 41 3 m ∧ ¬ DiagLift 20 3 m` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK21Small.lean` | `not_diagLift_20_7_at_41` | `∃ m, WitnessFreeLift 20 41 7 m ∧ ¬ DiagLift 20 7 m` | `[propext, Classical.choice, Quot.sound]` |
| `CompositeTightK21Small.lean` | `not_hypTightH_20_41` | `¬ HypTightH 20 41` | `[propext, Classical.choice, Quot.sound]` |

### Explicit Obstruction Witnesses (Verified by Pure Kernel `decide` / `decide +kernel`)

- `K = 19, Q = 37, d = 4` (`G = 148`): `m = [2, 0, 0, 2, 1, 3, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]`
- `K = 19, Q = 37, d = 5` (`G = 185`): `m = [1, 0, 2, 2, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]`
- `K = 19, Q = 37, D = 20` (`G = 740`): `x = [38, 594, 484, 300, 42, 672, 44, 452, 194, 528, 566, 641, 124, 532, 274, 16, 572, 129, 722]` (`speedGcd = 1`, `2` odd coords `641, 129`, `18` non-5 coords, `W`-rule weight `16 ≥ 4` at `d = 4`, witness-free on all `740` grid points)
- `K = 20, Q = 41, d = 3` (`G = 123`): `m = [1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]`
- `K = 20, Q = 41, d = 7` (`G = 287`): `m = [4, 0, 4, 1, 6, 3, 4, 3, 0, 1, 0, 3, 3, 3, 0, 0, 0, 4, 0, 5]`

---

## 2. `tools/genum` `thmk_cert_n_eq_a` Bug Fix & Re-Run on All 19 Affected Cells

### Root Cause & Fix
`tools/genum/src/thmk.rs::find_thmk_cert` verifies `RelationCapsCore.checkThmKCert` at `n = a` (`mOut = n - a = 0` outside runners). Previously, `tools/genum/src/main.rs` invoked `find_thmk_cert(..., job.a)` even when `job.a < n` (`mOut > 0`) and set `maxg_final = g_min - 1` (e.g. `0`), falsely eliminating surviving orbits on 19 low/mid-`n` cells. Fixed by gating `effective_thmk = job.run_thmk && thmk_n_eq_a_sound(n, job.a)` where `thmk_n_eq_a_sound(n, a) := (a == n)`.

### Re-Run Results Across All 19 Affected Cells (`lr-genum cell --gmin 1 --thmk --threads 12`)

| `n` (`k`) | Cell `(r, a)` | `mOut = n - a` | Old Buggy `maxg` | Corrected `maxg_pre_thmk = maxg_final` | Surviving Orbits | Time |
|---:|---|---:|---:|---:|---:|---:|
| `11` (`12`) | `(2, 4)` | `7` | `0` | `9` | `1` | `0.086s` |
| `11` (`12`) | `(3, 5)` | `6` | `0` | `39` | `5` | `0.086s` |
| `11` (`12`) | `(3, 6)` | `5` | `0` | `75` | `21` | `0.090s` |
| `11` (`12`) | `(4, 5)` | `6` | `55` | `100` | `5` | `0.087s` |
| `11` (`12`) | `(4, 6)` | `5` | `0` | `525` | `229` | `0.112s` |
| `12` (`13`) | `(3, 5)` | `7` | `0` | `39` | `5` | `0.083s` |
| `12` (`13`) | `(3, 6)` | `6` | `0` | `49` | `12` | `0.089s` |
| `12` (`13`) | `(4, 5)` | `7` | `55` | `100` | `4` | `0.085s` |
| `12` (`13`) | `(4, 6)` | `6` | `0` | `350` | `137` | `0.098s` |
| `13` (`14`) | `(3, 5)` | `8` | `0` | `39` | `2` | `0.086s` |
| `13` (`14`) | `(4, 6)` | `7` | `0` | `245` | `89` | `0.095s` |
| `14` (`15`) | `(3, 6)` | `8` | `0` | `45` | `2` | `0.084s` |
| `14` (`15`) | `(4, 6)` | `8` | `0` | `225` | `40` | `0.088s` |
| `14` (`15`) | `(4, 7)` | `7` | `99` | `276` | `86` | `0.095s` |
| `15` (`16`) | `(4, 6)` | `9` | `0` | `225` | `19` | `0.085s` |
| `15` (`16`) | `(4, 7)` | `8` | `0` | `216` | `22` | `0.083s` |
| `15` (`16`) | `(5, 6)` | `9` | `179` | `945` | `114` | `0.102s` |
| `16` (`17`) | `(4, 6)` | `10` | `0` | `133` | `6` | `0.078s` |
| `17` (`18`) | `(5, 7)` | `10` | `0` | `963` | `157` | `0.425s` |

---

## 3. Clean `k = 12..16` Track `G` Bound Deltas (`ΔB`) & In-Lean Verification Coverage

Removing the 18 `thmk_cert_n_eq_a`-buggy cells from `genumCaps11_clean..genumCaps16_clean` (`LonelyRunner/Sieve/GenumCapsLow.lean`) and re-running `lr-wbounds build-w-low --shift-den 128` produces the following exact sound Track `G / baseLcm` bounds in `scripts/staged_cells_w_low_data.json` and `LonelyRunner/Sieve/StagedCellsWLowG.lean`:

| `k` (`n`) | Old Track `G` `B_scen` (buggy) | Clean Track `G` `B_scen` | `ΔB` (nats) | Clean `B_target` | `GenumVerifiedLow` Coverage (`genumCaps*_clean`) |
|---:|---:|---:|---:|---:|---|
| **12** (`11`) | `173.7118` | `180.0238` | `+6.3120` | `180.0277` | **`15/15` (100%, `hasRelationCellCaps_11_clean`)** |
| **13** (`12`) | `214.5479` | `221.7805` | `+7.2326` | `221.7840` | `20/21` (`0` `thmk` excluded; only `(5,7)` >200MB uncompacted) |
| **14** (`13`) | `265.3710` | `274.5116` | `+9.1406` | `274.5307` | **`16/16` (100%, `hasRelationCellCaps_13_clean`)** |
| **15** (`14`) | `314.3556` | `326.4737` | `+12.1181` | `326.4737` | **`21/21` (100%, `hasRelationCellCaps_14_clean`)** |
| **16** (`15`) | `375.3073` | `386.2568` | `+10.9495` | `386.2614` | `16/18` (`0` `thmk` excluded; only `(5,7),(6,8)` >200MB uncompacted) |
| **17** (`16`) | *(unowned `StagedCellsW17`)* | — | — | — | `25/26` (`0` `thmk` excluded; only `(5,7)` >200MB uncompacted) |

---

## 4. Verification Summary

- **Rust tests (`tools/genum`):** `cargo test --release --manifest-path tools/genum/Cargo.toml` — **3/3 PASS** (`test_thmk_enforces_a_eq_n_rejects_a_lt_n`, `test_thmk_certs_n18`, `test_symmetry_equivalence_4_6_5_6_5_7`), `0` warnings, `42.38s`.
- **Lean build:** `lake build LonelyRunner.Sieve.GenumCapsLow LonelyRunner.Sieve.StagedCellsWLowG LonelyRunner.Sieve.GenumVerifiedLow LonelyRunner.Sieve.CompositeTightK20Small LonelyRunner.Sieve.CompositeTightK21Small` — **PASS** (`18715` jobs, `0` errors, `0` warnings).
- **Axiom audit (`#print axioms`):**
  - `CompositeTightK20Small`, `CompositeTightK21Small`, `GenumCapsLow`, `StagedCellsWLowG`: `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
  - `GenumVerifiedLow`: `genumCaps{12,15,16}_verified_subset_clean` strictly `[propext]`; `hasRelationCellCaps_{11,13,14}_clean` uses strictly `[propext, Classical.choice, Quot.sound]` plus the precompiled `Genum` shard `native_decide` axioms (unchanged; `FastGenum.lean` untouched).
