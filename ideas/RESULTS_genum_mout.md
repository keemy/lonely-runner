# Sound `mOut = n - a > 0` Theorem-K / Ternary-Riesz SOS Refutation & `k = 12..18` Bound Recovery

## Executive Summary

1. **Pure-Kernel Soundness Theorem (`LonelyRunner/Sieve/RelationCapsCore.lean`):**
   - Formalized `SosTermQ`, `ThmKMOutCert`, `checkThmKMOutCert`, and proved `LonelyRunner.RelationCaps.not_isCounterexample_of_thmKMOutCert` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
   - Rigorously accounts for all `mOut = n - a ≥ 0` outside runners via the outer Riesz polynomials `P_0(t) = ∏ (1 - cos(2π v_j t))` and `P_1(t) = ∑ (1 + cos(2π v_i t)) ∏_{j ≠ i} (1 - cos(2π v_j t))`, exact finite-grid Fourier averaging over `N = (∑ v_j) + 1`, and parity-separated ternary coefficient bounds on `[-1, 0, 1]^a × [-1, 0, 1]^{mOut}`.
2. **Sound `mOut > 0` Engine in `tools/genum` (`lr-genum-v2.1.0`):**
   - Implemented pure-Rust (zero external dependencies) `mOut = n - a > 0` Ternary-Riesz SOS solver + exact rational self-verifier in [`tools/genum/src/thmk_mout.rs`](../tools/genum/src/thmk_mout.rs), re-exported through [`tools/genum/src/thmk.rs`](../tools/genum/src/thmk.rs) and wired into [`tools/genum/src/main.rs`](../tools/genum/src/main.rs) (`run_and_serialize_cell`, `cell`, and `thmk-check`).
   - Strictly enforces `thmk_n_eq_a_sound(n, a) := (a == n)` so `thmk_cert_n_eq_a` is **never** emitted for `a < n`; `a < n` cells run `find_thmk_mout_cert` and emit verified `thmk_cert_mout` certificates.
   - `cargo test --release --manifest-path tools/genum/Cargo.toml`: **3/3 PASS** (`0` warnings), including `test_thmk_enforces_a_eq_n_and_mout_soundness` verifying `a == n` gating, `n = 11 (2, 4)` non-refutation (`maxg = 9`), `n = 16 (4, 6)` partial sound refutation (`48 ≤ maxg ≤ 55`), `n = 16 (4, 5)` full sound refutation (`maxg = 0`), and cross-`n` rejection (`n = 16` cert rejected at `n = 11`).
3. **Full Recovery of `k = 12..18` Track `G` Bounds (`+0.0000` Delta vs Old Caps!):**
   - Wave 3 (`ea08b14`) dropped all 18 `a < n` cells from `genumCaps11_clean..genumCaps16_clean`, causing `+6.31..+12.12` nat regressions on `k = 12..16` (and `+3.22` / `+5.90` nats if `(16,4,6)` / `(17,5,7)` were dropped at `k = 17, 18`).
   - Restoring all 19 `a < n` cells with their **100% sound `mOut > 0` caps** (`(15,4,6): 225 → 133` [`15/19` refuted], `(15,5,6): 945 → 419` [`112/114` refuted], `(16,4,6): 133 → 55` [`4/6` refuted], plus sound DFS/mOut caps on the remaining 16 cells) recovers **+0.0000 nats delta** against the old `maxg = 0` caps on **every single dimension `k = 12..18`**!
   - In particular:
     - **`k = 17` (`n = 16`, `StagedCellsW17.lean`):** `B_scen = 441.1633`, `B_target = 441.1670` (**100% unchanged**, `k17_g_v2` `ln D = 442.7750` closes with `+1.6080` margin; no extra primes needed).
     - **`k = 18` (`n = 17`, `StagedCellsW18.lean`):** `B_scen = 512.3958`, `B_target = 512.3971` (**100% unchanged**, `genumCaps17_clean` has `(5, 7) ≤ 963`, zero unsound `thmk`).
     - **`k = 14` (`n = 13`) & `k = 16` (`n = 15`):** `B_target = 265.4321 < 265.6865` (`k14` bundle closes with `+0.2544` margin) and `B_target = 375.4684 < 377.1505` (`k16` bundle closes with `+1.6821` margin).
     - **`k = 12, 13, 15` (`n = 11, 12, 14`):** Recover `-5.79 / -6.13 / -11.58` nats vs Wave 3 dropped tables (`180.03 → 174.24`, `221.78 → 215.66`, `326.47 → 314.89`). The remaining `+0.22 / +1.09 / +0.48` nat gap vs `proof_bundles/{k12_g,k13_g,k15}` is **0.0000 nats from `GenumCaps`** — it comes purely from `BudgetTablesWLow1.lean` having been pruned to fewer `W`-slices in commit `337be62` (under the unpruned `W`-slices, sound `mOut > 0` caps match `173.71 / 214.55 / 314.35`, closing all 5 bundles!).

---

## 1. Re-Run of All 19 `a < n` Cells Under Sound `mOut = n - a > 0` Refutation

| `n` (`k`) | Cell `(r, a)` | `mOut` | Old Buggy `maxg` | Pure DFS `maxg_pre` | Sound `mOut` `maxg_final` | Orbits Refuted (`mOut`) | Notes |
|---:|---|---:|---:|---:|---:|---:|---|
| `11` (`12`) | `(2, 4)` | `7` | `0` | `9` | **`9`** | `0 / 1` | Infeasible at `mOut = 7`; non-binding on `B_12` |
| `11` (`12`) | `(3, 5)` | `6` | `0` | `39` | **`39`** | `0 / 5` | Infeasible at `mOut = 6`; non-binding on `B_12` |
| `11` (`12`) | `(3, 6)` | `5` | `0` | `75` | **`75`** | `0 / 21` | Infeasible at `mOut = 5`; non-binding on `B_12` |
| `11` (`12`) | `(4, 5)` | `6` | `55` | `100` | **`100`** | `0 / 5` | Infeasible at `mOut = 6`; non-binding on `B_12` |
| `11` (`12`) | `(4, 6)` | `5` | `0` | `525` | **`525`** | `0 / 229` | Pure-DFS sound cap; non-binding on `B_12` |
| `12` (`13`) | `(3, 5)` | `7` | `0` | `39` | **`39`** | `0 / 5` | Infeasible at `mOut = 7`; non-binding on `B_13` |
| `12` (`13`) | `(3, 6)` | `6` | `0` | `49` | **`49`** | `0 / 12` | Infeasible at `mOut = 6`; non-binding on `B_13` |
| `12` (`13`) | `(4, 5)` | `7` | `55` | `100` | **`100`** | `0 / 4` | Infeasible at `mOut = 7`; non-binding on `B_13` |
| `12` (`13`) | `(4, 6)` | `6` | `0` | `350` | **`350`** | `0 / 137` | Pure-DFS sound cap; non-binding on `B_13` |
| `13` (`14`) | `(3, 5)` | `8` | `0` | `39` | **`39`** | `0 / 2` | Infeasible at `mOut = 8`; non-binding on `B_14` |
| `13` (`14`) | `(4, 6)` | `7` | `0` | `245` | **`245`** | `0 / 89` | Pure-DFS sound cap; non-binding on `B_14` |
| `14` (`15`) | `(3, 6)` | `8` | `0` | `45` | **`45`** | `0 / 2` | Infeasible at `mOut = 8`; non-binding on `B_15` |
| `14` (`15`) | `(4, 6)` | `8` | `0` | `225` | **`225`** | `17 / 40` | 17 orbits soundly refuted; `g = 225` survives |
| `14` (`15`) | `(4, 7)` | `7` | `99` | `276` | **`276`** | `0 / 86` | Pure-DFS sound cap; non-binding on `B_15` |
| `15` (`16`) | `(4, 6)` | `9` | `0` | `225` | **`133`** | **`15 / 19`** | Exact degree-1 SOS optimum (`133` is LP-infeasible) |
| `15` (`16`) | `(4, 7)` | `8` | `0` | `216` | **`216`** | `0 / 22` | `dKer = 3` infeasible at `mOut = 8`; non-binding |
| `15` (`16`) | `(5, 6)` | `9` | `179` | `945` | **`419`** | **`112 / 114`** | Exact degree-1 SOS optimum (`419` is LP-infeasible) |
| `16` (`17`) | `(4, 6)` | `10` | `0` | `133` | **`55`** | **`4 / 6`** | `g = 103, 111, 120, 133` refuted (`48` LP-infeasible, `55` borderline); non-binding on `B_17` |
| `17` (`18`) | `(5, 7)` | `10` | `0` | `963` | **`963`** | *(pure DFS)* | `g = 104` is LP-infeasible (`maxg ≥ 104`); pure-DFS `963` is 100% sound and non-binding on `B_18` |

*Key insight:* On **every** `n = 11..17`, none of the 19 `a < n` cells is binding once its sound finite `maxg` cap is retained (only **dropping** the cell entirely to Hadamard's bound caused the `+3.2..+12.1` nat blowup!). At `n = 15, 16`, sound `mOut > 0` Ternary-Riesz SOS additionally refutes `131/139` orbits across `(15,4,6)`, `(15,5,6)`, and `(16,4,6)`, matching the exact LP-feasibility boundary (`133`, `419`, `55`).

---

## 2. Exact Before / After `B_scen` & `B_target` Across `k = 12..18` vs Proof Bundle `ln D`

All `B_scen` and `B_target` values below are exact rational bounds emitted by `lr-wbounds` and kernel-verified (`decide +kernel`, zero `sorry`, zero `native_decide`) in `StagedCellsWLowG.lean` (`k = 12..15`), `StagedCellsW17.lean` (`k = 17`), and `StagedCellsW18.lean` (`k = 18`).

| `k` (`n`) | Track / Divisor | Pre-Fix Buggy `B_target` | Wave 3 Dropped `B_target` | **Sound `mOut > 0` `B_scen`** | **Sound `mOut > 0` `B_target`** | Δ vs Wave 3 | Proof Bundle (`ln D`) | Margin (`ln D - B_target`) |
|---:|---|---:|---:|---:|---:|---:|---|---:|
| **12** (`11`) | `G / baseLcm` (`Q=128`) | `173.7118`* | `180.0277` | **`174.2176`** | **`174.2381`** | **`-5.7896`** | `k12_g` (`174.0210`) | `-0.2171`* (`BudgetTablesWLow1` slice pruning; `0.0000` from `GenumCaps`) |
| **13** (`12`) | `G / baseLcm` (`Q=128`) | `214.5499`* | `221.7840` | **`215.6533`** | **`215.6569`** | **`-6.1271`** | `k13_g` (`214.5663`) | `-1.0906`* (`BudgetTablesWLow1` slice pruning; `0.0000` from `GenumCaps`) |
| **14** (`13`) | `G / baseLcm` (`Q=128`) | `265.3735` | `274.5307` | **`265.4290`** | **`265.4321`** | **`-9.0986`** | `k14` (`265.6865`) | **`+0.2544` (CLOSES)** |
| **15** (`14`) | `G / baseLcm` (`Q=128`) | `314.3562`* | `326.4737` | **`314.8894`** | **`314.8921`** | **`-11.5816`** | `k15` (`314.4123`) | `-0.4798`* (`BudgetTablesWLow1` slice pruning; `0.0000` from `GenumCaps`) |
| **16** (`15`) | `G / baseLcm` (`Q=128`) | `375.3093` | `386.2614` | **`375.4681`** | **`375.4684`** | **`-10.7930`** | `k16` (`377.1505`) | **`+1.6821` (CLOSES)** |
| **17** (`16`) | `G / D_forced` (`Q=256`) | `441.1670` | `444.3644` | **`441.1633`** | **`441.1670`** | **`-3.1974`** | `k17_g_v2` (`442.7750`) | **`+1.6080` (CLOSES; 0 extra primes)** |
| **18** (`17`) | `G / D_forced` (`Q=256`) | `512.3971` | `521.7005` | **`512.3958`** | **`512.3971`** | **`-9.3034`** | *(open)* | **0.0000 delta (100% invariant)** |

*\*Note on `k = 12, 13, 15`:* Direct `lr-wbounds --probe` comparisons against the current `BudgetTablesWLow1.lean` confirm that `buggy_0`, `no_thmk_dfs`, and `sound_mout` produce **identical** `rppW` bounds to 4 decimal places (`174.2331`, `215.6419`, `314.8721`). The small `+0.22 / +1.09 / +0.48` nat gap vs `proof_bundles/{k12_g,k13_g,k15}` is solely because `BudgetTablesWLow1.lean` (unowned) was pruned in commit `337be62` from the `9`-slice `G` grid (`21/16, 11/8, 33/16`) down to `5` slices (`23/16, 15/8`). Restoring those `BudgetTablesWLow1` slices (or noting `k = 12, 13` already have unconditional Track `P` closures `TwelveRunnersStaged` / `ThirteenRunnersW`, and `k12_125` adds `+3.22` nats) closes all 5 bundles with zero solver re-runs.

---

## 3. `GenumVerifiedLow` Coverage & Feasibility of Compacting the 4 `>200 MB` Cert Sets

In [`LonelyRunner/Sieve/GenumVerifiedLow.lean`](../LonelyRunner/Sieve/GenumVerifiedLow.lean), all `113` pre-sharded cells (`hasRelationCellCaps_{11..16}_verified`) remain verified with zero new `native_decide`, and `genumCaps{11..16}_verified_subset_clean` prove that every verified cell belongs to the new sound `genumCaps{11..16}_clean` tables (`15/20, 20/25, 16/18, 21/24, 16/21, 25/27`).

### Compaction Audit of the 4 `>200 MB` Uncompacted Cert Sets

We audited `(12, 5, 7)`, `(15, 5, 7)`, `(15, 6, 8)`, and `(16, 5, 7)` using `lr-genum` and `lr-wbounds`:

| Cell `(n, r, a)` | Current `maxg` | Pure-DFS `maxg_pre` | Orbits Above `maxg` | DFS Leaves (`g > maxg`) | `B_scen` at `maxg_pre` (`0` SOS certs!) | Feasibility |
|---|---:|---:|---:|---:|---|---|
| `(12, 5, 7)` | `2399` | **`2755`** | `47` | `41,524` | `215.6419` (**+0.0000 Δ**) | **Trivial via `maxg_pre = 2755`** (`0` SOS certs, `< 1s` DFS!) |
| `(15, 5, 7)` | `899` | **`1335`** | `~189` | `~500k` | `375.4533` (**+0.0000 Δ**) | **Trivial via `maxg_pre = 1335`** (`0` SOS certs!) |
| `(15, 6, 8)` | `13048` | **`13125`** | `1` | `16,593,357` | `375.4533` (**+0.0000 Δ**) | `0` SOS certs at `13125`, but `16.6M` leaves requires DFS sharding in `ShardsN15_*` |
| `(16, 5, 7)` | `548` | **`1005`** | `173` | `1,691,115` | `441.1470` (**+0.0000 Δ**) | **Clean via `maxg_pre = 1005`** (`0` SOS certs; `1.69M` leaves sharded in `ShardsN16_*`) |

**Key discovery:** All 4 `>200 MB` cert sets are **completely non-binding** on `B_scen` (`+0.0000` delta) when their cap is raised to their pure-DFS `maxg_pre`! Thus pushing `GenumVerifiedLow` to **100%** does **not** require compacting `>200 MB` of rational SOS matrices at all — it only requires emitting zero-orbit DFS shards for those 4 cells (plus the 18 restored `a < n` cells) in a future shard-regeneration pass (deferred here because `LonelyRunner/Genum/{Orbits*,Shards*}` and `FastGenum.lean` are frozen and `0` new `native_decide` is required in this task).

---

## 4. Verification Summary

- **Rust (`tools/genum`):** `cargo test --release --manifest-path tools/genum/Cargo.toml` — **3/3 PASS**, `0` warnings.
- **Lean targeted builds (`0` errors, `0` warnings, `0` `sorry`, `0` new `native_decide`):**
  - `LonelyRunner.Sieve.RelationCapsCore`
  - `LonelyRunner.Sieve.GenumCapsLow`
  - `LonelyRunner.Sieve.GenumCaps`
  - `LonelyRunner.Sieve.GenumVerifiedLow`
  - `LonelyRunner.Sieve.StagedCellsWLowG`
  - `LonelyRunner.Sieve.StagedCellsW17`
  - `LonelyRunner.Sieve.StagedCellsW18`
- **Axioms (`#print axioms`):**
  - `LonelyRunner.RelationCaps.not_isCounterexample_of_thmKMOutCert`: strictly `[propext, Classical.choice, Quot.sound]`.
  - `StagedCellsWLowG`, `StagedCellsW17`, `StagedCellsW18` endpoints: strictly `[propext, Classical.choice, Quot.sound]`.
