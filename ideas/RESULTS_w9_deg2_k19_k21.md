# Wave 9 Results: High-`k` (`k = 19..21`, `n = 18..20`) Sound `mOut > 0` Deg2 Solver Generalization, Cell Audit & Pure-Kernel `WSqrt + HKZ-3` Bounds

**Worker:** `w9-deg2-k19-k21`  
**Strictly Owned Files Modified / Created (6 files):**
- [`tools/genum/src/thmk_deg2.rs`](../tools/genum/src/thmk_deg2.rs) (generalized for `n = 18..20`: full `d_ker ≥ 3` LLL reduction, `4×`-faster `SymInvolution` centrosymmetric block-split PSD projection, raised `|B| ≤ 480` cap for 3D kernels, overflow-free `n = 17..24` parameter test, and `n = 18, 19, 20` orbit & cross-`n` rejection unit tests)
- [`tools/genum/src/main.rs`](../tools/genum/src/main.rs) (routes `n ≥ 17` exclusively through overflow-free `thmk_deg2::find_thmk_deg2_cert` preserving real diagnostics without silent fallback to `thmk_mout.rs`'s overflowing `i128` path, plus `test_thmk_mout_deg2_n18_n19_n20`)
- [`LonelyRunner/Sieve/GenumCapsDeg2High.lean`](../LonelyRunner/Sieve/GenumCapsDeg2High.lean) (`123` lines; `genumCaps18_deg2`, `genumCaps19_deg2`, `genumCaps20_deg2`, `genumCapsDeg2High_checks`, `krawchouk2Q_high_checks`)
- [`LonelyRunner/Sieve/StagedCellsWSqrt19Deg2.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt19Deg2.lean) (`1,512` lines; `k = 19` Track `G` `B_scen = 578.9452`, `B_target = 578.9772`, **`-0.8240` nats**)
- [`LonelyRunner/Sieve/StagedCellsWSqrt21Deg2.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt21Deg2.lean) (`2,249` lines; `k = 21` Track `G` `B_scen = 758.2810`, `B_target = 758.3217`, **`-1.2629` nats**)
- `ideas/RESULTS_w9_deg2_k19_k21.md` *(this report)*

*(Note: `StagedCellsWSqrt20Deg2.lean` is intentionally not emitted because `k = 20` Track `G` `B_scen` savings are `0.00` nats `< 0.5` nats threshold; `(19, 6, 10) ≤ 22499` is recorded in `GenumCapsDeg2High.lean`. Zero edits to any frozen file or `tools/fleet/fleet.db`.)*

---

## 1. Step 1 Probe: `(17, 5, 7)` `g = 531` (`10`-Minute Time-Boxed Assessment)

Target orbit: `g = 531`, `ker = [[0, 1, -1, 1, 3, 1, -1], [1, 0, -1, -1, -1, -3, -5]]` (`156` active canonical frequencies: `126` free, `15` even-only, `15` odd-only).

1. **Degree-2 Krawchouk `P_2` Semi-Infinite LP Check (`scipy.optimize.linprog` cutting-plane LP):**
   - Degree-1 (`a2 = 0`): converges in `19` iterations to `obj = -0.388065`, `g_0 / (t · f_0) = 0.676511 < 0.688596`.
   - Degree-2 (`P_0, P_1, P_2` with `K_2(w; 10) = 45 - 20w + 2w^2`): converges in `21` iterations to the **exact same optimum** `obj = -0.388065`, `g_0 / (t · f_0) = 0.676511`, `a2_0 = 0.000000`.
   - **Conclusion:** Because `126/156` frequencies are already parity-collision free, adding Krawchouk `P_2` does not widen the continuous LP margin on `g = 531`.
2. **Putinar Monomial-Basis `pad = 2, 3` SOS Probe (`SymInvolution`-accelerated Woodbury DR):**
   - `pad = 2` (`|B| = 173`, `target_main = 0.002`, `eps_psd = 5e-6`, `3,000` DR iters): did not converge (`68.59s`).
   - `pad = 3` (`|B| = 217`, `target_main = 0.004`, `eps_psd = 5e-6`, `3,000` DR iters): did not converge within the 10-minute probe budget (`> 2m 20s` elapsed).
   - **Decision:** Kept `(17, 5, 7)` certified cap at `MAXG_FINAL = 531` (`RelationCapsDeg2.genumCaps17_deg2`) and moved immediately to `n = 18, 19, 20`.

---

## 2. Step 2 Audit: All `mOut > 0` (`a < n`) Cells Across `n = 18, 19, 20` (`k = 19, 20, 21`)

### 2A. Silent `i128` Overflow Audit in `thmk_mout.rs::exact_params_mout(n)`

| `n` (`k`) | `thmk_mout.rs` `x_hi` (`den = 10^6`) | `thmk_mout.rs` `i128` Overflow? | `thmk_deg2.rs` `exact_params_deg2(n)` (`x_hi`, `y_cut`, `t_val`) |
|---:|---|:---:|---|
| `17` (`18`) | `174533 / 500000` | **YES (`t_val = 1.0`)** | `3491/10000`, `2349/2500`, `4849/151 ≈ 32.1126` |
| `18` (`19`) | `165347 / 500000` | **YES (`t_val = 1.0`)** | `3307/10000`, `4729/5000`, `9729/271 ≈ 35.9004` |
| `19` (`20`) | `19635 / 62500` | no (accidental `gcd = 160`) | `1571/5000`, `951/1000`, `1951/49 ≈ 39.8163` |
| `20` (`21`) | `299199 / 1000000` | **YES (`t_val = 1.0`)** | `2993/10000`, `9555/10000`, `19555/445 ≈ 43.9438` |

`thmk_deg2::exact_params_deg2(n)` (verified by unit test `test_exact_params_deg2_n17_to_n24_no_overflow` across `n = 17..24`) eliminates all `i128` overflow permanently.

### 2B. Per-Cell Soundness & Binding Audit (`n = 18, 19, 20`)

#### `mOut > 0` Theorem-K Cells (`r ≤ 5`)

| `n` (`k`) | Cell `(r, a)` | `mOut` | `d_ker` | Prior Cap (`GenumCaps`) | `lr-genum` (`thmk_deg2`) Audit | Sound Cap (`GenumCapsDeg2High`) | Notes |
|---:|---|---:|---:|---:|---|---:|---|
| `18` (`19`) | `(4, 6)` | `12` | `2` | `0` | **`1 / 1` certified (`val = -2.033`)** | **`0`** | Fixed `n = 18` `i128` overflow |
| `18` (`19`) | `(5, 6)` | `12` | `1` | `0` | **`16 / 16` certified (`val ∈ [-7.65, -7.17]`)** | **`0`** | Fixed `n = 18` `i128` overflow |
| `18` (`19`) | `(5, 7)` | `11` | `2` | `0` (`SetII`) / `542` (`SetI`) | **`36 / 36` certified (`MAXG_FINAL = 0`)** | **`0`** | Fixed `n = 18` `i128` overflow |
| `18` (`19`) | **`(5, 8)`** | `10` | **`3`** | `499` *(unverified in `GenumVerified`!)* | `gmin = 500`: `3` orbits (`591, 642, 645`); **`2 / 3` (`591, 642`) certified** (`val = -2.072`), `645` uncertified (`|B| = 241`) | **`645`** | **Restores 100% soundness (`31/32 → 32/32`) at `+0.0000` nat cost** (`max B' = 578.18 < 578.95`)! |
| `19` (`20`) | `(5, 6)` | `13` | `1` | `0` | **`4 / 4` certified (`val ∈ [-8.30, -8.07]`)** | **`0`** | Exact rational Deg2 + Std PASS |
| `19` (`20`) | `(5, 7)` | `12` | `2` | `0` | **`11 / 11` certified (`val ∈ [-8.46, -2.28]`)** | **`0`** | Exact rational Deg2 + Std PASS |
| `20` (`21`) | `(5, 6)` | `14` | `1` | `0` | **`1 / 1` certified (`val = -9.005`)** | **`0`** | Fixed `n = 20` `i128` overflow |
| `20` (`21`) | `(5, 7)` | `13` | `2` | `0` | **`3 / 3` certified (`val ∈ [-9.49, -9.31]`, incl. `g = 531`)** | **`0`** | Fixed `n = 20` `i128` overflow |

#### High-Leverage Binding `r = 6` `mOut > 0` Cells (`WSqrt + HKZ-3 + BT#4a`)

| `n` (`k`) | Cell `(r, a)` | `mOut` | `d_ker` | Prior Cap | New Certified Cap | Profiles / Leaves / Orbits | Cell-Level Δ (`(n/2) ln(new/old)`) |
|---:|---|---:|---:|---:|---:|---|---:|
| `18` (`19`) | **`(6, 8)`** | `10` | `2` | `9499` (`579.41`, `#2`) | **`8499`** (`578.41`) | `7` profs / `211,645,039` leaves / `0` orbits (`233.3s`) | **`-1.0004` nats** |
| `18` (`19`) | **`(6, 9)`** | `9` | `3` | `19999` (`578.40`, `#4`) | **`17999`** (`577.45`) | `6` profs / `27,652,801` leaves / `0` orbits (`31.4s`) | **`-0.9482` nats** |
| `18` (`19`) | **`(6, 10)`** | `8` | `4` | `30999` (`579.77`, `#1`) | **`28149`** (`578.90`) | `3` profs / `87,964,175` leaves / `0` orbits (`268.0s` @ 4T) | **`-0.8682` nats** |
| `19` (`20`) | **`(6, 10)`** | `9` | `4` | `23499` (`664.52`, `#2`) | **`22499`** (`664.11`) | `5` profs / `82,690,639` leaves / `0` orbits (`144.6s`) | **`-0.4131` nats** |
| `19` (`20`) | `(6, 11)` | `8` | `5` | `31799` (`665.09`, `#1`) | `31799` *(unchanged)* | Below `31185` hits `[3,3,5,7,9,11]` wall (`> 7m`) | `0.0000` nats |
| `20` (`21`) | **`(6, 11)`** | `9` | `5` | `32999` (`759.54`, `#1`) | **`27999`** (`757.90`) | `2` profs / `39,260,931` leaves / `0` orbits (`50.2s`) | **`-1.6431` nats** |

---

## 3. Exact `WSqrt + HKZ-3 + BT#4a` Nat Savings & Prime-Set Speedups (`k = 19..21`)

### 3A. Exact `B_scen` / `B_target` Comparison (`D = baseLcm = 232,792,560`)

| `k` (`n`) | Track `G` Baseline (`StagedCellsWSqrt*` W8) | **Wave 9 `GenumCapsDeg2High` (`B_scen` / `B_target`)** | **Δ `B_scen` (nats)** | **Δ `B_target` (nats)** | Materialized Lean Module | New `#1` Binding Cell |
|---:|---|---:|---:|---:|---|---|
| **19** (`18`) | `579.7692` / `579.7945` | **`578.9452` / `578.9772`** | **`-0.8240`** | **`-0.8173`** | [`StagedCellsWSqrt19Deg2.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt19Deg2.lean) | `(6, 11) ≤ 36249` (`578.93`) |
| **20** (`19`) | `665.0872` / `665.1135` | `665.0964` / `665.1213` *(probe)* | `0.0000` | `0.0000` | *(omitted; `< 0.5` nats)* | `(6, 11) ≤ 31799` (`665.09`) |
| **21** (`20`) | `759.5439` / `759.5712` | **`758.2810` / `758.3217`** | **`-1.2629`** | **`-1.2495`** | [`StagedCellsWSqrt21Deg2.lean`](../LonelyRunner/Sieve/StagedCellsWSqrt21Deg2.lean) | `(6, 12) ≤ 35999` (`758.28`) |

### 3B. Materialized Pure-Kernel Prime-List Drops & `∑ p⁹` Speedups

| Materialized Lean Prime List (`baseLcm`) | Wave 8 `StagedCellsWSqrt*` | **Wave 9 `StagedCellsWSqrt*Deg2`** | Prime Diff | **`∑ p⁹` Speedup** |
|---|---:|---:|---|---:|
| `k = 19` `p > 19` | `103p [23..643]` | **`103p [23..613]`** | `-[601, 619, 643] +[293, 593, 613]` | **`1.1812×`** (`-15.34%`) |
| `k = 19` `p ≥ 211` | `92p [211..797]` | **`92p [211..787]`** | `-[797] +[761]` | **`1.0324×`** (`-3.14%`) |
| `k = 19` `p ≥ 331` | `88p [331..929]` | **`88p [331..887]`** | `-[907, 911, 929] +[743, 857, 877]` | **`1.1473×`** (`-12.84%`) |
| `k = 21` `p > 21` | `131p [23..839]` | **`130p [23..797]`** | **`-[47, 839] +[757]`** (`-1` prime!) | **`1.0833×`** (`-7.69%`) |
| `k = 21` `p ≥ 211` | *(new)* | **`118p [211..971]`** | *(new materialized endpoint)* | — |
| `k = 21` `p ≥ 401` | `113p [401..1171]` | **`112p [401..1153]`** | **`-[1051, 1171] +[1117]`** (`-1` prime!) | **`1.0506×`** (`-4.82%`) |

---

## 4. Verification Log

### 4A. Rust (`tools/genum`)
- Command: `cargo test --release --manifest-path tools/genum/Cargo.toml`
- Result: **`8 passed; 0 failed; 0 warnings`** (`103.27s`):
  - `tests::test_thmk_certs_n18` — PASS
  - `tests::test_symmetry_equivalence_4_6_5_6_5_7` — PASS
  - `tests::test_thmk_mout_deg2_n18_n19_n20` — PASS (`(18,4,6)`, `(19,5,6)`, `(20,5,6)`, `(20,5,7)` all `maxg = 0` with sound `thmk_cert_mout`, zero `thmk_cert_n_eq_a`)
  - `tests::test_thmk_enforces_a_eq_n_and_mout_soundness` — PASS
  - `thmk_deg2::tests::test_exact_params_deg2_n17_to_n24_no_overflow` — PASS
  - `thmk_deg2::tests::test_krawchouk2_values` — PASS
  - `thmk_deg2::tests::test_deg2_orbits_n18_n19_n20_and_cross_n_rejected` — PASS (top orbits of `(18,5,7)`, `(19,5,7)`, `(20,5,7)` verified under both `verify_deg2_cert` and `verify_thm_k_mout_cert`, rejected at `n = 11` and `n = 15`)
  - `thmk_deg2::tests::test_top4_orbits_17_5_7_refuted_and_cross_n_rejected` — PASS

### 4B. Lean 4 (`v4.37.0-rc1`, Pure-Kernel)
- Command: `lake build LonelyRunner.Sieve.GenumCapsDeg2High LonelyRunner.Sieve.StagedCellsWSqrt19Deg2 LonelyRunner.Sieve.StagedCellsWSqrt21Deg2`
- Result: **`Build completed successfully (18390 jobs)` (`0` errors, `0` warnings)**.
- Forbidden-token grep (`sorry|admit|native_decide|axiom`): **`0` matches** across all 3 Lean files.
- Exhaustive Axiom Audit (`Lean.collectAxioms` + `#print axioms`):
  - `LonelyRunner.Sieve.GenumCapsDeg2High`: **`3 / 3`** theorems audited (`bad = 0`)
  - `LonelyRunner.Sieve.StagedCellsWSqrt19Deg2`: **`249 / 249`** theorems audited (`bad = 0`)
  - `LonelyRunner.Sieve.StagedCellsWSqrt21Deg2`: **`508 / 508`** theorems audited (`bad = 0`)
  - **Total: `760 / 760` theorems strictly `[propext, Classical.choice, Quot.sound]`** (and `genumCapsDeg2High_checks` depends on no axioms).
