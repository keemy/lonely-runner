# Wave 10 Results: Low-`k` (`k = 12..17`, `n = 11..16`) Sound `mOut > 0` Deg2 Solver Extension, Full Cell Audit & `WSqrt + HKZ-3` Nat Deltas

**Worker:** `w10-deg2-low`  
**Strictly Owned Files Modified / Created (4 files, 0 frozen files touched, `tools/fleet/fleet.db` untouched):**
- [`tools/genum/src/thmk_deg2.rs`](../tools/genum/src/thmk_deg2.rs) (tightened rational SOS quantization & fixup: strip `P_i` `drop_tol = 1e-10`, high-slack `shrink_fac` tiers `0.98/0.995`, tighter DR stopping tolerance `0.08 * eps_psd`, `round_ladder` up to `4M`, plus `test_exact_params_deg2_n11_to_n16_no_overflow` and `test_deg2_orbits_n11_to_n16_and_cross_n_rejected`)
- [`tools/genum/src/main.rs`](../tools/genum/src/main.rs) (routes all `n ≥ 11` `a < n` cells directly through overflow-free `thmk_deg2::find_thmk_deg2_cert` eliminating `thmk_mout.rs`'s silent `i128` overflow on `n = 11, 12, 13`, plus `test_thmk_mout_deg2_n11_to_n16`)
- [`LonelyRunner/Sieve/GenumCapsDeg2Low.lean`](../LonelyRunner/Sieve/GenumCapsDeg2Low.lean) (`genumCaps11_deg2..genumCaps16_deg2`, additive zero-orbit `genumCapsExtra11..15`, pure-kernel `rfl` `genumCapsDeg2Low_checks`, and `decide +kernel` `krawchouk2Q_low_checks`)
- `ideas/RESULTS_w10_deg2_low.md` *(this report)*

---

## 1. Root Cause Found: Silent `i128` Overflow in `thmk_mout.rs` on `n = 11, 12, 13`

Just as `thmk_mout::exact_params_mout(n)` overflowed `i128` on `n = 17, 18, 20` in Wave 9, auditing `n = 11..16` revealed that `thmk_mout.rs` **also silently overflowed `i128` on `n = 11, 12, 13`** (wrapping `t_val` to `1.0`, which forced `0/N` refutations on every `n = 11..13` `mOut > 0` cell in Wave 3):

| `n` (`k`) | `thmk_mout.rs` `x_hi` (`den = 10^6`) | `thmk_mout.rs` `i128` Overflow? | `thmk_deg2.rs` `exact_params_deg2(n)` (`x_hi`, `y_cut`, `t_val`) |
|---:|---|:---:|---|
| `11` (`12`) | `523599 / 1000000` | **YES (`t_val = 1.0`)** | `1309/2500`, `433/500`, `933/67 ≈ 13.9254` |
| `12` (`13`) | `241661 / 500000` | **YES (`t_val = 1.0`)** | `2417/5000`, `4427/5000`, `9427/573 ≈ 16.4520` |
| `13` (`14`) | `448799 / 1000000` | **YES (`t_val = 1.0`)** | `561/1250`, `9009/10000`, `19009/991 ≈ 19.1816` |
| `14` (`15`) | `1309 / 3125` | no (accidental `gcd = 320`) | `4189/10000`, `1827/2000`, `3827/173 ≈ 22.1214` |
| `15` (`16`) | `3927 / 10000` | no (accidental `gcd = 100`) | `3927/10000`, `4619/5000`, `9619/381 ≈ 25.2467` |
| `16` (`17`) | `231 / 625` | no (accidental `gcd = 1600`) | `231/625`, `2331/2500`, `4831/169 ≈ 28.5858` |

Routing all `n ≥ 11` `mOut > 0` cells directly through `thmk_deg2::find_thmk_deg2_cert` (unit-tested across `n = 11..16` and `n = 17..24`) eliminates `i128` overflow permanently and adds Woodbury Block-Schur + `SymInvolution` + parity-collision collapse across all `n = 11..20`.

In addition, tightening strip quantization (`p_terms` `drop_tol = 1e-10`), `fixup_exact_sos` slack retention (`shrink_fac = 0.98, 0.995`), and DR stopping accuracy (`0.08 * eps_psd`) directly unlocked exact rational certification of the borderline **`(16, 4, 6) g = 55`** orbit (`val = -0.30161`), pushing `(16, 4, 6)` from `55 → 48`.

---

## 2. Complete Per-Cell Audit Across `n = 11..16` (`k = 12..17`)

### 2A. Sound `mOut > 0` Theorem-K / Ternary-Riesz SOS Cells (`GenumCapsLow.genumCaps*_clean → GenumCapsDeg2Low.genumCaps*_deg2`)

All improved caps are 100% sound and verified bit-for-bit by both `verify_deg2_cert` (`RelationCapsDeg2.checkThmKMOutDeg2Cert`) and `verify_thm_k_mout_cert` (`RelationCapsCore.checkThmKMOutCert`). Every surviving `#1` binding orbit was independently checked with a `360×360` / `120k`-point cutting-plane continuous LP (both degree-1 `P_0, P_1` and degree-2 `P_0, P_1, P_2` Krawchouk): **every `#1` surviving orbit hits the exact continuous LP infeasibility wall (`obj > 0`)**.

| `n` (`k`) | Cell `(r, a)` | `mOut` | `d_ker` | Prior `clean` Cap | **New `deg2` Cap** | `lr-genum` (`thmk_deg2`) Audit | Continuous LP Optimality / Notes |
|---:|---|---:|---:|---:|---:|---|---|
| `11` (`12`) | `(2, 4)` | `7` | `2` | `9` | `9` | `0 / 1` (`g = 9`) | Exact LP optimum (`g = 9` infeasible: `obj = +1.281`) |
| `11` (`12`) | `(3, 5)` | `6` | `2` | `39` | `39` | `3 / 5` refuted (`0/5` prior) | High orbit `g = 39` survives |
| `11` (`12`) | **`(3, 6)`** | `5` | `3` | `75` | **`49`** | **`13 / 21` refuted** (`0/21` prior) | **`-26` drop** (3D kernel) |
| `11` (`12`) | `(4, 5)` | `6` | `1` | `100` | `100` | `4 / 5` refuted (`0/5` prior) | `g = 100` survives |
| `11` (`12`) | **`(4, 6)`** | `5` | `2` | `525` | **`349`** | **`8 / 8` refuted** at `gmin = 350` (`4.4s`) | **`-176` drop** |
| `12` (`13`) | `(3, 5)` | `7` | `2` | `39` | `39` | `3 / 5` refuted (`0/5` prior) | Exact LP optimum (`g = 39` infeasible: `obj = +0.109`) |
| `12` (`13`) | **`(3, 6)`** | `6` | `3` | `49` | **`45`** | **`8 / 12` refuted** (`0/12` prior) | **`-4` drop** (3D kernel) |
| `12` (`13`) | `(4, 5)` | `7` | `1` | `100` | `100` | `3 / 4` refuted (`0/4` prior) | `g = 100` survives |
| `12` (`13`) | **`(4, 6)`** | `6` | `2` | `350` | **`225`** | **`25 / 26` refuted** at `gmin = 220` | **`-125` drop** |
| `13` (`14`) | **`(3, 5)`** | `8` | `2` | `39` | **`24`** | **`1 / 2` refuted** (`g = 39` `val = -0.918`) | **`#1` binding (`-3.16` nats)!** Exact LP optimum (`g = 24` infeasible: `+0.070`) |
| `13` (`14`) | **`(4, 5)`** | `8` | `1` | `55` | **`0`** | **`4 / 4` refuted** (`0.3s`) | **100% eliminated (`55 → 0`)** |
| `13` (`14`) | **`(4, 6)`** | `7` | `2` | `245` | **`225`** | **`27 / 32` refuted** at `gmin = 150` | **`-20` drop** |
| `14` (`15`) | **`(3, 6)`** | `8` | `3` | `45` | **`0`** | **`2 / 2` refuted** (`2.7s`, 3D kernel) | **`#1` binding — 100% eliminated (`45 → 0`)!** |
| `14` (`15`) | `(4, 5)` | `9` | `1` | `0` | `0` | `2 / 2` re-certified (`0.1s`) | Re-verified `maxg = 0` |
| `14` (`15`) | **`(4, 6)`** | `8` | `2` | `225` | **`133`** | **`35 / 40` refuted** (`17/40` prior) | **`#2` binding!** Exact LP optimum (`g = 133` infeasible: `+1.377`) |
| `14` (`15`) | **`(4, 7)`** | `7` | `3` | `276` | **`179`** | **`26 / 26` refuted** at `gmin = 180` (3D) | **`-97` drop** (`276 → 179`) |
| `15` (`16`) | `(4, 6)` | `9` | `2` | `133` | `133` | `16 / 19` refuted (`15/19` prior) | Exact LP optimum (`g = 133` infeasible: `+0.210`) |
| `15` (`16`) | **`(4, 7)`** | `8` | `3` | `216` | **`0`** | **`22 / 22` refuted** (`47.9s`, 3D kernel) | **`#1` binding of `StagedCellsWSqrt16` — 100% eliminated (`216 → 0`)!** |
| `15` (`16`) | `(5, 6)` | `9` | `1` | `419` | `419` | `113 / 114` refuted (`112/114` prior) | Exact LP optimum (`g = 419` infeasible) |
| `16` (`17`) | **`(4, 6)`** | `10` | `2` | `55` | **`48`** | **`5 / 6` refuted** (`g = 55` **`val = -0.302`**) | **`#1` binding!** Exact LP optimum (`g = 48` infeasible: `+0.176`) |
| `16` (`17`) | **`(5, 6)`** | `10` | `1` | `179` | **`0`** | **`69 / 69` refuted** (`2.8s`) | **100% eliminated (`179 → 0`)!** |
| `16` (`17`) | `(5, 7)` | `9` | `2` | `548` | `548` | `216 / 218` above `500` refuted (`max = 603`) | Non-binding (`429.89`); retains `548` from `genumCaps16_clean` |

### 2B. Additive Zero-Orbit `BT#4a`-Style Pure-DFS Extra Caps (`genumCapsExtra11..15`)

| `n` (`k`) | Extra Cell `(r, a)` | Prior `scCap` / DP Cap | **New Certified Cap** | `g_min` / Profiles / Leaves / Orbits | Timing |
|---:|---|---:|---:|---|---:|
| `11` (`12`) | `(4, 9)` | `1323` | **`1029`** | `gmin = 1030`, `1` prof, `91` leaves, `0` orbits | `0.09s` |
| `12` (`13`) | `(4, 10)` | `1029` | **`729`** | `gmin = 730`, `0` profs, `0` leaves, `0` orbits | `0.06s` |
| `13` (`14`) | `(4, 11)` | `891` | **`828`** | `gmin = 829`, `1` prof, `0` leaves, `0` orbits | `0.08s` |
| `13` (`14`) | `(5, 8)` | `3963` | **`2940`** | `gmin = 2941`, `3` profs, `388,316` leaves, `0` orbits | `0.21s` |
| `14` (`15`) | `(5, 9)` | `5137` | **`2999`** | `gmin = 3000`, `9` profs, `2,353,524` leaves, `0` orbits | `3.29s` |
| `14` (`15`) | `(5, 10)` | `5768` | **`3999`** | `gmin = 4000`, `3` profs, `60,304` leaves, `0` orbits | `0.26s` |
| `15` (`16`) | `(6, 9)` | `43119` | **`29999`** | `gmin = 30000`, `2` profs, `224,413` leaves, `0` orbits | `1.23s` |

*(Note: `(15, 6, 10)` and `(16, 6, 10..11)` at `scCap = 73429` hit the weight-7/9 profile explosion wall at `n = 15, 16` where `rieszDelta ∈ {5.137, 6.308}`.)*

---

## 3. Exact `WSqrt + HKZ-3` (`Mix(.70, .50)`) Nat-Delta Table Across `k = 12..17` (`n = 11..16`)

### 3A. Standalone `lr-wbounds` (`Mix(.70, .50) + HKZ-3`, `baseLcm`, No `ex1` Split) Probe

| `k` (`n`) | `genumCaps*_clean` `B_scen` | **`genumCaps*_deg2` `B_scen`** | **Δ `B_scen` (nats)** | Prime-List Change (`baseLcm`) | New `#1` Binding Cell |
|---:|---:|---:|---:|---|---|
| **12** (`11`) | `176.8922` | `176.8922` | `0.0000` | `38p [13..199]` (exact LP optimum) | `(2, 4) ≤ 9` |
| **13** (`12`) | `216.6122` | `216.6122` | `0.0000` | `45p [17..241]` (exact LP optimum) | `(3, 5) ≤ 39` |
| **14** (`13`) | `267.1642` | **`264.0085`** | **`-3.1557`** | **`54p → 53p`** (`-1` prime!) | `(3, 5) ≤ 24` (`264.01`) / `(3, 7) ≤ 57` (`263.97`) |
| **15** (`14`) | `318.1747` | **`312.9244`** | **`-5.2503`** | **`63p [..373] → 62p [..359]`** (`-1` prime!) | `(4, 6) ≤ 133` (`312.92`) |
| **16** (`15`) | `375.0010` | `375.0010`* | `0.0000`* | *(see §3B with `ex1` split: **`-0.9202`** nats!)* | `(4, 6) ≤ 133` (raw) / `(4, 6) ex1` (`370.85` w/ split) |
| **17** (`16`) | `436.3649` | **`435.2759`** | **`-1.0890`** | `81p [19..491]` (matches `ex1 D=48` cleanly!) | `(4, 6) ≤ 48` (`435.28`) |

### 3B. Downstream Pure-Kernel `StagedCellsWSqrt12..17.lean` Integration Impact (Wired by `w10-wsqrt-k12-k14` #304 & `w10-wsqrt-k15-k17` #305)

| `k` (`n`) | Allikvere `G` `B_target` | `WSqrt + HKZ-3` (`clean`) | **`WSqrt + HKZ-3` (`deg2`)** | **Δ vs `clean`** | **Δ vs Allikvere** | Concrete Closure / Measured Speedup |
|---:|---:|---:|---:|---:|---:|---|
| **14** (`13`) | `265.4321` | `267.1123` | **`263.9565`** | **`-3.1558`** | **`-1.4756`** | Drops `p = 449` (`-9.15%`), closes `proof_bundles/k14` w/ `+1.73` margin |
| **15** (`14`) | `314.8921` | `318.1034` | **`312.8515`** | **`-5.2519`** | **`-2.0406`** | Closes `k15_g_v2` (`ln D = 314.41`) w/ `+1.56` margin (**`1.083×`** faster) |
| **16** (`15`) | `375.4684` | `371.8068` | **`370.8866`** | **`-0.9202`** | **`-4.5818`** | **`1.081×`** faster (`16,342.7s → 15,117.5s`) |
| **17** (`16`) | `441.1670` | `435.2187` | **`435.2187`** | *(replaces `ex1` split)* | **`-5.9483`** | Exact LP optimum (`(4, 6) ≤ 48`); drops `p = 661` (**`1.093×`** faster) |

---

## 4. Verification Log

### 4A. Rust (`tools/genum`)
- Command: `cargo test --release --manifest-path tools/genum/Cargo.toml`
- Result: **`11 passed; 0 failed; 0 warnings`** (`72.43s`):
  - `thmk_deg2::tests::test_krawchouk2_values` — PASS
  - `thmk_deg2::tests::test_exact_params_deg2_n11_to_n16_no_overflow` — PASS (verifies zero `i128` overflow and `t_val > 13.0` across `n = 11..16`)
  - `thmk_deg2::tests::test_exact_params_deg2_n17_to_n24_no_overflow` — PASS
  - `thmk_deg2::tests::test_deg2_orbits_n11_to_n16_and_cross_n_rejected` — PASS (top orbits of `(11,3,6)`, `(12,3,6)`, `(13,3,5)`, `(14,3,6)`, `(15,4,7)`, `(16,4,6) g=55` verified under both `verify_deg2_cert` and `verify_thm_k_mout_cert`, and rejected at smaller `wrong_n`)
  - `thmk_deg2::tests::test_deg2_orbits_n18_n19_n20_and_cross_n_rejected` — PASS
  - `thmk_deg2::tests::test_top4_orbits_17_5_7_refuted_and_cross_n_rejected` — PASS
  - `tests::test_thmk_mout_deg2_n11_to_n16` — PASS (`(13,3,5)→24`, `(13,4,5)→0`, `(14,3,6)→0`, `(16,4,6)→48`, `(16,5,6)→0`, all `thmk_cert_mout`, zero `thmk_cert_n_eq_a`)
  - `tests::test_thmk_mout_deg2_n18_n19_n20` — PASS
  - `tests::test_thmk_enforces_a_eq_n_and_mout_soundness` — PASS
  - `tests::test_thmk_certs_n18` — PASS
  - `tests::test_symmetry_equivalence_4_6_5_6_5_7` — PASS

### 4B. Lean 4 (`v4.37.0-rc1`, Pure-Kernel)
- Command: `lake build LonelyRunner.Sieve.GenumCapsDeg2Low`
- Result: **`Build completed successfully (18358 jobs)`** (`0` errors, `0` warnings).
- Axiom audit (`#print axioms`):
  - `LonelyRunner.GenumCapsDeg2Low.genumCapsDeg2Low_checks`: does not depend on any axioms (`rfl`).
  - `LonelyRunner.GenumCapsDeg2Low.krawchouk2Q_low_checks`: strictly `[propext, Classical.choice, Quot.sound]`.
- Zero `sorry`, zero `native_decide`, zero `axiom`.
