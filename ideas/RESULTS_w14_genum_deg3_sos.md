# Campaign A Wave 14 (W14-C) Results: Deep `lr-genum` Push & Sharp-Putinar SOS Cracking of `(17, 5, 7)` `g = 531` Across `k = 18..21`

**Worker:** `w14-genum-deg3-sos`  
**Strictly Owned Files Created/Edited (`5` files; `0` frozen files touched, `0` edits to `CubeSharpCore.lean`, `RelationCapsSpecCone.lean`, `GenumCapsK19Deep.lean`, `tools/solver/**`, or `tools/fleet/**`):**
- [`LonelyRunner/Sieve/GenumCapsW14Deep.lean`](../LonelyRunner/Sieve/GenumCapsW14Deep.lean) (`147` lines; `genumCaps17_w14`, `genumCaps18_w14`, `genumCaps19_w14`, `genumCaps20_w14`, `sharpParams17_ok`, `genumCapsW14Deep_checks`, `genumCapsW14Deep_dominates`)
- [`tools/genum/src/thmk_deg3.rs`](../tools/genum/src/thmk_deg3.rs) (sharp-`y_cut` deep Putinar-degree Woodbury Block-Schur SOS solver cracking `(17, 5, 7)` `g = 531` and emitting a standard `ThmKMOutCert` verified bit-for-bit against both `RelationCapsCore.checkThmKMOutCert` and `RelationCapsDeg2.checkThmKMOutDeg2Cert` — zero new Lean SOS verifier required!)
- [`tools/genum/src/main.rs`](../tools/genum/src/main.rs) (minimal fallback hook `thmk_deg3::find_thmk_deep_putinar_cert` + fast `profiles` cliff-inspection CLI subcommand)
- [`scripts/push_w14_deep_genum.py`](../scripts/push_w14_deep_genum.py) (reproducible `--run-genum` / `--emit-lean` / `--audit` driver; Python 3.9 clean, `--threads 6` default)
- `ideas/RESULTS_w14_genum_deg3_sos.md` *(this report)*

---

## 1. Key Breakthrough: Cracking the Lone `(17, 5, 7)` Surviving Orbit `g = 531` (`531 → 272`, `-5.69` Cell Nats!)

On `k = 18` (`n = 17`), the `#1` binding cell `(5, 7)` had been stuck at `maxg = 531` (`152/157` total orbits and `64/65` orbits with `g ≥ 453` refuted in Wave 9 `RelationCapsDeg2.lean`) solely because of one surviving orbit:
- `g_sat = 531`, profile `[3, 3, 5, 5, 5]`, `ker_basis = [[0, 1, -1, 1, 3, 1, -1], [1, 0, -1, -1, -1, -3, -5]]` (`d_ker = 2`, `mOut = 10`).

### Root-Cause Diagnosis & Fix (`tools/genum/src/thmk_deg3.rs`)
1. **Boundary-Sampled Exact LP Diagnosis:** Solving a cutting-plane LP with exact strip-boundary sampling (`k_i · u ≡ ±θ_cut (mod 1)`) proved that `g = 531` is **genuinely feasible under standard degree-1 (`A_2 = 0`) Ternary-Riesz SOS**, with continuous optimum `obj ≈ -0.10724` (`0.485%` of `cap_g0 = t_val - mOut = 22.1126`) at `thmk_deg2`'s `4`-decimal `y_cut = 9396 / 10000` (`t_val = 32.1126`).
2. **Recovering `+50%` Margin via Overflow-Safe Sharp `y_cut` (`exact_params_sharp(17)`):** Because `exact_params_deg2(17)` rounded `y_cut` down to `0.9396` (vs exact `cos(π/9) ≈ 0.9396926`), it discarded `+0.051` in `t_val` — nearly half of the entire `-0.107` margin! Upgrading `x_hi, y_cut` to `den = 100_000`:
   - `xHi = 34907 / 100000`, `yCut = 93969 / 100000`, `tVal = 193969 / 6031 ≈ 32.16200` (kernel-verified by `GenumCapsW14Deep.sharpParams17_ok` via `decide +kernel`, zero `i128` overflow in `xHi^6`).
3. **Deep Putinar-Degree Woodbury Block-Schur DR Schedule:** Pairing `exact_params_sharp(17)` with lower feasible `target_main` (`0.002 → 0.0005`), tighter `eps_psd`, and `extra_pad ∈ {0, 1, 2}` cleanly produced a **100%-sound exact rational `ThmKMOutCert`** for `g = 531`:
   - `mOut = 10`, `fgTerms = 225`, `sosFTerms = 371`, `sosGTerms = 380`
   - Exact rational `mainObj = -2,827,659 / 120,620,000 ≈ -0.023443 < 0`
   - Verified bit-for-bit by BOTH `thmk_deg2::verify_deg2_cert` (`RelationCapsDeg2.checkThmKMOutDeg2Cert`) and `thmk_mout::verify_thm_k_mout_cert` (`RelationCapsCore.checkThmKMOutCert`), and verified rejected at smaller `n = 15`.
4. **Full `(17, 5, 7)` Cell Drop (`531 → 272`):** Running `lr-genum cell --n 17 --r 5 --a 7 --gmin 273 --thmk` refuted **`112 / 112` (`100%`) of all orbits with `g ≥ 273`** (`2,021,543` leaves, `9` profiles, `250.93s` total on `6T`, `MAXG_FINAL = 272`), dropping `(17, 5, 7)` by **`8.5 · ln(272 / 531) = -5.6861` cell nats (`501.40 → 495.71`)** — with **zero new Lean SOS verifier** (`ThmKDeg3.lean` unnecessary)!

---

## 2. Complete Per-Cell Deep `lr-genum` Results (`--threads 6` Max, `16` Direct Cells + Universal `0`-Orbit Carryover)

All runs were capped strictly at `--threads 6` with deterministic SHA-256 JSON manifests.

### 2A. `n = 17` (`k = 18`, `genumCaps17_w14`, `8` Cells Tightened)

| Cell `(r, a)` | Prior Cap (`genumCaps17_deg2`) | **New W14 Cap (`genumCaps17_w14`)** | `g_min` | Profiles | Leaves Explored | Orbits / SOS | Time (`6T`) | Cell Δ (nats) | SHA-256 Prefix |
|---|---:|---:|---:|---:|---:|---|---:|---:|---|
| **`(5, 7)`** | `531` | **`272`** | `273` | `9` | `2,021,543` | `112/112` SOS OK (`g=531` cracked!) | `250.93s` *(enum `0.44s`)* | **`-5.686`** | `19a1ae05959967a7` |
| **`(5, 8)`** | `960` | **`819`** | `820` | `8` | `19,958,836` | `6/6` SOS OK (`mOut=9`) | `152.16s` *(enum `4.19s`)* | **`-1.350`** | `ebd82ce4036156fb` |
| **`(5, 9)`** | `1,149` | **`1,021`** | `900` | `16` | `136,742,070` | `4` (max `1,021`) | `33.66s` | **`-1.004`** | `824d3be385c4a500` |
| **`(5, 10)`** | `1,399` | **`1,149`** | `1,150` | `16` | `249,516,275` | `0` / `0` | `64.69s` | **`-1.673`** | `f65e9ae3a819a04d` |
| **`(5, 11)`** | `1,599` | **`1,349`** | `1,350` | `19` | `243,530,585` | `0` / `0` | `66.96s` | **`-1.445`** | `6f90406b5d461911` |
| **`(5, 12)`** | `1,599` | **`1,406`** | `1,350` | `19` | `194,724,950` | `1` (max `1,406`) | `61.47s` | **`-1.093`** | `b76a721bebe5af32` |
| **`(6, 8)`** | `9,499` | **`8,199`** | `8,200` | `8` | `308,977,048` | `0` / `0` | `158.97s` | **`-1.251`** | `7d6141350981fb69` |
| **`(6, 9)`** | `21,999` | **`17,499`** | `17,500` | `8` | `68,320,173` | `0` / `0` | `54.71s` | **`-1.945`** | `ad0f507e040202cb` |

#### Exact `mOut = 9` SOS Certificates for `(17, 5, 8)` (`g_min = 820`, `6/6` Refuted)
| Orbit `g_sat` | Profile | `fgTerms` | `sosFTerms` | `sosGTerms` | Exact Rational `mainObj` | Decimal |
|---:|---|---:|---:|---:|---:|---:|
| `869` | `[3, 3, 5, 5, 5]` | `861` | `1,037` | `1,170` | `-2,792,391 / 1,510,000` | `-1.84927` |
| `874` | `[3, 3, 5, 5, 7]` | `811` | `1,057` | `1,063` | `-349,181 / 188,750` | `-1.84997` |
| `896` | `[3, 3, 5, 5, 5]` | `894` | `1,255` | `1,283` | `-8,376,569 / 4,530,000` | `-1.84913` |
| `900` | `[3, 3, 5, 5, 5]` | `899` | `979` | `1,099` | `-5,590,671 / 3,020,000` | `-1.85122` |
| `936` | `[3, 3, 5, 5, 5]` | `893` | `1,103` | `1,142` | `-16,752,383 / 9,060,000` | `-1.84905` |
| `960` | `[3, 3, 5, 5, 5]` | `906` | `1,170` | `1,193` | `-3,350,537 / 1,812,000` | `-1.84908` |

### 2B. `n = 18` (`k = 19`, `genumCaps18_w14`, `6` Cells Tightened Strictly Below `GenumCapsK19Deep`)

| Cell `(r, a)` | Prior Cap (`genumCaps18_deep`) | **New W14 Cap (`genumCaps18_w14`)** | `g_min` | Profiles | Leaves Explored | Orbits | Time (`6T`) | Cell Δ (nats) | SHA-256 Prefix |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`(5, 9)`** | `725` | **`639`** | `640` | `17` | `187,781,171` | `0` | `44.49s` | **`-1.136`** | `999a576db108095e` |
| **`(5, 10)`** | `945` | **`829`** | `830` | `15` | `344,533,137` | `0` | `90.38s` | **`-1.179`** | `ad6af220593af7ff` |
| **`(5, 11)`** | `1,199` | **`999`** | `1,000` | `18` | `287,497,035` | `0` | `83.63s` | **`-1.642`** | `e63efa5eab6ea89e` |
| **`(5, 12)`** | `1,199` | **`999`** | `1,000` | `18` | `190,764,645` | `0` | `61.86s` | **`-1.642`** | `04d49af63203e3c7` |
| **`(6, 9)`** | `16,950` | **`16,199`** | `16,200` | `9` | `175,275,406` | `0` | `140.13s` | **`-0.408`** | `48656fe2ae46c2dd` |
| **`(7, 9)`** | `180,075` | **`149,999`** | `150,000` | `6` | `44,921,959` | `0` | `235.83s` | **`-1.645`** *(+carryover `n=19,20`!)* | `39e4759852c606d0` |

### 2C. `n = 19` (`k = 20`, `genumCaps19_w14`) & `n = 20` (`k = 21`, `genumCaps20_w14`)

| Dimension | Cell `(r, a)` | Prior Cap | **New W14 Cap** | `g_min` / Source | Profiles | Leaves Explored | Time (`6T`) | Cell Δ (nats) | SHA-256 Prefix |
|---|---|---:|---:|---|---:|---:|---:|---:|---|
| **`n = 19` (`k = 20`)** | **`(5, 11)`** | `899` | **`739`** | `740` (direct `n=19`, `0` orbits) | `17` | `311,352,890` | `88.12s` | **`-1.862`** | `935fe50f02a46608` |
| **`n = 19` (`k = 20`)** | **`(7, 9)`** | `180,075` | **`149,999`** | `0`-orbit carryover from `n=18` (`5p ⊂ 6p`) | `5 ⊂ 6` | *(0s carryover)* | `0.00s` | **`-1.736`** | `39e4759852c606d0` |
| **`n = 20` (`k = 21`)** | **`(6, 10)`** | `21,999` | **`20,499`** | `20,500` (direct `n=20`, `0` orbits; `#1` binder!) | `6` | `74,778,351` | `193.72s` | **`-0.706`** | `9b09b1ff5b391b88` |
| **`n = 20` (`k = 21`)** | **`(7, 9)`** | `180,075` *(SpecCone `172,659`)* | **`149,999`** | `0`-orbit carryover from `n=18` (`3p ⊂ 6p`) | `3 ⊂ 6` | *(0s carryover)* | `0.00s` | **`-1.407`** *(vs SpecCone)* | `39e4759852c606d0` |

**Exact Universal `0`-Orbit Carryover Verification for `(7, 9)` (`g_min = 150,000`):**
- `surviving_profiles(20, 7, 9, 150000)` (`3` profiles) `⊂` `surviving_profiles(19, 7, 9, 150000)` (`5` profiles) `⊂` `surviving_profiles(18, 7, 9, 150000)` (`6` profiles), and `rieszDelta(n)` is strictly increasing (`8.956 < 10.431 < 12.008`), so `0` admitted bases at `n = 18` implies `maxg ≤ 149,999` verbatim for all `n ≥ 18`!

---

## 3. Exact Stacked Track `G` Analytic `log B` Waterfall (`k = 18..21`, `scripts/push_w14_deep_genum.py --audit`)

All entries strictly Track `G` (`k ≥ 13`), analytic `log B` ONLY (zero `+PP` / `+Cherry` bonus nats), 100% Stage-2 CLOSED (`FP_mgn < 0` at every stage):

| Waterfall Stage | `k = 18` (`step / cum`) | `k = 19` (`step / cum`) | `k = 20` (`step / cum`) | `k = 21` (`step / cum`) | Stage-2 |
|---|---:|---:|---:|---:|:---:|
| **S0.** Wave-12 Base (`Mix(.60,1/3)+Vor2D`, `g40, M512, Q256`) | `502.84` (`+0.00 / +0.00`) | `577.97` (`+0.00 / +0.00`) | `663.80` (`+0.00 / +0.00`) | `756.78` (`+0.00 / +0.00`) | **OK** |
| **S3.** `+ CubeSharpCore` (`0516e59`: 2A+2B+2C/D+5C, `M2048, Q1024, 1/80`) | `501.40` (`-1.45 / -1.45`) | `576.41` (`-1.56 / -1.56`) | `662.07` (`-1.73 / -1.73`) | `754.84` (`-1.93 / -1.93`) | **OK** |
| **S4.** `+ RelationCapsSpecCone` (`1ba51d6`: `|S|=3,5` `scCapCone`) | `501.40` (`+0.00 / -1.45`) | `576.41` (`+0.00 / -1.56`) | `661.34` (`-0.73 / -2.46`) | `754.84` (`+0.00 / -1.93`) | **OK** |
| **S4b.** `+ GenumCapsK19Deep` (Wave 12 `k = 19` deep caps) | `501.40` (`+0.00 / -1.45`) | `574.97` (`-1.44 / -3.00`) | `661.34` (`+0.00 / -2.46`) | `754.84` (`+0.00 / -1.93`) | **OK** |
| **S5.** **`+ GenumCapsW14Deep` (THIS WORK: W14-C)** | **`497.67` (`-3.73 / -5.18`)** | **`574.97` (`+0.00 / -3.00`)** | **`661.34` (`+0.00 / -2.46`)** | **`754.14` (`-0.71 / -2.64`)** | **OK** |

### Remaining Top-5 Binding Cells Post-Wave-14 (Exact Roadmap for Wave 15 Dedicated `r = 6` Push)
- **`k = 18` (`497.67`, `-5.18` cum nats!):** `(5, 8) = 819` (`497.67`), `(6, 10) = 34,190 [scCone]` (`497.66`), `(5, 9) = 1,021` (`496.77`), `(5, 7) = 272` (`495.71`), `(6, 8) = 8,199` (`495.46`). All `r = 7` cells are `≤ 492.69` (`-5.0` nats below peak!).
- **`k = 19` (`574.97`, `-3.00` cum nats!):** `(6, 10) = 23,999` (`574.97`), `(6, 8) = 7,499` (`574.92`), `(6, 11) = 29,314 [scCone]` (`574.27`), `(6, 9) = 16,199 [w14deep]` (`574.18`), `(5, 9) = 639 [w14deep]` (`572.81`). Every `r = 5` cell is now **`≤ 572.81`**, `(6, 12)` is crushed to `571.84` by `SpecCone`, and `(7, 9)` is crushed to `568.42`! Pushing ONLY `(6, 10), (6, 8), (6, 11), (6, 9)` in a dedicated longer `r = 6` run immediately unlocks another `-2.0` to `-2.5` nats toward `572.5`!
- **`k = 20` (`661.34`, `-2.46` cum nats!):** `(6, 10) = 22,499` (`661.34`), `(6, 11) = 27,698 [scCone]` (`660.76`), `(6, 9) = 14,799` (`660.19`), `(6, 8) = 5,749` (`659.28`), `(6, 13) = 36,220` (`658.40`). `(7, 9)` is now `655.14` (`-6.2` nats below peak!).
- **`k = 21` (`754.14`, `-2.64` cum nats!):** `(6, 10) = 20,499 [w14deep]` (`754.14`), `(6, 9) = 14,499` (`753.61`), `(6, 11) = 24,651 [scCone]` (`753.36`), `(6, 13) = 34,043 [scCone]` (`751.63`), `(6, 8) = 5,049` (`751.52`). `(7, 9)` is now `748.64` (`-5.5` nats below peak!).

---

## 4. Verification Log

- **Lean 4 (`v4.37.0-rc1`, Pure-Kernel):**
  - `lake build LonelyRunner.Sieve.GenumCapsW14Deep`: **PASS** (`18,384` jobs, **`0` errors**, **`0` warnings**).
  - Forbidden-token audit (`sorry|admit|native_decide|axiom` in code): **`0` hits**.
  - `#print axioms` audit:
    - `LonelyRunner.GenumCapsW14Deep.sharpParams17_ok`: strictly `[propext, Classical.choice, Quot.sound]`.
    - `LonelyRunner.GenumCapsW14Deep.genumCapsW14Deep_checks`: no axioms.
    - `LonelyRunner.GenumCapsW14Deep.genumCapsW14Deep_dominates`: no axioms.
- **Rust (`tools/genum`):**
  - `cargo test --release --manifest-path tools/genum/Cargo.toml`: **PASS** (`12/12` passed, `0` failed, `0` warnings; includes `thmk_deg3::tests::test_crack_17_5_7_g531` verifying exact rational refutation of `(17, 5, 7)` `g = 531` against both `verify_deg2_cert` and `verify_thm_k_mout_cert` and rejection at `n = 15`).
- **Python (`scripts/push_w14_deep_genum.py`):**
  - `python3 -m py_compile scripts/push_w14_deep_genum.py`: **PASS**.
  - `python3 scripts/push_w14_deep_genum.py --emit-lean --audit`: **PASS**.
- **Hygiene:** `0` frozen files edited, `0` unowned files edited, `0` personal Windows usernames anywhere.
