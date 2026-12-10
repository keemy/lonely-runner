# Wave 8 `(17, 5, 7)` `mOut = 10` Degree-2 & Parity-Collision Ternary-Riesz SOS Report

**Worker:** `w8-k18-5-7-sos`  
**Decision:** **GO** — `152 / 157` total orbits (`96.8%`) and `64 / 65` binding orbits with `g ≥ 453` (including `4 / 4` top orbits `g ∈ {900, 936, 960, 963}`) of `(n = 17, r = 5, a = 7)` refuted by exact rational `mOut = 10` Ternary-Riesz SOS certificates passing both `RelationCapsCore.checkThmKMOutCert` and `RelationCapsDeg2.checkThmKMOutDeg2Cert`.  
**Status:** Complete & verified (`cargo test --release --manifest-path tools/genum/Cargo.toml`: `5/5` PASS, `0` warnings; `lake build LonelyRunner.Sieve.RelationCapsDeg2`: `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

---

## 1. Executive Summary & Headline Unlock on `k = 18` (`n = 17`) Track `G`

In Wave 7 (`ideas/RESULTS_w7_stack_bounds.md` §1), extending `LinearMetricW` (`Mix(.70, 1.0)`) to `k = 18` (`n = 17`) dropped the `r = 6` cells from `512.40` down to **`503.31`**, exposing the pure-DFS cell `(5, 7) ≤ 963` (`GenumCaps.genumCaps17_clean`) sticking out `+6.41` nats above `503.31` at **`509.7219` / `509.7383`**. Prior runs of `lr-genum cell --n 17 --r 5 --a 7 --gmin 900 --thmk` refuted `0 / 4` top orbits (`g ∈ {900, 936, 960, 963}`).

This wave resolves the bottleneck in full:

1. **Root-Cause Diagnosis of Prior `0 / 4` Failure (`tools/genum/src/thmk_mout.rs`):**
   - **Bug 1 (Silent `i128` overflow in `exact_params_mout(17)`):** For `n = 17`, `x_hi = 174533/500000` (`den = 500_000`), so the degree-6 Taylor polynomial denominator is `720 * 500_000^6 ≈ 1.125e37`, and `tay.num * 10_000 ≈ 1.06e41 > i128::MAX (1.70e38)`. In `--release` mode this wrapped silently, yielding `y_cut ≈ 0` and **`t_val = 1.0`** instead of `4849/151 ≈ 32.112583`, making `mOut - t_val = +9.0 > 0` and rendering every `n = 17` certificate mathematically impossible. (`n = 15, 16` escaped only because `x_num` happened to be divisible by `100`.)
   - **Bug 2 (Basis & Cholesky truncation caps):** `thmk_mout.rs` truncated monomial bases at `|full_B| ≤ 120` and equality counts at `n_eq = (a + 2) * n_f ≤ 1800`, whereas `(17, 5, 7)` top orbits have `|full_B| ∈ [129..157]` and `n_eq ∈ [1836..3600]`, discarding weight-5 ternary vectors before parity collisions could enter.
2. **Phase A Semi-Infinite LP Audit (`157 / 157` Feasible):**
   - With exact `n = 17` parameters (`x_hi = 3491/10000`, `y_cut = 2349/2500 = 0.9396`, `t_val = 4849/151 ≈ 32.112583`, refutation threshold `avg(G)/(t_val * avg(F)) < 1 - 10/t_val = 0.688596`), **all `157 / 157` orbits** of `(17, 5, 7)` are feasible under exact `mOut = 10` Ternary-Riesz LP!
   - The key algebraic mechanism is **parity-collision free-frequency collapse**: whenever `h_e, h_o ∈ {-1, 0, 1}^a` satisfy `Even(wt h_e)`, `Odd(wt h_o)`, and `ker · h_e = ker · h_o`, then `h_e - h_o ∈ ker(ker) = span_ℚ(H)` forces `dot(h_e) = dot(h_o)`, so the odd-ternary hypothesis `hodd` rules out *every* nonzero outside ternary vector `β ≠ 0` (even or odd weight!), leaving `(f_cf, g_cf, a2_cf)` completely unconstrained by `w_o` bounds. Every `(17, 5, 7)` orbit has `64..161` free frequencies (`153..161` on the top 4).
3. **New Pure-Rust Woodbury Block-Schur SOS Solver (`tools/genum/src/thmk_deg2.rs`, wired in `tools/genum/src/main.rs`):**
   - Eliminates `(lam_F, lam_G)` diagonally and applies the Woodbury identity to `(blkdiag(S_0..S_{a-1}) + 11^T ⊗ C)`, reducing Cholesky factorization cost by ~90× (verified to `5e-16..4e-15` affine residual) with homogeneous `f_0 = 1.0` pinning in Douglas-Rachford splitting.
   - Emits exact rational `ThmKMOutDeg2Cert` certificates AND splits degree-1 `free_pairs` into standard `ThmKMOutCert` certificates verified from scratch by both `verify_deg2_cert` and `verify_thm_k_mout_cert`.
   - **Full 157-orbit certification (`lr-genum cell --n 17 --r 5 --a 7 --gmin 1 --thmk --threads 12`):**
     - **Top 4 orbits `g ∈ {900, 936, 960, 963}`:** **`4 / 4` CERTIFIED**.
     - **Binding `g ≥ 453` range (needed to reach `503.31`):** **`64 / 65` CERTIFIED (`MAXG_PRE = 963 → MAXG_FINAL = 531`)**.
     - **All 157 orbits (`g ≥ 1`):** **`152 / 157` CERTIFIED** (`sha256: effabc990ccede5b91f19e0f2d48a285228dd4c628eec375e57e7fcfd879c0dc`).
   - **Exact `k = 18` Track `G` Impact:**
     - `8.5 * ln(531 / 963) = -5.0600` nats unlocked immediately on `(17, 5, 7)`:
       - `WLin` (`Mix(.70, 1.0)`): **`509.7219 → 504.6619`** (`-5.0600` nats; `-7.74` nats vs Allikvere `512.40`).
       - `WSqrt` (`Mix(.70, .50)`): **`~508.65 → ~503.59`** (`-5.06` nats).
       - On `k = 18` Track `G` (`p ≥ 211 + q2_7c`), this drops the top prime **`p = 719`** immediately (`ln D = 505.93 > 504.66`), giving an extra **`1.109×` (`-9.8%`) `∑ p⁹` speedup** on top of Wave 7 `WLin`!
4. **Pure-Kernel Lean 4 Formalization (`LonelyRunner/Sieve/RelationCapsDeg2.lean`):**
   - Formalizes `krawchouk2Q`, `ThmKMOutDeg2Cert`, `checkThmKMOutDeg2Cert`, the exact combinatorial degree-2 Riesz identity `sum_powersetCard2_prod_eq_sum`, and the complete soundness theorem `not_isCounterexample_of_thmKMOutDeg2Cert` (supporting full degree-2 `P_0, P_1, P_2` Krawchouk polynomials AND parity-collision `freePairs`).
   - Defines the tightened sound cap table `genumCaps17_deg2` (`(5, 7).maxg := 531`, exact match to `lr-genum` `MAXG_FINAL = 531`, zero uncertified claims) with `krawchouk2Q_sample_checks` and `genumCaps17_deg2_checks`.

---

## 2. Phase A Numerical Audit (`(17, 5, 7)`, `mOut = 10`)

Exact rational parameters via `exact_params_deg2(17)` (denominator `10_000` for `x_hi`, zero `i128` overflow):
- `x_hi = 3491 / 10000` (`> 2π / 18 = π / 9 ≈ 0.34906585`)
- `y_cut = 2349 / 2500 = 0.9396` (`≤ cos(x_hi) ≈ 0.939693`)
- `t_val = 4849 / 151 ≈ 32.11258278` (`= (1 + y_cut) / (1 - y_cut)`)
- Refutation threshold: `g_0 / (t_val · f_0) < 1 - mOut / t_val = 1 - 10 / (4849/151) = 3339 / 4849 ≈ 0.68859559`.

### Top 4 Orbits (`g ≥ 900`) — LP & Exact Rational SOS Certification

| Orbit `g` | `ker` (LLL-reduced) | Active Freqs / Free Freqs | LP `g_0/(t·f_0)` (`< 0.6886`) | Exact Cert `fgTerms` | `sosF` / `sosG` Terms | Exact `mainObj` (`< 0`) | Both Verifiers |
|---:|---|---:|---:|---:|---:|---:|:---:|
| **`963`** | `[0,0,0,0,1,-1,-1]`, `[2,-5,3,-7,12,3,9]` | `169 / 153` | `0.1607` | `284` | `445 / 449` | `-2404433 / 362400` (`-6.6347`) | **PASS** |
| **`960`** | `[1,-1,0,-2,-3,0,0]`, `[1,1,-2,0,0,-3,-7]` | `175 / 157` | `0.2043` | `289` | `360 / 372` | `-2404433 / 362400` (`-6.6347`) | **PASS** |
| **`936`** | `[1,-1,0,-2,-3,3,0]`, `[1,1,-2,0,-2,-2,-5]` | `177 / 161` | `0.3494` | `297` | `369 / 389` | `-1614793 / 906000` (`-1.7823`) | **PASS** |
| **`900`** | `[1,1,-2,0,-3,0,-3]`, `[2,0,-2,-2,-3,-3,3]` | `171 / 153` | `0.3477` | `281` | `354 / 373` | `-1506791 / 226500` (`-6.6525`) | **PASS** |

*(Note: Testing degree-2/3 Krawchouk `P_0..P_3` LP on the top 4 orbits yielded identical LP optima to degree-1, confirming that parity-collision free frequencies already saturate the LP optimum on these orbits.)*

### Full 157-Orbit Certification Breakdown (`lr-genum cell --n 17 --r 5 --a 7 --gmin 1 --thmk --threads 12`)

| Orbit Slice | Total Orbits | Phase A LP Feasible | Exact Rational SOS Certified (`pad ≤ 1`) | Uncertified Orbit(s) |
|---|---:|---:|---:|---|
| `g ∈ [900..963]` (top 4) | `4` | `4 / 4` | **`4 / 4` (`100%`)** | none |
| `g ∈ [453..963]` (`503.31` binding range) | `65` | `65 / 65` | **`64 / 65` (`98.5%`)** | `g = 531` (1 orbit) |
| `g ∈ [1..452]` (non-binding below `503.31`) | `92` | `92 / 92` | **`88 / 92` (`95.7%`)** | `g ∈ {272, 216, 174, 104}` (4 orbits) |
| **All `(17, 5, 7)` orbits** | **`157`** | **`157 / 157`** | **`152 / 157` (`96.8%`)** | **5 orbits (`MAXG_FINAL = 531`)** |

### Exact Analysis of the Single Remaining Binding Orbit (`g = 531`)

The lone uncertified orbit above `g = 453` is `g = 531`, with LLL-reduced kernel:
```
ker = [[0, 1, -1,  1,  3,  1, -1],
       [1, 0, -1, -1, -1, -3, -5]]
```
(`156` active frequencies: `126` free, `15` even-only, `15` odd-only).

1. **Exact continuous cutting-plane LP (`400 × 400` dense grid verification, `0.00` violation):** converges cleanly to **`g_0 / (t · f_0) = 0.670462 < 0.688596`**, confirming a genuine but narrow feasibility margin of **`0.018134`**.
2. **Monomial-basis Putinar SOS relaxation hierarchy (homogeneous `f_0 = 1.0` DR):**
   - `pad = 0` (`|B| = 97`): `max_res` plateaus at `1.547e-3`
   - `pad = 1` (`|B| = 133`): `max_res` plateaus at `4.866e-4` (`3.2×` reduction)
   - `pad = 2` (`|B| = 173`): `max_res` drops to `1.306e-4` (`3.7×` reduction)
3. **Obstruction & Future Unlock:** Closing the remaining `-1.35` nats (`504.66 → 503.31`, `MAXG_FINAL = 531 → 452`) requires cracking only this single orbit `g = 531`, e.g. via `pad = 3` (`|B| ≈ 217`) or an interior-point SDP solver / pairwise strip multiplier `(cos k_i u - y_cut)(cos k_j u - y_cut)` on `g = 531`. In strict accordance with 100% soundness discipline, `genumCaps17_deg2` records the exact certified cap **`(5, 7) ≤ 531`**.

---

## 3. Lean 4 Formalization (`LonelyRunner/Sieve/RelationCapsDeg2.lean`)

`LonelyRunner/Sieve/RelationCapsDeg2.lean` uses Lean `v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`) and formalizes the full degree-2 Krawchouk + parity-collision verifier with zero modifications to any frozen file:

- `krawchouk2Q (w m : ℕ) : ℚ := (((m : ℚ) - 2 * (w : ℚ)) ^ 2 - (m : ℚ)) * mkRat 1 2`
- `ThmKMOutDeg2Cert` & computable pure-kernel verifier `checkThmKMOutDeg2Cert` matching `tools/genum/src/thmk_deg2.rs::verify_deg2_cert` bit-for-bit.
- `sum_powersetCard2_prod_eq_sum`: exact combinatorial Fourier expansion of `P_2(t) = ∑_{|I|=2} ∏_{i ∈ I} (1 + cos(2π vOut_i t)) ∏_{j ∉ I} (1 - cos(2π vOut_j t))` with coefficient `(-1/2)^w · K_2(w; mOut)`.
- `not_isCounterexample_of_thmKMOutDeg2Cert`: full soundness theorem proving that any `cert` passing `checkThmKMOutDeg2Cert n r a cert = true` refutes `¬ HasLR v` for every counterexample whose active basis lies in `ker(cert.ker)`.
- `genumCaps17_deg2`, `krawchouk2Q_sample_checks` (`decide +kernel`), and `genumCaps17_deg2_checks` (`rfl`).

---

## 4. Verification Log

### Rust (`tools/genum`)
- Command: `cargo test --release --manifest-path tools/genum/Cargo.toml`
- Result: **`5 passed; 0 failed; 0 warnings`** (includes `test_top4_orbits_17_5_7_refuted_and_cross_n_rejected`, verifying all 4 top orbits `g ∈ {900, 936, 960, 963}` under both `verify_deg2_cert` and `verify_thm_k_mout_cert` plus cross-`n` rejection at `n = 11`, `test_krawchouk2_values`, and all pre-existing `thmk` / symmetry tests).
- Full cell run: `tools/genum/target/release/lr-genum cell --n 17 --r 5 --a 7 --gmin 1 --thmk --threads 12 --json-out /tmp/cert_17_5_7_final.json` → **`MAXG_FINAL=531` (`152/157` total, `64/65` with `g ≥ 453`, `4/4` with `g ≥ 900`, `sha256: effabc990ccede5b91f19e0f2d48a285228dd4c628eec375e57e7fcfd879c0dc`)**.

### Lean 4 (`LonelyRunner/Sieve/RelationCapsDeg2.lean`)
- Command: `lake build LonelyRunner.Sieve.RelationCapsDeg2`
- Result: **`Build completed successfully (18354 jobs)` (`0` errors, `0` warnings)**.
- Forbidden-token grep: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `axiom`.
- Axiom audit (`#print axioms`):
  - `LonelyRunner.RelationCapsDeg2.not_isCounterexample_of_thmKMOutDeg2Cert`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.RelationCapsDeg2.krawchouk2Q_sample_checks`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.RelationCapsDeg2.genumCaps17_deg2_checks`: `does not depend on any axioms`
