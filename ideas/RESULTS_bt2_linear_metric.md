# Breakthrough #2 + #4b Results: Pure-Kernel Linear Metric `Mix(.70, 1.0)` (`Q_max = 10/7`) & Exact `codim = 2` `𝔽₂` `w = 3` Cap

**Worker:** `bt2-linear-metric-bounds`  
**Status:** Complete & kernel-verified (`0` errors, `0` warnings in both Rust and Lean; `3,807 / 3,807` public Lean theorems audited strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`).

---

## 1. Executive Summary & Headline Stage-2-CLOSED Bounds (`k = 19, 20, 21`)

Replacing Allikvere's quadratic speed-weight `q(u) = 1 + 2u - u²` (`Q_max = 2`, `w_max = 1/2`) with the strictly tighter pure-rational linear metric **`Mix(.70, 1.0)`**:
$$q_{\mathrm{lin}}(u) = 1 + \tfrac{3}{7} u \le 1 + 2u - u^2 \quad (u \in [0, 1]), \qquad Q_{\max} = \tfrac{10}{7}, \qquad w_{\max} = \tfrac{7}{10},$$
together with:
- **Two-sided (`λ ≥ 0` and `λ < 0`) `H_W` dual certificates** (exploiting endpoint concavity of `W · D^{-(W - 7/10)}` on `[W_lo, W_hi]`),
- **`W_lo` / `u₀ = 1` Case-A / Case-B split in `R++`** (`Q = 256`, `M = 256`, dyadic coarse-to-fine + `(s, a)`-compressed pure-`ℕ` kernel verifier),
- **`Q_max = 10/7` cell-coupled `Dmax` + `PddWaste` Stage-2 PB → PD closure**, and
- **Breakthrough #4b** exact `codim = 2` `𝔽₂` weight-3 cap (`max_w3_codim2(a)` in `tools/wbounds/src/sc_caps.rs`),

closes **ALL 12 / 12 tracks** (`k = 19, 20, 21 × {Track G, Track P} × {mix70_100, mix70_50}`) directly to the `rppW` floor (`0.00` nat Stage-2 gap) and proves the **`Mix(.70, 1.0)`** bounds purely in the Lean 4 kernel (`decide +kernel`) across `k = 19, 20, 21`:

| `k` (`n`) | Track (`D = baseLcm = 232,792,560`) | Allikvere Baseline (`StagedCellsW*` `B_scen` / `B_tgt`) | `Mix(.70, 1.0)` `rppW` Floor | **`Mix(.70, 1.0)` Stage-2 CLOSED (`B_scen` / `B_tgt`) — Lean Kernel** | **Δ vs Allikvere (`B_tgt`)** | `Mix(.70, .50)` Stage-2 CLOSED (`B_scen` / `B_tgt`) — Rust Exact | Δ `Mix(.70, .50)` vs Allikvere |
|---:|---|---:|---:|---:|---:|---:|---:|
| **19** (`18`) | `G_SetII` | `592.8452` / `592.8470` | `581.1971` | **`581.2869` / `581.3172`** (`20` ints) | **`-11.53` nats** | `580.1944` / `580.2261` | `-12.62` nats |
| **19** (`18`) | `P` | `607.7090` / `607.7126` | `599.1275` | **`599.2439` / `599.2475`** (`19` ints) | **`-8.47` nats** | `598.2466` / `598.2848` | `-9.43` nats |
| **20** (`19`) | `G` | `680.9709` / `680.9709` | `666.8642` | **`666.9692` / `666.9842`** (`20` ints) | **`-13.99` nats** | `665.7627` / `665.7890` | `-15.18` nats |
| **20** (`19`) | `P` | `706.0467` / `706.0742` | `687.7269` | **`687.8158` / `687.8469`** (`19` ints) | **`-18.23` nats** | `686.8778` / `686.9086` | `-19.17` nats |
| **21** (`20`) | `G` | `780.7262` / `780.7272` | `762.4522` | **`762.5672` / `762.5722`** (`19` ints) | **`-18.16` nats** | `761.2228` / `761.2252` | `-19.50` nats |
| **21** (`20`) | `P` | `815.0890` / `815.2810` | `786.7490` | **`786.8478` / `786.8690`** (`17` ints) | **`-28.41` nats** | `785.7632` / `785.7952` | `-29.49` nats |

*(Every Rust track for both `mix70_100` and `mix70_50` is 100% exact `BigRat` / `BigUint` self-verified by `verify_lin_track_div_exact`, and all 6 `Mix(.70, 1.0)` tracks are additionally proved in Lean 4 via `decide +kernel` in `StagedCellsWLin19..21.lean`.)*

---

## 2. Dropped Top Primes & Exact `∑ p⁹` Sieve Compute Savings

### 2A. Contiguous-Prefix Prime Lists (`p ≥ p_min`, `p ∤ D = 232,792,560`)

Comparing the minimal contiguous prime prefix whose log-product exceeds `B_target` (Allikvere `StagedCellsW*` vs Lean-verified `Mix(.70, 1.0)` vs Rust-exact `Mix(.70, .50)`):

| `k` | Track | Prime Floor | Allikvere Prefix (`#p`, `p_max`) | **`Mix(.70, 1.0)` Prefix (`#p`, `p_max`)** | **Dropped Top Primes (`Mix(.70, 1.0)`)** | **`∑ p⁹` Speedup / Savings (`Mix(.70, 1.0)`)** | `Mix(.70, .50)` Dropped Primes (`∑ p⁹` Speedup) |
|---:|---|---|---:|---:|---|---:|---|
| 19 | `G_SetII` | `p > 19` (`≥ 23`) | `106` (`619`) | **`104` (`613`)** | **`[617, 619]`** (`-2`) | **`1.208×` (`-17.2%`)** | `[617, 619]` (`1.208×`) |
| 19 | `G_SetII` | `p ≥ 211` | `94` (`809`) | **`92` (`787`)** | **`[797, 809]`** (`-2`) | **`1.204×` (`-17.0%`)** | `[797, 809]` (`1.204×`) |
| 19 | `G_SetII` | `p ≥ 331` | `90` (`911`) | **`89` (`907`)** | **`[911]`** (`-1`) | **`1.080×` (`-7.4%`)** | `[911]` (`1.080×`) |
| 19 | `P` | `p > 19` (`≥ 23`) | `108` (`641`) | **`107` (`631`)** | **`[641]`** (`-1`) | **`1.108×` (`-9.8%`)** | `[641]` (`1.108×`) |
| 19 | `P` | `p ≥ 211` | `96` (`821`) | **`95` (`811`)** | **`[821]`** (`-1`) | **`1.095×` (`-8.6%`)** | `[821]` (`1.095×`) |
| 19 | `P` | `p ≥ 331` | `93` (`937`) | **`91` (`919`)** | **`[929, 937]`** (`-2`) | **`1.170×` (`-14.5%`)** | `[929, 937]` (`1.170×`) |
| 20 | `G` | `p > 20` (`≥ 23`) | `119` (`709`) | **`117` (`691`)** | **`[701, 709]`** (`-2`) | **`1.205×` (`-17.0%`)** | `[701, 709]` (`1.205×`) |
| 20 | `G` | `p ≥ 347` | `103` (`1019`) | **`101` (`1009`)** | **`[1013, 1019]`** (`-2`) | **`1.150×` (`-13.0%`)** | `[1013, 1019]` (`1.150×`) |
| 20 | `P` | `p > 20` (`≥ 23`) | `123` (`739`) | **`120` (`719`)** | **`[727, 733, 739]`** (`-3`) | **`1.329×` (`-24.7%`)** | `[727, 733, 739]` (`1.329×`) |
| 20 | `P` | `p ≥ 347` | `107` (`1039`) | **`104` (`1021`)** | **`[1031, 1033, 1039]`** (`-3`) | **`1.215×` (`-17.7%`)** | `[1031, 1033, 1039]` (`1.215×`) |
| 21 | `G` | `p > 21` (`≥ 23`) | `134` (`821`) | **`132` (`809`)** | **`[811, 821]`** (`-2`) | **`1.196×` (`-16.4%`)** | **`[809, 811, 821]`** (`1.315×`, `-23.9%`) |
| 21 | `G` | `p ≥ 401` | `116` (`1181`) | **`113` (`1153`)** | **`[1163, 1171, 1181]`** (`-3`) | **`1.206×` (`-17.1%`)** | `[1163, 1171, 1181]` (`1.206×`) |
| 21 | `P` | `p > 21` (`≥ 23`) | `139` (`853`) | **`135` (`823`)** | **`[827, 829, 839, 853]`** (`-4`) | **`1.380×` (`-27.5%`)** | `[827, 829, 839, 853]` (`1.380×`) |
| 21 | `P` | `p ≥ 401` | `121` (`1217`) | **`117` (`1187`)** | **`[1193, 1201, 1213, 1217]`** (`-4`) | **`1.277×` (`-21.7%`)** | **`[1187, 1193, 1201, 1213, 1217]`** (`1.359×`, `-26.4%`) |

### 2B. Materialized Knapsack-Optimal Prime Lists (`StagedCellsW19..21.lean` vs `StagedCellsWLin19..21.lean`)

Comparing the exact prime lists certified inside the Lean modules (`checkPrimeCert ... = true` by `decide +kernel`, optimizing `∑ p⁹` with `pd_min_needed` headroom):

| Lean Prime List | Allikvere (`StagedCellsW*`) | **`Mix(.70, 1.0)` (`StagedCellsWLin*`)** | Exact `∑ p⁹` Speedup (Reduction) |
|---|---:|---:|---:|
| `primes_18_G_SetII_baseLcm_p_gt_19` | `105` `[23..643]` | **`103` `[23..643]`** | **`1.160×` (`-13.82%`)** |
| `primes_18_G_SetII_baseLcm_p_ge_211` | `94` `[211..811]` | **`92` `[211..797]`** | **`1.169×` (`-14.44%`)** |
| `primes_18_G_SetII_baseLcm_p_ge_331` | `90` `[331..929]` | **`89` `[331..911]`** | **`1.093×` (`-8.50%`)** |
| `primes_18_P_baseLcm_p_gt_19` | `107` `[29..643]` | **`106` `[23..643]`** | **`1.069×` (`-6.44%`)** |
| `primes_18_P_baseLcm_p_ge_211` | `96` `[211..829]` | **`95` `[211..811]`** | **`1.103×` (`-9.35%`)** |
| `primes_18_P_baseLcm_p_ge_331` | `92` `[331..947]` | **`91` `[331..929]`** | **`1.170×` (`-14.49%`)** |
| `primes_19_G_baseLcm_p_gt_20` | `119` `[23..739]` | **`117` `[23..739]`** | **`1.144×` (`-12.59%`)** |
| `primes_19_G_baseLcm_p_ge_347` | `103` `[347..1039]` | **`101` `[347..1039]`** | **`1.138×` (`-12.09%`)** |
| `primes_19_P_baseLcm_p_gt_20` | `123` `[23..757]` | **`121` `[23..739]`** | **`1.215×` (`-17.67%`)** |
| `primes_19_P_baseLcm_p_ge_347` | `106` `[347..1051]` | **`105` `[347..1039]`** | **`1.141×` (`-12.33%`)** |
| `primes_20_G_baseLcm_p_gt_21` | `134` `[23..839]` | **`132` `[23..839]`** | **`1.130×` (`-11.51%`)** |
| `primes_20_G_baseLcm_p_ge_401` | `116` `[401..1217]` | **`114` `[401..1171]`** | **`1.166×` (`-14.21%`)** |
| `primes_20_P_baseLcm_p_gt_21` | `139` `[23..881]` | **`137` `[23..859]`** | **`1.111×` (`-10.03%`)** |
| `primes_20_P_baseLcm_p_ge_401` | `120` `[401..1237]` | **`119` `[401..1217]`** | **`1.124×` (`-11.05%`)** |

---

## 3. Breakthrough #4b: Exact `codim = 2` `𝔽₂` Weight-3 Cap (`tools/wbounds/src/sc_caps.rs`)

Implemented `max_w3_codim2(a: usize) -> usize` in `tools/wbounds/src/sc_caps.rs`:
- For any `a`-coordinate binary linear code `C ⊂ 𝔽₂ᵃ` of codimension `≥ 2` (`dim C ≤ a - 2`), the number of weight-3 codewords is strictly bounded by the exact maximum over `2`-bit parity patterns `(n₀, n₁, n₂, n₃)` with `n₀ + n₁ + n₂ + n₃ = a`:
  $$\max_{n_0+n_1+n_2+n_3 = a} \left(\binom{n_0}{3} + n_0 \sum_{i=1}^{3} \binom{n_i}{2} + n_1 n_2 n_3\right).$$
- Exact verified values (unit-tested in `sc_caps::tests::test_max_w3_codim2_exact_values`):
  - `a = 7 → 12`, `a = 8 → 20`, `a = 9 → 35`, `a = 10 → 56`, `a = 11 → 84`, `a = 12 → 120` (and `a = 4..6 → 1, 2, 4`).
- Intersected automatically inside `compute_sc_cap` whenever `codim >= 2 && w == 3`, tightening heavy-class relation caps (verified via `lr-wbounds sc-caps --n 18 19 20`: `324` caps computed in `0.278s`).

---

## 4. Formalization & File Inventory (Strictly Owned Files)

### Lean 4 Pure-Kernel Stack (`45,522` lines total, `3,807` public theorems)

| File | Lines | Role & Key Formalized Theorems |
|---|---:|---|
| [`LonelyRunner/Sieve/LinearMetricW.lean`](../LonelyRunner/Sieve/LinearMetricW.lean) | `4,028` | Complete `Mix(.70, 1.0)` pipeline: `speedWeightLin_le_speedWeight`, `two_coord_speedWeightLin_ineq`, `speedWeightLin_le_tangent`, `rppQOfWLin_concaveOn`, `sum_speedWeightLin_le_card_mul`, `sq_ge_jensen_tangent_lin`, `speedSq_div_speedWeightLin_pow_le` (`196(n-2)^(n-2)/(9n^n)`), `W_lo`/`u₀=1` `RppAllOKWLinQ`, dyadic + `(s,a)`-compressed `rppPassTableFastWLinQ_sound`, `rpp_continuous_le_phiUpWLinQ`, `sum_sqrt_cost_sq_le_rppWLin`, `w_mul_inv_rpow_ge_min_endpoints`, `botCoordLinPos_ge`, `botCoordLinNeg_ge`, `direct_W_lin_{pos,neg}_of_grid`, `schur_W_jensen_lin_{pos,neg}_of_grid`, `sectionBoundHolds_of_projected_covol_directWLin`, `rankPrefPowNLin`, `t3wOkLinQ`, `checkDmaxWitnessCellRowLinQ`, `checkPddWitnessRowLinQ`, `prod_u_sq_div_q_W_le_cell_amgm_lin`, `checkWCoverLin`, `lonelyRunnerPosInt_of_wlin_tables`. |
| [`LonelyRunner/Sieve/BudgetTablesWLin18.lean`](../LonelyRunner/Sieve/BudgetTablesWLin18.lean) | `7,312` | `29` `W_lo`/`W_hi` slices (`Q = 256`, `M = 256`, `n = 18`), `RppAllOKWLinQ` kernel-certified via `rppPassTableFastWLinQ_sound` (`decide +kernel`). |
| [`LonelyRunner/Sieve/BudgetTablesWLin19.lean`](../LonelyRunner/Sieve/BudgetTablesWLin19.lean) | `7,734` | `28` `W_lo`/`W_hi` slices (`Q = 256`, `M = 256`, `n = 19`), `RppAllOKWLinQ` kernel-certified via `rppPassTableFastWLinQ_sound` (`decide +kernel`). |
| [`LonelyRunner/Sieve/BudgetTablesWLin20.lean`](../LonelyRunner/Sieve/BudgetTablesWLin20.lean) | `8,135` | `27` `W_lo`/`W_hi` slices (`Q = 256`, `M = 256`, `n = 20`), `RppAllOKWLinQ` kernel-certified via `rppPassTableFastWLinQ_sound` (`decide +kernel`). |
| [`LonelyRunner/Sieve/StagedCellsWLin19.lean`](../LonelyRunner/Sieve/StagedCellsWLin19.lean) | `6,165` | `k = 19` (`n = 18`) `Mix(.70, 1.0)` Stage-2-CLOSED certificates: Track `G_SetII` (`581.2869` / `581.3172`, `p > 19`, `p ≥ 211`, `p ≥ 331`) & Track `P` (`599.2439` / `599.2475`, `p > 19`, `p ≥ 211`, `p ≥ 331`), `16` two-sided grids, all interval `schurLin_*` + `cells_*` + bottleneck `dmaxW`/`pdW` + `6` `lonelyRunnerPosInt_WLin_18_*` endpoints. |
| [`LonelyRunner/Sieve/StagedCellsWLin20.lean`](../LonelyRunner/Sieve/StagedCellsWLin20.lean) | `6,216` | `k = 20` (`n = 19`) `Mix(.70, 1.0)` Stage-2-CLOSED certificates: Track `G` (`666.9692` / `666.9842`, `p > 20`, `p ≥ 347`) & Track `P` (`687.8158` / `687.8469`, `p > 20`, `p ≥ 347`), all two-sided grids + `schurLin_*` + `cells_*` + bottleneck `dmaxW`/`pdW` + `4` `lonelyRunnerPosInt_WLin_19_*` endpoints. |
| [`LonelyRunner/Sieve/StagedCellsWLin21.lean`](../LonelyRunner/Sieve/StagedCellsWLin21.lean) | `5,932` | `k = 21` (`n = 20`) `Mix(.70, 1.0)` Stage-2-CLOSED certificates: Track `G` (`762.5672` / `762.5722`, `p > 21`, `p ≥ 401`) & Track `P` (`786.8478` / `786.8690`, `p > 21`, `p ≥ 401`), all two-sided grids + `schurLin_*` + `cells_*` + bottleneck `dmaxW`/`pdW` + `4` `lonelyRunnerPosInt_WLin_20_*` endpoints. |

### Rust Generator & Verifier (`tools/wbounds/`)

- `tools/wbounds/src/metric.rs` (new): `Metric` enum (`Allikvere`, `Mix70_100`, `Mix70_50`), exact rational `q_rat_bounds`/`w_rat_bounds`, `sharp_m_bracket`, `jensen_alpha_beta`, `w_grid_for_n`.
- `tools/wbounds/src/staged_lin.rs` (new): zero-gcd `t3w_ok_q_qmax`, `Q_max = 10/7` `rank_pref_pow_n_rat_qmax`, `verify_dmax_witness_qmax`, `verify_pd_witness_qmax`, Stage-1 PB → Stage-2 PD solver (`solve_interval_pb_pd` + `pd_min_needed`), parallel exact `BigRat`/`BigUint` verifier (`verify_lin_track_div_exact`), and `StagedCellsWLin19..21.lean` emitter.
- `tools/wbounds/src/sc_caps.rs`: `max_w3_codim2(a)` (`BT#4b`) + unit test.
- `tools/wbounds/src/rpp_w.rs`: `W_lo` / `u₀ = 1` Case-A/B metric `R++` engine + `BudgetTablesWLin18..20.lean` emitter.
- `tools/wbounds/src/schur_w.rs`: Two-sided (`λ ≥ 0` and `λ < 0`) `H_W` dual grid builder & verifier.
- `tools/wbounds/src/main.rs` & `tools/wbounds/src/staged_w.rs`: `--metric {allikvere,mix70_100,mix70_50}` CLI wiring & helper visibility.

---

## 5. Verification Log

1. **Rust release build & unit tests (`0` warnings, `13 / 13` PASS):**
   ```bash
   cargo test --release --manifest-path tools/wbounds/Cargo.toml
   # test result: ok. 13 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out
   ```
2. **Lean 4 pure-kernel build (`0` errors, `0` warnings):**
   ```bash
   lake build LonelyRunner.Sieve.LinearMetricW \
              LonelyRunner.Sieve.StagedCellsWLin19 \
              LonelyRunner.Sieve.StagedCellsWLin20 \
              LonelyRunner.Sieve.StagedCellsWLin21
   # Build completed successfully (18374 jobs).
   # (Also builds BudgetTablesWLin18, BudgetTablesWLin19, BudgetTablesWLin20.)
   ```
3. **Exhaustive `#print axioms` audit across ALL 7 modules (`3,807 / 3,807` public theorems):**
   - `Audited 3807 public theorems across all 7 modules; bad axioms = 0`
   - `Distinct axioms used: [Quot.sound, Classical.choice, propext]`
   - `0` `sorry`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` custom `axiom`.
