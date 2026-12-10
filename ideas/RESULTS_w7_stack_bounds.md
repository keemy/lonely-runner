# Wave 7 Stacked Bounds Report: `k = 18` `LinearMetricW`, `BT#2` + `BT#3` (`HKZ-3`) + `BT#4a` (`(6, 11)/(6, 12)` Caps) (`k = 18..21`)

**Worker:** `w7-stack-bounds-k18-k21`  
**Status:** Complete & pure-kernel verified (`0` errors, `0` warnings in both Rust and Lean; `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

---

## 1. Executive Summary & Headline Stacked Bounds (`k = 18, 19, 20, 21`)

This wave delivers three stacked breakthroughs across `k = 18..21` (`n = 17..20`), all materialized as pure-kernel Lean 4 (`decide +kernel`) certificates with zero modifications to frozen files (`LinearMetricW.lean`, `Hkz3Pooling.lean`, `BudgetTablesWLin18..20.lean`, `GenumCaps.lean`, `RelationCapsCore.lean`):

1. **`LinearMetricW` (`Mix(.70, 1.0)`) extended to `k = 18` (`n = 17`):**
   - Emitted & kernel-verified [`LonelyRunner/Sieve/BudgetTablesWLin17.lean`](../LonelyRunner/Sieve/BudgetTablesWLin17.lean) (`28` slices, `Q = 256`, `M = 256`) and [`LonelyRunner/Sieve/StagedCellsWLin18.lean`](../LonelyRunner/Sieve/StagedCellsWLin18.lean).
   - **Critical soundness catch on `k = 18` (`n = 17`) Track `G`:** `tools/genum/genum_caps_k18_k21.json["n17"]` still held the legacy `n = a` Theorem-K cap `(5, 7) = 0` (which would give `503.1253`, `-9.27` nats). Under `Mix(.70, 1.0)`, `r = 6` drops from `512.40` to **`503.31`** (`-9.09` nats), exposing the 100% sound pure-DFS cell `(5, 7) ≤ 963` (`GenumCaps.genumCaps17_clean`) at `509.72`. We directly audited all 4 top orbits (`g ∈ {900, 936, 960, 963}`) with sound `mOut = 10` degree-1 Ternary-Riesz SOS (`lr-genum cell --n 17 --r 5 --a 7 --gmin 900 --thmk`); `0/4` refuted (all LP-infeasible). Keeping `(5, 7) ≤ 963` guarantees **100% soundness**:
     - `k = 18` Track `G` (`genumCaps17_clean`): **`509.7219` / `509.7383`** (`-2.66` nats vs Allikvere `512.3971`; unlocking degree-2 `mOut = 10` SOS on `(17, 5, 7)` later unlocks the remaining `-6.41` nats to `503.13`).
     - `k = 18` Track `P` (pure-kernel, zero `GenumCaps`): **`517.2356` / `517.2530`** (`-5.50` nats vs Allikvere `522.7510`, dropping `751` immediately on `p ≥ 211` and reaching `81p [211..719] \ {709}` with `q2_7c`, only 1 prime above Track `G`!).
   - Generated ready-to-enqueue cluster prime lists in [`ideas/lists/k18_linear_ready.json`](lists/k18_linear_ready.json) with full `lr-solver` / `lr_hybrid` / `lr_tree_pure` floor-prime validation notes.
2. **Targeted `lr-genum` `(6, 11)/(6, 12)` Caps (`BT#4a`, `≤ 5m` per cell) in [`LonelyRunner/Sieve/GenumCapsExtra.lean`](../LonelyRunner/Sieve/GenumCapsExtra.lean):**
   - `n = 18 (6, 11)`: `40127 → 36249` (`g_min = 36250`, `0` admitted bases, `5.95s`, `-0.20` nats directly on `k = 19 G_SetII`!).
   - `n = 18 (6, 12)`: `40127 → 36249` (`g_min = 36250`, `0` admitted bases, `19.03s`).
   - `n = 20 (6, 12)`: `36220 → 35999` (`g_min = 36000`, `0` admitted bases, `92.64s`).
   - `n = 19 (6, 12)`: `scCap19 6 12 = 36220` already tight; `g_min ≤ 36150` hits the 5-minute profile wall (`> 120s` timeout).
3. **Full Pure-Kernel Stacking `BT#2` (`LinearMetricW`) + `BT#3` (`Hkz3Pooling` `γ₃³ = 2`) + `BT#4a` (`GenumCapsExtra`) across `k = 18..21`:**
   - Extended `Hkz3Pooling.hkz3CertC14` to pure-kernel `hkz3CertC16` (`1 ≤ L ≤ 16`, `D = 30000`, `decide +kernel`) and built a zero-gcd pure-`ℕ` integer-scaled DP verifier `checkPoolHKZ3Nat` (`S = 10⁸`) + PAV(`0.793`) sound lower-envelope relaxation (`G_j ≤ F_j` everywhere, preventing flat-clamped DP collapse while preserving 100% of HKZ-3 gains).
   - Materialized pure-kernel `LonelyRunner/Sieve/StagedCellsWLinHkz{18,19,20,21}.lean`:
     - **`k = 21` Track `P` (pure-kernel, ZERO `GenumCaps`) hits `780.5200` (`-6.35` nats vs `WLin21`, `-34.76` nats vs Allikvere `815.2810`) — beating Allikvere Track `G` (`780.7272`) purely unconditionally!**
     - **`k = 21` Track `G` hits `761.2011` (`-1.37` nats vs `WLin21`, `-19.53` nats vs Allikvere `780.7272`)**, dropping `809` (`p ≥ 23`) and reaching `116p [..983]` with `q2_7c`!
     - **`k = 20` Track `P` hits `685.4214` (`-2.43` nats vs `WLin20`, `-20.65` nats vs Allikvere)** and **Track `G` hits `666.4837` (`-0.50` nats vs `WLin20`, `-14.49` nats vs Allikvere)**.
     - **`k = 19` Track `G_SetII` hits `581.0155` (`-0.30` nats vs `WLin19`, `-11.83` nats vs Allikvere)** and **Track `P` hits `598.8114` (`-0.44` nats vs `WLin19`, `-8.90` nats vs Allikvere)**.

### Master Stacked Bounds Table (`baseLcm`, Stage-2-CLOSED, `0.00` nat gap to `rppW` floor)

| `k` (`n`) | Track (`D = baseLcm`) | Allikvere (`StagedCellsW*`) | `WLin` (`Mix(.70, 1.0)`) | `WLin + BT#4a` (Rust) | **Stacked `WLin + HKZ-3 + BT#4a` — Lean Kernel (`B_scen` / `B_tgt`)** | **Δ vs `WLin`** | **Δ vs Allikvere** | `Mix(.70, .50) + HKZ-3 + BT#4a` (Rust Exact) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| **18** (`17`) | `G` (`genumCaps17_clean`) | `512.3971` | `509.7383` | `509.7383` | **`509.6935` / `509.7383`** (`18` ints) | `0.00` | **`-2.66`** | `508.7000` / `508.7648` (`-3.63`) |
| **18** (`17`) | `P` (pure-kernel) | `522.7510` | `517.2530` | `517.2530` | **`517.1880` / `517.2530`** (`19` ints) | `0.00` | **`-5.50`** | `516.2007` / `516.2480` (`-6.50`) |
| **19** (`18`) | `G_SetII` | `592.8470` | `581.3172` | `581.1187` | **`580.9733` / `581.0155`** (`19` ints) | **`-0.30`** | **`-11.83`** | `579.8663` / `579.9030` (`-12.94`) |
| **19** (`18`) | `P` (pure-kernel) | `607.7126` | `599.2475` | `599.2475` | **`598.7812` / `598.8114`** (`19` ints) | **`-0.44`** | **`-8.90`** | `597.5591` / `597.5982` (`-10.11`) |
| **20** (`19`) | `G` | `680.9709` | `666.9842` | `666.9842` | **`666.4221` / `666.4837`** (`20` ints) | **`-0.50`** | **`-14.49`** | `665.2011` / `665.2425` (`-15.73`) |
| **20** (`19`) | `P` (pure-kernel) | `706.0742` | `687.8469` | `687.8469` | **`685.3617` / `685.4214`** (`20` ints) | **`-2.43`** | **`-20.65`** | `684.0414` / `684.0737` (`-22.00`) |
| **21** (`20`) | `G` | `780.7272` | `762.5722` | `762.5722` | **`761.1596` / `761.2011`** (`19` ints) | **`-1.37`** | **`-19.53`** | `759.7073` / `759.7485` (`-20.98`) |
| **21** (`20`) | `P` (pure-kernel) | `815.2810` | `786.8690` | `786.8690` | **`780.4605` / `780.5200`** (`19` ints) | **`-6.35`** | **`-34.76`** | `778.9639` / `778.9897` (`-36.29`) |

---

## 2. Targeted `lr-genum` `(6, 11)/(6, 12)` Audit (`BT#4a`)

All runs used `tools/genum/target/release/lr-genum cell --threads 16` with a strict `≤ 5m` per-cell cap (`0` admitted bases, full canonical symmetry `G-RowSym + B0-Sym`):

| `n` (`k`) | Cell `(r, a)` | Prior `scCap` (`RelationCapsCore`) | `g_min` | **Verified `maxg`** | Profiles | Leaves | Admitted | Wall Time | SHA-256 Prefix |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| `18` (`19`) | `(6, 11)` | `40,127` | `36,250` | **`36,249`** | `1` | `5,640,275` | `0` | `5.94s` | `c9769579b25e6bb8` |
| `18` (`19`) | `(6, 12)` | `40,127` | `36,250` | **`36,249`** | `1` | `15,445,143` | `0` | `19.03s` | `d7b7dd3a3991c5e9` |
| `19` (`20`) | `(6, 12)` | `36,220` | `36,150` | *(timeout > 120s; keep `36,220`)* | — | — | — | `> 120s` | — |
| `20` (`21`) | `(6, 12)` | `36,220` | `36,000` | **`35,999`** | `1` | `41,793,530` | `0` | `92.64s` | `ee62018df28857a7` |

*(At `n = 18`, `(6, 11)` was the #1 bottleneck of `WLin19` at `dCell = 40,127`; lowering `(6, 11)` & `(6, 12)` to `36,249` immediately shaved `-0.20` nats on `k = 19 G_SetII` before `HKZ-3` added another `-0.10` nats. At `n = 18 (6, 11)`, `g_min = 35,500` timed out at `150s` due to a new profile crossing the Hadamard threshold between `35,500` and `36,250`.)*

---

## 3. Dropped Top Primes & Exact `∑ p⁹` Compute Savings

### 3A. Contiguous-Prefix Prime Lists (`p ≥ p_min`, `p ∤ baseLcm`)

| `k` | Track | Floor | Allikvere (`#p`, `p_max`) | `WLin` (`#p`, `p_max`) | **Stacked `WLin+HKZ3+BT4a` (`#p`, `p_max`)** | **Dropped vs Allikvere** | **Extra Drop vs `WLin`** | **`∑ p⁹` Speedup vs Allikvere** | `∑ p⁹` Speedup vs `WLin` |
|---:|---|---|---:|---:|---|---|---|---:|---:|
| 18 | `P` | `p ≥ 19` | `96` (`563`) | `95` (`557`) | **`95` (`557`)** | `[563]` (`-1`) | — | **`1.142×` (`-12.4%`)** | `1.000×` |
| 18 | `P` | `p ≥ 211` | `84` (`733`) | `83` (`727`) | **`83` (`727`)** | `[733]` (`-1`) | — | **`1.099×` (`-9.0%`)** | `1.000×` |
| 19 | `G_SetII` | `p ≥ 23` | `106` (`619`) | `104` (`613`) | **`104` (`613`)** | `[617, 619]` (`-2`) | — | **`1.208×` (`-17.2%`)** | `1.000×` |
| 19 | `G_SetII` | `p ≥ 211` | `94` (`809`) | `92` (`787`) | **`92` (`787`)** | `[797, 809]` (`-2`) | — | **`1.204×` (`-17.0%`)** | `1.000×` |
| 19 | `P` | `p ≥ 331` | `93` (`937`) | `91` (`919`) | **`91` (`919`)** | `[929, 937]` (`-2`) | — | **`1.170×` (`-14.5%`)** | `1.000×` |
| 20 | `G` | `p ≥ 23` | `119` (`709`) | `117` (`691`) | **`117` (`691`)** | `[701, 709]` (`-2`) | — | **`1.205×` (`-17.0%`)** | `1.000×` |
| 20 | `P` | `p ≥ 23` | `123` (`739`) | `120` (`719`) | **`120` (`719`)** | `[727, 733, 739]` (`-3`) | — | **`1.329×` (`-24.7%`)** | `1.000×` |
| 21 | `G` | `p ≥ 23` | `134` (`821`) | `132` (`809`) | **`131` (`797`)** | **`[809, 811, 821]` (`-3`)** | **`[809]`** | **`1.315×` (`-23.9%`)** | **`1.099×`** |
| 21 | `P` | `p ≥ 23` | `139` (`853`) | `135` (`823`) | **`134` (`821`)** | **`[823, 827, 829, 839, 853]` (`-5`)** | **`[823]`** | **`1.502×` (`-33.4%`)** | **`1.088×`** |
| 21 | `P` | `p ≥ 401` | `121` (`1217`) | `117` (`1187`) | **`116` (`1181`)** | **`[1187, 1193, 1201, 1213, 1217]` (`-5`)** | **`[1187]`** | **`1.359×` (`-26.4%`)** | **`1.064×`** |

### 3B. Materialized Knapsack-Optimal Lean Prime Lists (`StagedCellsW*` vs `StagedCellsWLin*` vs `StagedCellsWLinHkz*`)

| Lean Prime List | Allikvere (`StagedCellsW*`) | `WLin` (`StagedCellsWLin*`) | **Stacked (`StagedCellsWLinHkz*`)** | **`∑ p⁹` vs Allikvere** | **`∑ p⁹` vs `WLin`** |
|---|---:|---:|---:|---:|---:|
| `primes_17_G_baseLcm_p_ge_257` | `81` `[257..787]` | `80` `[257..773]` | **`80` `[257..773]`** | **`1.114×` (`-10.25%`)** | `1.000×` |
| `primes_17_P_baseLcm_p_ge_211` | `84` `[211..751]` | `83` `[211..733]` | **`83` `[211..733]`** | **`1.123×` (`-10.92%`)** | `1.000×` |
| `primes_18_G_SetII_baseLcm_p_ge_211` | `94` `[211..811]` | `92` `[211..797]` | **`92` `[211..797]`** | **`1.169×` (`-14.44%`)** | `1.000×` |
| `primes_18_P_baseLcm_p_ge_331` | `92` `[331..947]` | `91` `[331..929]` | **`91` `[331..929]`** | **`1.170×` (`-14.49%`)** | `1.000×` |
| `primes_19_G_baseLcm_p_gt_20` | `119` `[23..739]` | `117` `[23..739]` | **`116` `[29..739]`** | **`1.144×` (`-12.59%`)** | `1.000×` |
| `primes_19_P_baseLcm_p_gt_20` | `123` `[23..757]` | `121` `[23..739]` | **`119` `[23..739]`** | **`1.342×` (`-25.48%`)** | **`1.105×` (`-9.48%`)** |
| `primes_19_P_baseLcm_p_ge_347` | `106` `[347..1051]` | `105` `[347..1039]` | **`103` `[347..1039]`** | **`1.221×` (`-18.07%`)** | **`1.070×` (`-6.55%`)** |
| `primes_20_G_baseLcm_p_gt_21` | `134` `[23..839]` | `132` `[23..839]` | **`131` `[23..839]`** | **`1.236×` (`-19.10%`)** | **`1.094×` (`-8.58%`)** |
| `primes_20_G_baseLcm_p_ge_401` | `116` `[401..1217]` | `114` `[401..1171]` | **`113` `[401..1171]`** | **`1.216×` (`-17.78%`)** | **`1.044×` (`-4.17%`)** |
| `primes_20_P_baseLcm_p_gt_21` | `139` `[23..881]` | `137` `[23..859]` | **`135` `[23..859]`** | **`1.415×` (`-29.32%`)** | **`1.273×` (`-21.45%`)** |
| `primes_20_P_baseLcm_p_ge_401` | `120` `[401..1237]` | `119` `[401..1217]` | **`117` `[401..1217]`** | **`1.271×` (`-21.30%`)** | **`1.130×` (`-11.52%`)** |

### 3C. Fleet `p ≥ 211 + q2_7c` Prime Lists (`k = 19..21`)

| Fleet Target (`p ≥ 211 + q2_7c`) | Allikvere | `WLin` | **Stacked `WLin+HKZ3+BT4a`** | **`∑ p⁹` vs Allikvere** | **`∑ p⁹` vs `WLin`** |
|---|---:|---:|---:|---:|---:|
| `k = 19 G_SetII + [37]` | `92p [..797]` | `90p [..797]` | **`90p [..797]`** | **`1.145×` (`-12.6%`)** | `1.000×` |
| `k = 19 P + [37]` | `94p [..811]` | `93p [..797]` | **`93p [..797]`** | **`1.108×` (`-9.7%`)** | `1.000×` |
| `k = 20 G` | `105p [..919]` | `103p [..877]` | **`103p [..877]`** | **`1.178×` (`-15.1%`)** | `1.000×` |
| `k = 20 P` | `108p [..937]` | `106p [..919]` | **`105p [..919]`** | **`1.297×` (`-22.9%`)** | `1.003×` |
| `k = 21 G` | `119p [..983]` | `117p [..983]` | **`116p [..983]`** | **`1.134×` (`-11.8%`)** | `1.000×` |
| `k = 21 P` (zero `GenumCaps`) | `124p [..1049]` | `120p [..997]` | **`119p [..983]`** | **`1.483×` (`-32.6%`)** | **`1.083×`** |

---

## 4. Ready-to-Launch `k = 18` Cluster Plan (`cafe-1` / `cafe-2`, Zero Idle Time)

Machine-readable manifest: [`ideas/lists/k18_linear_ready.json`](lists/k18_linear_ready.json) (all `verify_log_bound_cert_sub: PASS`).

| Option | Track & Bundle | `#p` (`[p_min..p_max]`) | `ln D_total` (Margin) | `∑ p⁹` Speedup vs Allikvere `p≥211 none` | Enqueue Notes |
|---|---|---:|---:|---:|---|
| **Primary Pure-Kernel** | **`P` (`517.2530`) + `q2_7c`** | **`81p` (`[211..719] \ {709}`)** | `519.0445` (`+1.7915`) | **`1.355×` (`-26.21%`)** | Zero `GenumCaps`; `lr-solver` `2,2,2,2` (`Q ≥ 3376 ≥ 1621`); only `+1` prime (`691`) vs Track `G`! |
| **Primary Track `G` (`q2_7c`)** | **`G` (`509.7383`) + `q2_7c`** | **`80p` (`[211..719] \ {691}`)** | `512.5063` (`+2.7680`) | **`1.203×` (`-16.89%`)** | 100% sound `genumCaps17_clean`; drops `733` & `691`; no `5³ = 125` gate needed. |
| **Compact Track `G` (`5c_7c`)** | `G` (`509.7383`) + `5c_7c` | `79p` (`[211..719] \ {397, 691}`) | `509.7413` (`+0.0030`) | `1.204×` (`-16.93%`) | Drops `397` additionally via `5³ = 125` gate (`PrimePowerGate`). |
| **Optional `lr_hybrid` Floor** | `P` + `q2_7c` (`p ≥ 163`) | `83p` (`[163..683]`) | `520.2601` (`+3.0071`) | **`2.403×` (`-58.38%`)** | Requires fleet-sharded `lr_hybrid` / `lr_tree_pure` on `p ∈ [163..199]` (`k=18 p=127` already benchmarked at `2.32M` L1 covers / `12s` on `4T` CPU). |

---

## 5. Verification Log

- **Rust generator & test suite:**
  - `cargo test --release --manifest-path tools/wbounds/Cargo.toml`: **14 / 14 passed**, `0` warnings (`0.85s`), including new `test_hkz3_dp_nat_soundness_and_strict_gain` verifying `HKZ3_SCALE = 10^8` exact-`ℕ` HKZ-3 DP soundness and strict gain over classical `B_2` PAV on `k19_m11_Fs` and real `Mix(.70, 1.0)` `R++` shifted `r = 6` profiles (`n = 18..20`).
- **Targeted `lake build` (all 7 created Lean 4 modules, `51,374` lines total):**
  - `lake build LonelyRunner.Sieve.BudgetTablesWLin17 LonelyRunner.Sieve.StagedCellsWLin18 LonelyRunner.Sieve.GenumCapsExtra LonelyRunner.Sieve.StagedCellsWLinHkz18 LonelyRunner.Sieve.StagedCellsWLinHkz19 LonelyRunner.Sieve.StagedCellsWLinHkz20 LonelyRunner.Sieve.StagedCellsWLinHkz21`
  - Result: **PASS** (`18,392` jobs, `6m21s`, **`0` errors, `0` warnings**).
- **Keyword audit (`sorry`, `admit`, `native_decide`, `ofReduceBool`, `axiom`):**
  - **`0` code occurrences** across all 7 Lean modules (matches appear only in header docstrings stating zero `sorry`/`native_decide`).
- **Exhaustive Lean `#print axioms` / `Lean.collectAxioms` audit (exit code `0`):**
  - `LonelyRunner.Sieve.BudgetTablesWLin17` (`6,390` lines): `1,154` theorems checked
  - `LonelyRunner.Sieve.StagedCellsWLin18` (`5,902` lines): `1,526` theorems checked
  - `LonelyRunner.Sieve.GenumCapsExtra` (`682` lines): `90` theorems checked
  - `LonelyRunner.Sieve.StagedCellsWLinHkz18` (`6,638` lines): `1,776` theorems checked
  - `LonelyRunner.Sieve.StagedCellsWLinHkz19` (`9,644` lines): `2,315` theorems checked
  - `LonelyRunner.Sieve.StagedCellsWLinHkz20` (`9,802` lines): `2,356` theorems checked
  - `LonelyRunner.Sieve.StagedCellsWLinHkz21` (`12,316` lines): `2,857` theorems checked
  - **Total: `12,074` theorems audited, `0` disallowed axioms, distinct axioms strictly `[propext, Classical.choice, Quot.sound]`.**
  - Explicit `#print axioms` on all 10 top-level `lonelyRunnerPosInt_WLin*_baseLcm_p_ge_*` theorems (`StagedCellsWLin18` and `StagedCellsWLinHkz18..21`, Tracks `G`/`G_SetII` and `P`): strictly `[propext, Classical.choice, Quot.sound]`.
- **`k = 18` cluster manifest verification:**
  - `ideas/lists/k18_linear_ready.json`: all 12 candidate prime lists across `{G, P} × {none, q2_7c, 5c_7c} × {safe_p211, hybrid_p163}` passed exact rational `verify_log_bound_cert_sub`.
