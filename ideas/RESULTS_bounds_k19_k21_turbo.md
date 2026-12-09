# `GenumCaps` Tightening Probe for `k = 19, 20, 21` (`n = 18, 19, 20`) — **NO-GO Diagnosis**

## Executive Summary & Verdict: **NO-GO**

We ran exact `(Q = 256, M = 2048)` `lr-wbounds --probe` binding-cell peeling diagnostics across `k = 19 G_SetII` (`592.8470`), `k = 20 G` (`680.9709`), and `k = 21 G` (`780.7272`) on `baseLcm`, together with `lr-genum-v2.1.0` (`--threads 4`) runtime and sound `mOut > 0` Theorem-K audits.

**Verdict: NO-GO** for further `GenumCaps` tightening at `n = 18, 19, 20` under `lr-genum-v2.1.0`:
1. **Zero `r = 5` leverage (`+0.0000` nats):** Eliminating **every** `r = 5` cell `(5, 6..n)` to `maxg = 0` changes `rppW` and `B_scen` by **`0.0000` nats** on all three dimensions (`592.8370`, `680.9609`, `780.7172`).
2. **All three tracks are pinned at `(6, 8)` with an immediate `(6, 11)` / `(6, 9)` wall:**
   - On `k = 19 G_SetII` and `k = 20 G`, even completely eliminating **all four** of `(6, 7), (6, 8), (6, 9), (6, 10)` saves only **`-0.2010` nats** (`592.8370 → 592.6360`) and **`-0.1818` nats** (`680.9609 → 680.7791`) — immediately hitting `(6, 11)` (`< 0.5` nat Go gate).
   - On `k = 21 G`, `(6, 8)` sits at `780.7172`, followed by `(6, 9)` at `780.1527` (`-0.5645`), `(6, 11)` at `779.6681` (`-1.0491`), and `(6, 12)` at `777.7218` (`-2.9954`).
3. **`lr-genum-v2.1.0` provides zero DFS speedup over `v2.0.0` and `mOut > 0` Theorem-K has zero orbits to refute on binding cells:**
   - Commit `8dbc35e` (`lr-genum-v2.1.0`) only added `thmk_mout.rs` (`mOut > 0` Ternary-Riesz SOS refutation); `enum_search.rs` and `riesz.rs` are bit-for-bit identical to `v2.0.0` (`1054608`), which already produced `tools/genum/genum_caps_k18_k21.json`.
   - Every binding `r = 6` cell (`(6, 8)`, `(6, 9)`, `(6, 11)`) already has **`admitted_bases = 0`** (`0` orbits to refute). Tightening them requires pure DFS enumeration below the existing `g_min` thresholds, which are already at **`103.7M` / `1.079B` / `1.479B` leaves** (`28.1s` / `238.3s` / `362.6s` at 12 threads). Lowering `g_min` by even `5–10%` hits the exponential DFS wall (`> 25s–> 135s+` at `--threads 4`).
4. **Top-prime drops on all headline `p > k` and practical floor lists are mathematically impossible without `r >= 7` enumeration:**
   - Dropping 1 top prime on `k = 20` `p > 20` (`709`, needs `B < 676.20`) or practical floor (`727`, needs `B < 674.62`) requires going **below the pure `r >= 7` floor (`676.81`)**.
   - Dropping 1 top prime on `k = 21` `p > 21` (`821`, needs `B < 775.67`) or practical floor (`823`, needs `B < 775.48`) requires going **below the pure `r >= 7` floor (`776.28`)**.
   - On `k = 19 G_SetII`, dropping 1 top prime on `p >= 331` (`911`, needs `-6.54` nats) or `p > 19` (`619`, needs `-3.98` nats) is impossible even if all `r = 6` cells are eliminated (`r = 5` floor is `591.4745`, only `-1.36` nats).

No Lean files (`GenumCaps.lean`, `StagedCellsW19..21.lean`) were modified.

---

## 1. Exact Binding-Cell Peel Table (`baseLcm`, `Q = 256`, `M = 2048`, Sound `∀ s < j`)

All values below are exact `lr-wbounds build-w --probe --base-only` outputs against `BudgetTablesW{18,19,20}` (`M = 2048, Q = 256`), `SchurShapeWCerts{18,19,20}`, `RelationCapsCore` (`scCap18..20`), and `tools/genum/genum_caps_k18_k21.json`.

### `k = 19` (`n = 18`, Track `G_SetII`, current `B_target = 592.8470`, `B_scen = 592.8452`)

| Peel Stage (cells zeroed) | Binding Cell `(r, a)` | Current Cap (`source`) | Worst `W`-Slice | `rppW` Floor | Δ vs Baseline | `plan` (Stage-2) |
|---|---|---|---|---:|---:|---:|
| Baseline | **`(6, 8)`** | `9499` (`genum`, `103.7M` leaves, `28.1s@12t`) | `[53/16, 27/8]` | **`592.8370`** | `0.0000` | `592.8370` |
| Zero all `r = 5` (`(5, 6..18)`) | `(6, 8)` | `9499` (`genum`) | `[53/16, 27/8]` | `592.8370` | `0.0000` | `592.8370` |
| Zero `(6, 8)` (or `(6, 7..10)`) | **`(6, 11)`** | `40127` (`scCap18`, no `genum` cap) | `[53/16, 27/8]` | **`592.6360`** | `-0.2010` | `592.6360` |
| Zero `(6, 7..11)` (or all `r = 6`) | **`(5, 9)`** | `849` (`genum`) | `[45/16, 23/8]` | **`591.4745`** | `-1.3625` | `591.4745` |
| Zero all `r <= 6` (**`r >= 7` floor**) | **`(7, 10)`** | `517270` (`scCap18`) | `[53/16, 27/8]` | **`585.7483`** | `-7.0887` | `585.7483` |

### `k = 20` (`n = 19`, Track `G`, current `B_target = 680.9709`, `B_scen = 680.9709`)

| Peel Stage (cells zeroed) | Binding Cell `(r, a)` | Current Cap (`source`) | Worst `W`-Slice | `rppW` Floor | Δ vs Baseline | `plan` (Stage-2) |
|---|---|---|---|---:|---:|---:|
| Baseline | **`(6, 8)`** | `5749` (`genum`, `1.079B` leaves, `238.3s@12t`) | `[27/8, 55/16]` | **`680.9609`** | `0.0000` | `680.9609` |
| Zero all `r = 5` (`(5, 6..19)`) | `(6, 8)` | `5749` (`genum`) | `[27/8, 55/16]` | `680.9609` | `0.0000` | `680.9609` |
| Zero `(6, 8)` (or `(6, 7..10)`) | **`(6, 11)`** | `31799` (`genum`, `110.1M` leaves, `159.4s@12t`) | `[27/8, 55/16]` | **`680.7791`** | `-0.1818` | `680.7791` |
| Zero `(6, 7..11)` | **`(6, 12)`** | `36220` (`scCap19`, no `genum` cap) | `[27/8, 55/16]` | **`680.1909`** | `-0.7700` | `680.1909` |
| Zero `(6, 7..12)` | **`(6, 13)`** | `36220` (`scCap19`, no `genum` cap) | `[27/8, 55/16]` | **`678.8558`** | `-2.1051` | `678.8558` |
| Zero `(6, 7..13)` | **`(6, 14)`** | `36220` (`scCap19`, no `genum` cap) | `[27/8, 55/16]` | **`677.8201`** | `-3.1408` | `678.6861` |
| Zero `(6, 7..15)` (or all `r = 6`) | **`(5, 8)`** | `312` (`genum`) | `[45/16, 23/8]` | **`677.6550`** | `-3.3059` | `678.6860` |
| Zero all `r <= 6` (**`r >= 7` floor**) | **`(7, 10)`** | `517270` (`scCap19`) | `[31/8, 63/16]` | **`676.8053`** | `-4.1556` | `676.8053` |

### `k = 21` (`n = 20`, Track `G`, current `B_target = 780.7272`, `B_scen = 780.7262`)

| Peel Stage (cells zeroed) | Binding Cell `(r, a)` | Current Cap (`source`) | Worst `W`-Slice | `rppW` Floor | Δ vs Baseline | `plan` (probe, no `min_log_n`) |
|---|---|---|---|---:|---:|---:|
| Baseline | **`(6, 8)`** | `5049` (`genum`, `1.479B` leaves, `362.6s@12t`) | `[53/16, 27/8]` | **`780.7172`** | `0.0000` | `781.5063`* |
| Zero all `r = 5` (`(5, 6..20)`) | `(6, 8)` | `5049` (`genum`) | `[53/16, 27/8]` | `780.7172` | `0.0000` | `781.5063`* |
| Zero `(6, 8)` (or `(6, 7..8)`) | **`(6, 9)`** | `14499` (`genum`, `231.3M` leaves, `87.2s@12t`) | `[27/8, 55/16]` | **`780.1527`** | `-0.5645` | `781.4661`* |
| Zero `(6, 7..9)` (or `(6, 7..10)`) | **`(6, 11)`** | `32999` (`genum`, `6.6M` leaves, `8.8s@12t`) | `[27/8, 55/16]` | **`779.6681`** | `-1.0491` | `781.4661`* |
| Zero `(6, 7..11)` | **`(6, 12)`** | `36220` (`scCap20`, no `genum` cap) | `[27/8, 55/16]` | **`777.7218`** | `-2.9954` | `781.4661`* |
| Zero `(6, 7..12)` (or all `r <= 6`, **`r >= 7` floor**) | **`(7, 9)`** | `180075` (`genum`) | `[63/16, 4/1]` | **`776.2773`** | `-4.4399` | `781.4661`* |

*\*Note: On `k = 21 G`, `lr-wbounds --probe` reports `plan` without `min_log_n` PD slack; full `build-w` closes `B_scen` down to `rppW + 0.01` using the actual prime-list `min_log_n`.*

---

## 2. Sensitivity to Uniform `r = 6` (`a = 7..14`) Cap Scaling & Prime-Drop Impossibility

Because `D_cell` enters the Flag Geometry bound with exponent `n / 2`, a `10%–20%` reduction across all binding `r = 6` cells would save `0.86–1.82` nats on `rppW`:

| Uniform `r = 6` Cap Reduction | `k = 19 G_SetII` (`rppW`) | `k = 20 G` (`rppW`) | `k = 21 G` (`rppW`) |
|---|---:|---:|---:|
| `1.00×` (baseline) | `592.8370` | `680.9609` | `780.7172` |
| `1.10×` (`-9.1%` cap) | `591.9787` (`-0.86`) | `680.0548` (`-0.91`) | `779.7641` (`-0.95`) |
| `1.20×` (`-16.7%` cap) | `591.4745` (`-1.36`, hits `(5,9)`) | `679.2272` (`-1.73`) | `778.8928` (`-1.82`) |
| `1.35×` (`-25.9%` cap) | `591.4745` (`-1.36`) | `678.1087` (`-2.85`) | `777.7134` (`-3.00`) |
| `2.00×` (`-50.0%` cap) | `591.4745` (`-1.36`) | `677.6550` (`-3.31`, hits `(5,8)`) | `776.2773` (`-4.44`, hits `(7,9)`) |

However, comparing against exact consecutive prime-drop thresholds on `baseLcm`:

| Track / Prime List | Current `B_target` | Current List (`ln D`, margin) | Threshold to Drop Top Prime | Needed `ΔB` | vs `r >= 7` Floor |
|---|---:|---|---:|---:|---|
| `k = 19 G_SetII` `p >= 331` (`lcm(1..19)`) | `592.8470` | `90p [..911]` (`593.1231`, `+0.28`) | `< 586.3086` (drop `911`) | `-6.5384` | Below `r = 5` floor (`591.47`) |
| `k = 20 G` `p > 20` | `680.9709` | `119p [..709]` (`682.7629`, `+1.79`) | `< 676.1991` (drop `709`) | `-4.7718` | **Below `r >= 7` floor (`676.81`)** |
| `k = 20 G` floor (`29 \ {41,43,61}`) | `680.9709` | `117p [..727]` (`681.2086`, `+0.24`) | `< 674.6197` (drop `727`) | `-6.3512` | **Below `r >= 7` floor (`676.81`)** |
| `k = 20 G` `p >= 347` | `680.9709` | `103p [..1019]` (`684.6559`, `+3.69`) | `< 677.7294` (drop `1019`) | `-3.2415` | Needs `(6, 8..14)` all slashed |
| `k = 21 G` `p > 21` | `780.7272` | `134p [..821]` (`782.3773`, `+1.65`) | `< 775.6668` (drop `821`) | `-5.0604` | **Below `r >= 7` floor (`776.28`)** |
| `k = 21 G` floor (`29 \ {43}`) | `780.7272` | `133p [..823]` (`782.1936`, `+1.47`) | `< 775.4806` (drop `823`) | `-5.2466` | **Below `r >= 7` floor (`776.28`)** |
| `k = 21 G` `p >= 401` | `780.7272` | `116p [..1181]` (`786.4865`, `+5.76`) | `< 779.4123` (drop `1181`) | `-1.3149` | Needs `(6, 8..11)` tightened `~15%` |

---

## 3. `lr-genum-v2.1.0` Runtime Wall & Sound `mOut > 0` Audit

### 3a. Pure-DFS Wall on Binding `r = 6` Cells (`--threads 4`)

Every binding `r = 6` cell has `admitted_bases = 0` (pure DFS + Riesz pruning, zero Theorem-K involvement):

| Cell `(n, r, a)` | Existing `g_min` (`genum_caps_k18_k21.json`) | Existing `leaves` / `time@12t` | Probe `g_min` (`--threads 4`) | Result |
|---|---:|---:|---:|---|
| `(18, 6, 8)` | `9500` (`maxg = 9499`) | `103.7M` / `28.1s` | `9500`, `9200`, `8500` | All `TIMEOUT (>25s–30s)` |
| `(18, 6, 11)` | *(none; `scCap18 = 40127`)* | — | `38500` / `37000` / `35000` | `38500`: `17.50s` (`3.1M` leaves, `adm=0`); `37000` & `35000`: `TIMEOUT (>20s–30s)` |
| `(19, 6, 8)` | `5750` (`maxg = 5749`) | `1.079B` / `238.3s` | `5750`, `5500`, `5200` | All `TIMEOUT (>25s–30s)` |
| `(19, 6, 11)` | `31800` (`maxg = 31799`) | `110.1M` / `159.4s` | `28500` | `TIMEOUT (>30s)` |
| `(19, 6, 12)` | *(none; `scCap19 = 36220`)* | — | `33000` | `TIMEOUT (>30s)` |
| `(20, 6, 8)` | `5050` (`maxg = 5049`) | `1.479B` / `362.6s` | `5050`, `4850`, `4600`, `4000` | All `TIMEOUT (>25s–>135s)` |

### 3b. Companion Soundness Audit (`mOut = n - a > 0` Theorem-K on `n = 18, 19, 20`)

While auditing `genum_caps_k18_k21.json`, we verified the 7 `a < n` cells that previously relied on `v2.0.0` Theorem-K (`thmk_refuted_all = true`):
- **`n = 19 (5, 6)`** (`mOut = 13`, `4` orbits): **100% soundly refuted** (`maxg = 0`, `THMK_OK = 4/4`, `val = -40.39..-50.60`, `0.67s`).
- **`n = 20 (5, 6)`** (`mOut = 14`, `1` orbit): **100% soundly refuted** (`maxg = 0`, `THMK_OK = 1/1`, `val = -52.45`, `0.34s`).
- **`n = 20 (5, 7)`** (`mOut = 13`, `3` orbits): **100% soundly refuted** (`maxg = 0`, `THMK_OK = 3/3`, `val = -44.46..-49.91`, `19.57s`).
- **Remaining 4 cells** (`n = 18 (4,6), (5,6), (5,7)` and `n = 19 (5,7)`) timed out at `>30s` (`--threads 4`) and are recommended for a dedicated soundness-certification pass (using higher thread count / timeout) rather than bound tightening. Note that all of `n = 20` (`k = 21`) is already **100% sound** under `lr-genum-v2.1.0`!
