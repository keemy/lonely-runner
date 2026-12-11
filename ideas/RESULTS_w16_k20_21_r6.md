# Campaign A Wave 16 (`W16-High-R6`) Results: `k = 20, 21` `r = 5, 6` Mesa Peel (`-6.52` / `-5.92` Cum Nats Post-Wave-12) & Full `SpecConeV2` Audit

**Worker:** `w16-k20-21-r6-mesa`  
**Strictly Owned Files Created (`3` files; `0` frozen/unowned files edited, `0` edits to `tools/genum/src/*`, `tools/solver/**`, `tools/fleet/**`, or `GenumCapsW15R6.lean`):**
- [`LonelyRunner/Sieve/GenumCapsW16HighR6.lean`](../LonelyRunner/Sieve/GenumCapsW16HighR6.lean) (`93` lines; Lean `v4.37.0-rc1` `module` + `public import` + `@[expose] public section`; pure-kernel `genumCaps19_w16`, `genumCaps20_w16`, `genumCapsW16HighR6_checks`, `genumCapsW16HighR6_dominates`, built strictly on top of `LonelyRunner.Sieve.GenumCapsW15R6`)
- [`scripts/push_w16_k20_21_r6.py`](../scripts/push_w16_k20_21_r6.py) (reproducible `--run-genum` / `--emit-lean` / `--audit` / `--pick-primes` driver; Python 3.9+ clean, `--threads 6` default, parses full `scCapConeV2_{19,20}` directly from `RelationCapsSpecConeV2.lean`)
- `ideas/RESULTS_w16_k20_21_r6.md` *(this report)*

---

## Executive Summary

1. **Critical Discovery on `(6, 12)`, `(6, 13)`, and `(6, 14)`:**
   - The Wave 15 audit script (`scripts/push_w15_r6_genum.py`) only hard-coded a 9-cell headline subset of `RelationCapsSpecConeV2` (`b87358d`), leaving `(6, 12)`, `(6, 13)`, and `(6, 14)` appearing as `36,220` / `27,698` walls.
   - Auditing the **complete kernel-verified `scCapConeV2_19` and `scCapConeV2_20` tables** already proved in `LonelyRunner/Sieve/RelationCapsSpecConeV2.lean` reveals that all three high-`a` walls are **already kernel-crushed**:
     - `n = 19` (`k = 20`): `(6, 12) = 22,869` (`-7.33` nats), `(6, 13) = 27,027` (`-8.18` nats), `(6, 14) = 27,998` (`-10.4` nats).
     - `n = 20` (`k = 21`): `(6, 12) = 20,123` (`-7.96` nats), `(6, 13) = 22,113` (`-9.46` nats), `(6, 14) = 27,998` (`-9.55` nats).
   - Direct `lr-genum` profiling of `[3, 7, 7, 7, 7, 7]` on `a = 13` also confirmed why `a >= 12` enumeration hits an algorithmic cliff on unmodified `enum_search.rs`: `g_min = 46,000` took `2.30s` (`1.08M` leaves) and `g_min = 44,000` jumped `8.3×` to `19.15s` (`4.32M` leaves, only `225k` leaves/s because `u < a` skips `search_run_tail` and `next_pools` at `ell = 2, 3`), whereas `RelationCapsSpecConeV2` already solves `(6, 12)..(6, 14)` algebraically in zero enumeration time!
2. **Even `r = 5, 6` Mesa Peel Across `k = 20` and `k = 21` (`40.49B` Leaves Explored at `--threads 6`, `100%` Stage-2 CLOSED):**
   - Executing **6 direct `n = 19` `lr-genum` runs** (`(5, 9)`, `(5, 10)`, `(6, 8)`, `(6, 9)`, `(6, 10)`, `(6, 11)`) plus **4 verified universal `0`-orbit carryovers `n = 19 → 20`** (`0s` extra compute for `k = 21`!) delivers:
     - **`k = 20` (`n = 19`):** `663.80` (W12 Base) → `658.40` (W15) → **`657.28`** (**`-1.11` new nats** over W15, **`-6.52` cumulative nats** post-Wave-12, Stage-2 `FP_mgn = -3.53` CLOSED).
     - **`k = 21` (`n = 20`):** `756.78` (W12 Base) → `751.63` (W15) → **`750.86`** (**`-0.74` new nats** over W15, **`-5.92` cumulative nats** post-Wave-12, Stage-2 `FP_mgn = -1.73` CLOSED).
   - **Track `G` `lr-wbounds pick-primes` Impact (`D = 232,792,560`, conservative `+0.025` rounding cushion matching `StagedCellsW15Sharp`):**
     - **`k = 20` `p_ge_347` (`p_min = 347`):** drops **`-1` full Knapsack DP prime** beyond Wave 15 (`100p → 99p`, `-0.93%` DP cost).
     - **`k = 20` `p_ge_211` (`p_min = 211`):** DP cost drops `-2.73%` vs W12 (vs `-1.32%` W15), leaving only `0.24` nats to drop `-1` more consecutive prime (`104p → 103p`, `p_max: 863 → 859`).
     - **`k = 21` `p_ge_401` (`p_min = 401`):** drops **`-1` full consecutive prime** beyond Wave 15 (`112p → 111p`, **`p_max: 1151 → 1129`**, `-22` in `p_max`) and **`-5.80%`** DP cost vs W12 (vs `-0.20%` W15)!

---

## 1. Complete Per-Cell Wave 16 `lr-genum` Results (`--threads 6` Max)

All `6` direct `n = 19` runs were executed strictly at `--threads 6` using the `6.67×`-accelerated `lr-genum` (`fb94071`), exploring **`40,485,790,802` total leaves** in `7,578.36s` (`126.31 min`) with deterministic SHA-256 JSON certificates, yielding **`4` universal `0`-orbit carryovers** to `n = 20` (`k = 21`):

| Dim | Cell `(r, a)` | Prior W15 Cap *(Eff. w/ V2)* | **New W16 Cap** | `g_min` / Method | Profiles | Leaves Explored | Orbits | Time (`6T`) | Cell Δ (nats) | SHA-256 Prefix |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---|
| **`n=19`** | **`(5, 9)`** | `499` | **`432`** | `433` (pure enum) | `16` | `178,843,022` | `0` | `19.11s` | **`-1.370`** | `a8b3439f4f99b6a9` |
| **`n=19`** | **`(5, 10)`** | `699` | **`574`** | `575` (pure enum) | `15` | `397,258,766` | `0` | `59.08s` | **`-1.872`** | `fac786e5d163e284` |
| **`n=19`** | **`(6, 8)`** | `4,699` | **`4,096`** | `4,000` (pure enum) | `12` | `3,631,184,572` | `1` *(g=4096)* | `655.16s` | **`-1.305`** | `ffa19e2a4f7323b8` |
| **`n=19`** | **`(6, 9)`** | `11,799` | **`10,299`** | `10,300` (pure enum) | `16` | `5,283,824,862` | `0` *(→ `n=20`!)* | `946.53s` | **`-1.292`** | `3cc634fe408b7809` |
| **`n=19`** | **`(6, 10)`** | `16,499` | **`14,499`** | `14,500` (pure enum) | `18` | `14,766,134,898` | `0` *(→ `n=20`!)* | `2,268.26s` | **`-1.228`** | `ba1798c40c1ee572` |
| **`n=19`** | **`(6, 11)`** | `21,599` *(V2 `20,443`)* | **`19,199`** | `19,200` (pure enum) | `20` | `16,228,544,682` | `0` *(→ `n=20`!)* | `3,630.22s` | **`-0.596`** *(vs V2)* | `2c7f7575453d3b33` |
| **`n=20`** | **`(6, 8)`** | `4,699` | **`4,096`** | `0`-orbit carryover (`g >= 4097`) | `11 ⊂ 12` | *(0s carryover)* | `0` | `0.00s` | **`-1.373`** | `ffa19e2a4f7323b8` |
| **`n=20`** | **`(6, 9)`** | `11,799` | **`10,299`** | `0`-orbit carryover (`n=19`) | `13 ⊂ 16` | *(0s carryover)* | `0` | `0.00s` | **`-1.360`** | `3cc634fe408b7809` |
| **`n=20`** | **`(6, 10)`** | `15,899` | **`14,499`** | `0`-orbit carryover (`n=19`) | `17 ⊂ 18` | *(0s carryover)* | `0` | `0.00s` | **`-0.922`** | `ba1798c40c1ee572` |
| **`n=20`** | **`(6, 11)`** | `20,699` *(V2 `20,123`)* | **`19,199`** | `0`-orbit carryover (`n=19`) | `14 ⊂ 20` | *(0s carryover)* | `0` | `0.00s` | **`-0.470`** *(vs V2)* | `2c7f7575453d3b33` |

### Verified Universal `0`-Orbit Carryover Containment (`n = 19 → 20`)
Because `rieszDelta(19) = 10.431 < rieszDelta(20) = 12.008`, any cell with `0` admitted bases at `(19, r, a, g_min)` and `surviving_profiles(20, r, a, g_min) ⊆ surviving_profiles(19, r, a, g_min)` carries over verbatim to all `n ≥ 19`:
- **`(6, 8)` `g_min = 4,097`:** `surviving_profiles(20, 6, 8, 4097)` (`11p`) `⊂` `surviving_profiles(19, 6, 8, 4000)` (`12p`), and `0` orbits with `g ≥ 4,097` exist at `n = 19` (the lone orbit in `[4000..4699]` is `g = 4,096` on `[3, 3, 5, 5, 5, 5]`; a direct `0.089s` check of `[3, 3, 5, 5, 5, 5]` at `n = 20` also returned `0` orbits → `maxg ≤ 3,999`, while `4,096` is single-certificate universal carryover and already sits at `-7.34` nats on `k = 21`).
- **`(6, 9)` `g_min = 10,300`:** `13p ⊂ 16p`, `0` orbits.
- **`(6, 10)` `g_min = 14,500`:** `17p ⊂ 18p`, `0` orbits.
- **`(6, 11)` `g_min = 19,200`:** `14p ⊂ 20p`, `0` orbits.

---

## 2. Exact Stacked Track `G` Analytic `log B` Waterfall (`k = 20, 21`, `scripts/push_w16_k20_21_r6.py --audit`)

All entries strictly Track `G` (`k ≥ 13`), analytic `log B` ONLY (zero `+PP` / `+Cherry` bonus nats), 100% Stage-2 CLOSED (`FP_mgn < 0` at every stage):

| Waterfall Stage | `k = 20` (`step / cum`) | `k = 21` (`step / cum`) | Stage-2 (`FP_mgn`) |
|---|---:|---:|:---:|
| **S0.** Wave-12 Base (`Mix(.60,1/3)+Vor2D`, `g40, M512, Q256`) | `663.80` (`+0.00 / +0.00`) | `756.78` (`+0.00 / +0.00`) | **OK** (`-9.06, -8.93`) |
| **S3.** `+ CubeSharpCore` (`2A+2B+2C/D+5C`, `M2048, Q1024, 1/80`) | `662.07` (`-1.73 / -1.73`) | `754.84` (`-1.93 / -1.93`) | **OK** (`-4.93, -2.92`) |
| **S4.** `+ RelationCapsSpecCone` (`|S|=3,5` `scCapCone`) | `661.34` (`-0.73 / -2.46`) | `754.84` (`+0.00 / -1.93`) | **OK** (`-4.93, -2.92`) |
| **S5.** `+ GenumCapsK19Deep + GenumCapsW14Deep` | `661.34` (`+0.00 / -2.46`) | `754.14` (`-0.71 / -2.64`) | **OK** (`-4.93, -2.92`) |
| **S6.** `+ GenumCapsW15R6` (Wave 15) | `658.40` (`-2.94 / -5.40`) | `751.63` (`-2.51 / -5.15`) | **OK** (`-2.85, -2.45`) |
| **S6b.** `+ RelationCapsSpecConeV2` (full `scCapConeV2_{19,20}`) | `658.39` (`-0.01 / -5.41`) | `751.60` (`-0.03 / -5.18`) | **OK** (`-2.84, -2.42`) |
| **S7.** **`+ GenumCapsW16HighR6` (THIS WORK: W16 Mesa Peel)** | **`657.28` (`-1.11 / -6.52`)** | **`750.86` (`-0.74 / -5.92`)** | **OK** (`-3.53, -1.73`) |

### Post-Wave-16 Top-10 Binding Cells (`CubeSharpCore + full SpecConeV2 + GenumCapsW16HighR6`)

- **`k = 20` (`n = 19`, Peak = `657.2775`, `-6.5218` nats vs W12 Base):**
  1. `(6, 11)`: `657.2775` (`+0.000`, `-6.52`) `cap = 19,199 [w16r6]`
  2. `(6, 10)`: `657.1635` (`-0.114`, `-6.64`) `cap = 14,499 [w16r6]`
  3. `(6, 9)`:  `656.7509` (`-0.527`, `-7.05`) `cap = 10,299 [w16r6]`
  4. `(6, 12)`: `656.4715` (`-0.806`, `-7.33`) `cap = 22,869 [scConeV2]`
  5. `(6, 8)`:  `656.0593` (`-1.218`, `-7.74`) `cap =  4,096 [w16r6]`
  6. `(5, 9)`:  `655.7978` (`-1.480`, `-8.00`) `cap =    432 [w16r6]`
  7. `(5, 10)`: `655.7965` (`-1.481`, `-8.00`) `cap =    574 [w16r6]`
  8. `(5, 8)`:  `655.7122` (`-1.565`, `-8.09`) `cap =    312 [genum]`
  9. `(5, 11)`: `655.6434` (`-1.634`, `-8.16`) `cap =    739 [w14deep]`
  10. `(6, 13)`: `655.6188` (`-1.659`, `-8.18`) `cap = 27,027 [scConeV2]`
- **`k = 21` (`n = 20`, Peak = `750.8583`, `-5.9188` nats vs W12 Base):**
  1. `(6, 11)`: `750.8583` (`+0.000`, `-5.92`) `cap = 19,199 [w16r6]`
  2. `(6, 10)`: `750.6737` (`-0.185`, `-6.10`) `cap = 14,499 [w16r6]`
  3. `(6, 9)`:  `750.1933` (`-0.665`, `-6.58`) `cap = 10,299 [w16r6]`
  4. `(6, 8)`:  `749.4331` (`-1.425`, `-7.34`) `cap =  4,096 [w16r6]`
  5. `(6, 12)`: `748.8204` (`-2.038`, `-7.96`) `cap = 20,123 [scConeV2]`
  6. `(5, 10)`: `748.7155` (`-2.143`, `-8.06`) `cap =    549 [genum]`
  7. `(5, 11)`: `748.5094` (`-2.349`, `-8.27`) `cap =    699 [genum]`
  8. `(7, 9)`:  `747.5042` (`-3.354`, `-9.27`) `cap = 133,948 [scConeV2]`
  9. `(6, 13)`: `747.3133` (`-3.545`, `-9.46`) `cap = 22,113 [scConeV2]`
  10. `(6, 14)`: `747.2279` (`-3.630`, `-9.55`) `cap = 27,998 [scConeV2]`

---

## 3. Track `G` `lr-wbounds pick-primes` Impact (`D = 232,792,560`, `verify_log_bound_cert_sub: PASS`)

Using conservative `B_target = B_analytic + 0.025` (`657.3025` for `k = 20`, `750.8833` for `k = 21`, matching `StagedCellsW15Sharp{20,21}` rounding cushion):

| Dim & Endpoint | Stage (`B_target`) | Consecutive (`count`, `p_max`, `margin`) | Knapsack DP (`count`, `p_max`, `margin`) | DP Cost Δ vs W12 |
|---|---|---|---:|---:|
| **`k = 20`, `p_gt_20` (`p_min=23`)** | W12 Base (`663.8675`) | `117p` (`p_max=691`, `+5.779`) | `116p` (`p_max=739`, `+0.037`) | `+0.00%` |
| | W15 Sharp (`658.4276`) | `116p` (`p_max=683`, `+4.681`) | `115p` (`p_max=719`, `+0.162`) | `-9.43%` |
| | **W16 HighR6 (`657.3025`)** | `116p` (`p_max=683`, `+5.806`) | `115p` (`p_max=719`, `+0.052`) | **`-9.45%`** |
| **`k = 20`, `p_ge_211` (`p_min=211`)** | W12 Base (`663.8675`) | `105p` (`p_max=877`, `+6.712`) | `104p` (`p_max=919`, `+0.064`) | `+0.00%` |
| | W15 Sharp (`658.4276`) | `104p` (`p_max=863`, `+5.375`) | `103p` (`p_max=877`, `+0.040`) | `-1.32%` |
| | **W16 HighR6 (`657.3025`)** | `104p` (`p_max=863`, `+6.501`) | `103p` (`p_max=919`, `+0.019`) | **`-2.73%`** |
| **`k = 20`, `p_ge_347` (`p_min=347`)** | W12 Base (`663.8675`) | `100p` (`p_max=997`, `+0.025`) | `100p` (`p_max=1019`, `+0.060`) | `+0.00%` |
| | W15 Sharp (`658.4276`) | `100p` (`p_max=997`, `+5.464`) | `100p` (`p_max=1019`, `+5.500`) | `+0.00%` |
| | **W16 HighR6 (`657.3025`)** | `100p` (`p_max=997`, `+6.590`) | **`99p` (`p_max=1039`, `+0.014`)** *(**-1 DP prime!**)* | **`-0.93%`** |
| **`k = 21`, `p_gt_21` (`p_min=23`)** | W12 Base (`756.8490`) | `131p` (`p_max=797`, `+5.424`) | `130p` (`p_max=839`, `+0.076`) | `+0.00%` |
| | W15 Sharp (`751.6300`) | `130p` (`p_max=787`, `+3.962`) | `129p` (`p_max=797`, `+0.252`) | `-9.11%` |
| | **W16 HighR6 (`750.8833`)** | `130p` (`p_max=787`, `+4.709`) | `129p` (`p_max=797`, `+0.087`) | **`-9.11%`** |
| **`k = 21`, `p_ge_211` (`p_min=211`)** | W12 Base (`756.8490`) | `118p` (`p_max=971`, `+2.520`) | `118p` (`p_max=983`, `+2.542`) | `+0.00%` |
| | W15 Sharp (`751.6300`) | `117p` (`p_max=967`, `+0.861`) | `117p` (`p_max=983`, `+0.908`) | `-8.44%` |
| | **W16 HighR6 (`750.8833`)** | `117p` (`p_max=967`, `+1.607`) | `117p` (`p_max=983`, `+1.655`) | **`-8.44%`** |
| **`k = 21`, `p_ge_401` (`p_min=401`)** | W12 Base (`756.8490`) | `112p` (`p_max=1151`, `+1.389`) | `112p` (`p_max=1153`, `+1.421`) | `+0.00%` |
| | W15 Sharp (`751.6300`) | `112p` (`p_max=1151`, `+6.608`) | `111p` (`p_max=1153`, `+0.010`) | `-0.20%` |
| | **W16 HighR6 (`750.8833`)** | **`111p` (`p_max=1129`, `+0.306`)** *(**-1 consec prime!**)* | `111p` (`p_max=1153`, `+0.390`) | **`-5.80%`** |

---

## 4. Verification Log

- **Python (`scripts/push_w16_k20_21_r6.py`):**
  - `python3 -m py_compile scripts/push_w16_k20_21_r6.py`: **PASS**.
  - `python3 scripts/push_w16_k20_21_r6.py --emit-lean --audit --pick-primes`: **PASS** (`100%` Stage-2 CLOSED across all stages S0..S7, `verify_log_bound_cert_sub: PASS` on all `6` Track `G` endpoints).
- **Lean 4 (`v4.37.0-rc1`, Pure-Kernel):**
  - `lake build LonelyRunner.Sieve.GenumCapsW16HighR6`: **PASS** (`18,388` jobs, **`0` errors**, **`0` warnings**).
  - Forbidden-token audit (`sorry|admit|native_decide|axiom` in code): **`0` hits**.
  - `#print axioms` audit:
    - `LonelyRunner.GenumCapsW16HighR6.genumCapsW16HighR6_checks`: **does not depend on any axioms**.
    - `LonelyRunner.GenumCapsW16HighR6.genumCapsW16HighR6_dominates`: **does not depend on any axioms**.
- **Hygiene:** `0` frozen files edited, `0` unowned files edited, `0` personal Windows usernames anywhere.
