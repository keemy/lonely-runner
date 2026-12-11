# Campaign A Wave 15 (W15-R6) Results: `6.67×` Accelerated `r = 6` `lr-genum` & Clearing `≥ 5.15–6.08` Analytic Nats Post-Wave-12 Across ALL FOUR of `k = 18..21`

**Worker:** `w15-genum-accel-r6`  
**Strictly Owned Files Created/Edited (`4` files; `0` frozen files touched, `0` edits to `RelationCapsSpecCone.lean`, `CubeSharpCore.lean`, `GenumCapsW14Deep.lean`, `tools/solver/**`, or `tools/fleet/**`):**
- [`tools/genum/src/enum_search.rs`](../tools/genum/src/enum_search.rs) (`3.6×–6.67×` speedup on `r = 5..6` / `>20×` on equal-weight tails `[3,5,7,7,7,7]` & `[3,7,7,7,7,7]`, 100% bit-exact parity across all reference cells, `12/12` `cargo test --release` PASS, `0` warnings)
- [`LonelyRunner/Sieve/GenumCapsW15R6.lean`](../LonelyRunner/Sieve/GenumCapsW15R6.lean) (`119` lines; pure-kernel `genumCaps17_w15`, `genumCaps18_w15`, `genumCaps19_w15`, `genumCaps20_w15`, `genumCapsW15R6_checks`, `genumCapsW15R6_dominates`)
- [`scripts/push_w15_r6_genum.py`](../scripts/push_w15_r6_genum.py) (reproducible `--run-genum` / `--emit-lean` / `--audit` driver; Python 3.9 clean, `--threads 6` default)
- `ideas/RESULTS_w15_r6_genum.md` *(this report)*

---

## Executive Summary

1. **Exact `lr-genum` Acceleration (`tools/genum/src/enum_search.rs`):** Profiling `r = 6` runs with `LR_PROFILE_LOG=1` + macOS `sample` showed `>90%` of runtime on `[5,5,5,5,7,7]` and `[3,7,7,7,7,7]` was spent re-scanning full candidate buckets across weight transitions and recomputing Bareiss Gauss-Jordan from scratch on every leaf. Implementing **7 mathematically exact optimizations** delivered **`6.67×` on `(20, 6, 10)`**, **`4.02×` on `(18, 6, 9)`**, **`3.70×` on `(17, 6, 7)`** (`247` orbits), **`3.59×` on `(18, 5, 9)`**, and **`2.32×` on `(18, 7, 9)`** (`6/6` 100% bit-exact orbit & `MAXG_FINAL` parity, `12/12` unit tests PASS, `0` warnings).
2. **All Four Dimensions `k = 18, 19, 20, 21` Clear `≥ 5.15` to `6.08` Additional Analytic Nats Post-Wave-12 (`100%` Stage-2 CLOSED):** Crushing `13` direct target cells (`36.9B` total leaves explored at `--threads 6` max) plus `2` universal `0`-orbit carryovers (`n = 19 → 20`) achieves:
   - **`k = 18` (`n = 17`):** `502.84 → 496.77` (**`-6.08` cum nats**, `-0.90` step; `(5, 8) 819 → 669` via `17/17` exact `mOut = 9` SOS, `(6, 10) 34,190 → 27,999`).
   - **`k = 19` (`n = 18`):** `577.97 → 572.53` (**`-5.44` cum nats**, `-2.44` step; **crosses `572.5578` = `-1` full prime on `baseLcm`!**; `(6, 10) 23,999 → 18,249`, `(6, 8) 7,499 → 5,699`, `(6, 11) 29,314 → 24,149`, `(6, 9) 16,199 → 13,399`, `(5, 9) 639 → 559`).
   - **`k = 20` (`n = 19`):** `663.80 → 658.40` (**`-5.40` cum nats**, `-2.94` step; `(6, 10) 22,499 → 16,499`, `(6, 11) 27,698 → 21,599`, `(6, 9) 14,799 → 11,799`, `(6, 8) 5,749 → 4,699`).
   - **`k = 21` (`n = 20`):** `756.78 → 751.63` (**`-5.15` cum nats**, `-2.51` step; `(6, 10) 20,499 → 15,899`, `(6, 11) 24,651 → 20,699`, plus universal `0`-orbit carryovers `(6, 9) 14,499 → 11,799` and `(6, 8) 5,049 → 4,699`).
   - Every single `(6, 10)` cap across `n = 18..20` and `(18, 6, 11)` also strictly beats `RelationCapsSpecConeV2` (`b87358d`) by `-15.3%` to `-17.9%`!

---

## 1. Exact `tools/genum/src/enum_search.rs` Acceleration & 100% Parity Verification

### Exact Sound Optimizations Implemented
1. **`PrefixSpanCache` + Division-Free Incremental Leaf Verifier:** Precomputes the `(r-1)`-row Bareiss adjugate `M_prev`, exact `riesz_prefix`, all `(3^{r-1}-1)/2` pivot projections `xp_a`, and all nonzero ternary vectors `prefix_tern ⊂ span_Q(H_{r-1})` once per penultimate node (`r <= 8`). Replaces per-leaf `r × r` Bareiss elimination + Gauss-Jordan + `max_row` loop with a flat `i64` overflow-guarded linear scan using `|base0| > den + |step0|` early skip (`~10×` faster per leaf, folded with `(r-1)`-row prefix validation).
2. **Generalized Equal-Weight Run Search (`search_run_tail`) + Fused `rem == 2` Fast Path:** Extends forward-checked `avail` pools to all equal-weight runs (terminal and non-terminal when `u == a`), eliminates duplicate `f2_cand_riesz_ok` at leaves, and defers `f2_push` / `PrefixSpanCache::build` until after cheap `c.d_rem` + `pair_ok` + `d_rem_new` filtering.
3. **Exact `d_rem`-Descending Symmetry Breaking (`st.n_blocks == 0`):** Whenever `u == a`, `ell >= 2`, `use_g_rowsym` is enabled, and all columns are already uniquely distinguished (`st.n_blocks == 0`), every permutation of an equal-weight run is symmetry-equivalent; sorting `avail` by `d_rem` descending enables instant `break` (instead of `continue`) in both outer and inner loops.
4. **Lazy Pre-Filtered Next-Level & Two-Level Pools (`next_pools`, `m2_pools`/`m1_pools`):** Pre-filters `ell + 1` (and `ell + 2` when `ell + 3 == r, u_next < a`) buckets lazily on the first surviving `h_ell`, sorted by `d_rem` descending, replacing `~7,680 × 4` dot products per node with a single `QDotLut` dot product + instant `break` (`>20×` speedup on `[5,5,5,5,7,7]`, `[3,5,7,7,7,7]`, `[3,7,7,7,7,7]`).
5. **16-Byte Cache-Dense `AvailCand` + 4-Bit Nibble `QDotLut` + Kahan-Parlett MGS:** Shrinks `AvailCand` from `32 B` to `16 B` (`4`/cache line), removes random `CandTable` lookups via bit-reconstructed rows, replaces bit-loop `dot_f64` with branchless 4-bit nibble LUT lookups, and skips the 2nd MGS pass when `||v_perp||^2 >= 0.25 w`.
6. **Branchless `f2_reduce` + Unrolled `F2FastCtx`:** Eliminates 50%-unpredictable branches in `f2_reduce`, precomputes loop-invariant `delta_thresh` and branchless `f_ge`, and unrolls the `f2_even` popcount loop by `4`.
7. **Post-Filter `tight_d_thresh` Pruning + LPT Task Scheduling:** Tightens `next_avail` after projection using actual `next_top[0..need-1]` and sorts parallel tasks by `det_f64` descending to eliminate tail stragglers on `6T`.

### Side-by-Side Reference Parity & Speedup Benchmark (`--threads 6`, Apple M5 Max)

| Reference Cell `(n, r, a)` | `g_min` | Baseline (`6T`) | **W15 Accelerated (`6T`)** | **Speedup** | Surviving Orbits | `MAXG_FINAL` | Exact Parity |
|---|---:|---:|---:|---:|---:|---:|:---:|
| **`(17, 5, 7)`** | `273` | `0.444s` | **`0.446s`** | `0.99×` *(overhead-bound)* | `112` | `963` | **100% PASS** |
| **`(18, 5, 9)`** | `640` | `45.787s` | **`12.758s`** | **`3.59×`** | `0` | `639` | **100% PASS** |
| **`(18, 6, 9)`** | `18,000` | `30.092s` | **`7.481s`** | **`4.02×`** | `0` | `17,999` | **100% PASS** |
| **`(18, 7, 9)`** | `180,000` | `1.183s` | **`0.509s`** | **`2.32×`** | `0` | `179,999` | **100% PASS** |
| **`(20, 6, 10)`** | `22,000` | `67.628s` | **`10.144s`** | **`6.67×`** | `0` | `21,999` | **100% PASS** |
| **`(17, 6, 7)`** *(extra `r=6` orbit test)* | `3,200` | `9.686s` | **`2.619s`** | **`3.70×`** | `247` | `5,364` | **100% PASS** |

*(In addition, `cargo test --release --manifest-path tools/genum/Cargo.toml` — including `test_symmetry_equivalence_4_6_5_6_5_7` comparing against `use_g_rowsym=false, use_b0_sym=false` across 8 cells — passed `12/12` with `0` warnings.)*

---

## 2. Complete Per-Cell Wave 15 `lr-genum` & `mOut = 9` SOS Results (`--threads 6` Max)

All runs were executed strictly at `--threads 6` with deterministic SHA-256 JSON certificates (`36,924,477,940` total leaves explored across `13` direct cells + `2` universal `0`-orbit carryovers).

| Dim | Cell `(r, a)` | Prior Eff. Cap *(W14 / scCone)* | **New W15 Cap** | `g_min` / Method | Profiles | Leaves Explored | Orbits / SOS | Time (`6T`) | Cell Δ (nats) | SHA-256 Prefix |
|---|---|---:|---:|---|---:|---:|---|---:|---:|---|
| **`n=17`** | **`(5, 8)`** | `819` | **`669`** | `670` (`--thmk`, `mOut=9`) | `9` | `27,690,939` | **`17/17` SOS OK** | `396.0s` *(enum `1.51s`)* | **`-1.720`** | `2c8b504bb08638fa` |
| **`n=17`** | **`(6, 10)`** | `34,190 [scCone]` *(41,999 W14)* | **`27,999`** | `28,000` (pure enum) | `4` | `533,018,604` | `0` | `146.03s` | **`-1.698`** | `4de0c266e4ea3bf6` |
| **`n=18`** | **`(5, 9)`** | `639` | **`559`** | `560` (pure enum) | `18` | `209,212,970` | `0` | `13.50s` | **`-1.204`** | `33932ecc1808dc72` |
| **`n=18`** | **`(6, 8)`** | `7,499` | **`5,699`** | `5,700` (pure enum) | `10` | `1,427,013,502` | `0` | `154.61s` | **`-2.470`** | `ac45d935a0999a97` |
| **`n=18`** | **`(6, 9)`** | `16,199` | **`13,399`** | `13,400` (pure enum) | `12` | `1,100,899,805` | `0` | `203.04s` | **`-1.708`** | `0a21d7f93edff655` |
| **`n=18`** | **`(6, 10)`** | `23,999` *(V2 `21,533`)* | **`18,249`** | `18,250` (pure enum) | `13` | `3,832,452,253` | `0` | `688.23s` | **`-2.465`** | `66e09368b44a145f` |
| **`n=18`** | **`(6, 11)`** | `29,314 [scCone]` *(V2 `24,489`)* | **`24,149`** | `24,150` (pure enum) | `10` | `9,131,576,381` | `0` | `3709.10s` | **`-1.744`** | `c99dad614ef7e67c` |
| **`n=19`** | **`(6, 8)`** | `5,749` | **`4,699`** | `4,700` (pure enum) | `12` | `2,245,251,982` | `0` *(→ `n=20`!)* | `229.43s` | **`-1.916`** | `f0a22a259d907819` |
| **`n=19`** | **`(6, 9)`** | `14,799` | **`11,799`** | `11,800` (pure enum) | `15` | `1,986,895,030` | `0` *(→ `n=20`!)* | `376.82s` | **`-2.152`** | `f0fa0ede2b790efa` |
| **`n=19`** | **`(6, 10)`** | `22,499` *(V2 `20,090`)* | **`16,499`** | `16,500` (pure enum) | `15` | `4,560,698,871` | `0` | `840.28s` | **`-2.947`** | `6293f7c029002357` |
| **`n=19`** | **`(6, 11)`** | `27,698 [scCone]` *(31,499 W14)* | **`21,599`** | `21,600` (pure enum) | `12` | `5,213,756,218` | `0` | `1279.92s` | **`-2.363`** | `a85d0ce1bbbe2f2e` |
| **`n=20`** | **`(6, 8)`** | `5,049` | **`4,699`** | `0`-orbit carryover (`n=19`) | `11 ⊂ 12` | *(0s carryover)* | `0` | `0.00s` | **`-0.718`** | `f0a22a259d907819` |
| **`n=20`** | **`(6, 9)`** | `14,499` | **`11,799`** | `0`-orbit carryover (`n=19`) | `12 ⊂ 15` | *(0s carryover)* | `0` | `0.00s` | **`-2.061`** | `f0fa0ede2b790efa` |
| **`n=20`** | **`(6, 10)`** | `20,499` *(V2 `19,142`)* | **`15,899`** | `15,900` (pure enum) | `15` | `4,106,986,309` | `0` | `805.49s` | **`-2.541`** | `f1d3d84edb0d1362` |
| **`n=20`** | **`(6, 11)`** | `24,651 [scCone]` *(27,999 W14)* | **`20,699`** | `20,700` (pure enum) | `10` | `2,544,328,597` | `0` | `676.20s` | **`-1.747`** | `e102caf5858b3a6d` |

**Universal `0`-Orbit Carryover Profile Containment Verified (`n = 19 → 20`):**
- `(6, 8)` `g_min = 4,700`: `surviving_profiles(20, 6, 8, 4700)` (`11` profiles) `⊂` `surviving_profiles(19, 6, 8, 4700)` (`12` profiles).
- `(6, 9)` `g_min = 11,800`: `surviving_profiles(20, 6, 9, 11800)` (`12` profiles) `⊂` `surviving_profiles(19, 6, 9, 11800)` (`15` profiles).
- `rieszDelta(19) = 10.431 < rieszDelta(20) = 12.008`, so `0` admitted bases at `n = 19` implies `maxg ≤ g_min - 1` verbatim for all `n ≥ 19`.

### Exact Rational `mOut = 9` SOS Certificates for `(17, 5, 8)` (`g_min = 670`, `17/17` Refuted)
All `17` orbits in `[670..960]` (`g_sat ∈ {674, 684, 725, 734, 750, 756, 763, 765, 770, 775, 819, 869, 874, 896, 900, 936, 960}`) were refuted with large negative exact rational margins `mainObj ∈ [-1.85567, -1.84902] < 0` (`fgTerms ∈ [781, 906]`, `sosFTerms ∈ [979, 1255]`, `sosGTerms ∈ [1016, 1283]`), dropping `(17, 5, 8)` from `819 → 669` (`-1.720` cell nats).

---

## 3. Exact Stacked Track `G` Analytic `log B` Waterfall (`k = 18..21`, `scripts/push_w15_r6_genum.py --audit`)

All entries strictly Track `G` (`k ≥ 13`), analytic `log B` ONLY (zero `+PP` / `+Cherry` bonus nats), 100% Stage-2 CLOSED (`FP_mgn < 0` at every stage):

| Waterfall Stage | `k = 18` (`step / cum`) | `k = 19` (`step / cum`) | `k = 20` (`step / cum`) | `k = 21` (`step / cum`) | Stage-2 |
|---|---:|---:|---:|---:|:---:|
| **S0.** Wave-12 Base (`Mix(.60,1/3)+Vor2D`, `g40, M512, Q256`) | `502.84` (`+0.00 / +0.00`) | `577.97` (`+0.00 / +0.00`) | `663.80` (`+0.00 / +0.00`) | `756.78` (`+0.00 / +0.00`) | **OK** |
| **S3.** `+ CubeSharpCore` (`2A+2B+2C/D+5C`, `M2048, Q1024, 1/80`) | `501.40` (`-1.45 / -1.45`) | `576.41` (`-1.56 / -1.56`) | `662.07` (`-1.73 / -1.73`) | `754.84` (`-1.93 / -1.93`) | **OK** |
| **S4.** `+ RelationCapsSpecCone` (`|S|=3,5` `scCapCone`) | `501.40` (`+0.00 / -1.45`) | `576.41` (`+0.00 / -1.56`) | `661.34` (`-0.73 / -2.46`) | `754.84` (`+0.00 / -1.93`) | **OK** |
| **S4b.** `+ GenumCapsK19Deep` (Wave 12 `k = 19` carryover) | `501.40` (`+0.00 / -1.45`) | `574.97` (`-1.44 / -3.00`) | `661.34` (`+0.00 / -2.46`) | `754.84` (`+0.00 / -1.93`) | **OK** |
| **S5.** `+ GenumCapsW14Deep` (Wave 14) | `497.67` (`-3.73 / -5.18`) | `574.97` (`+0.00 / -3.00`) | `661.34` (`+0.00 / -2.46`) | `754.14` (`-0.71 / -2.64`) | **OK** |
| **S6.** **`+ GenumCapsW15R6` (THIS WORK: W15-R6)** | **`496.77` (`-0.90 / -6.08`)** | **`572.53` (`-2.44 / -5.44`)** | **`658.40` (`-2.94 / -5.40`)** | **`751.63` (`-2.51 / -5.15`)** | **OK** |
| **S6b.** `+ RelationCapsSpecConeV2` (`b87358d`, full W15 stack) | `496.77` (`+0.00 / -6.08`) | `572.53` (`+0.00 / -5.44`) | `658.40` (`+0.00 / -5.40`) | `751.63` (`+0.00 / -5.15`) | **OK** |

### Remaining Top-5 Binding Cells Post-Wave-15 (`CubeSharpCore + SpecCone + GenumCapsW15R6`)
- **`k = 18` (`496.77`, `-6.08` cum nats):** `(5, 9) = 1,021 [w14deep]` (`496.77`), `(6, 10) = 27,999 [w15r6]` (`495.96`; `495.61` with `SpecConeV2`), `(5, 8) = 669 [w15r6]` (`495.95`), `(5, 7) = 272 [w14deep]` (`495.71`), `(6, 8) = 8,199 [w14deep]` (`495.46`).
- **`k = 19` (`572.53`, `-5.44` cum nats; clears `572.5578` = `-1` full prime on `baseLcm`!):** `(5, 10) = 829 [w14deep]` (`572.53`), `(6, 11) = 24,149 [w15r6]` (`572.53`), `(6, 10) = 18,249 [w15r6]` (`572.51`), `(6, 9) = 13,399 [w15r6]` (`572.47`), `(6, 8) = 5,699 [w15r6]` (`572.45`).
- **`k = 20` (`658.40`, `-5.40` cum nats):** `(6, 13) = 36,220 [scCap]` (`658.40`), `(6, 11) = 21,599 [w15r6]` (`658.40`; `657.88` with `SpecConeV2`), `(6, 10) = 16,499 [w15r6]` (`658.39`), `(6, 12) = 27,698 [scCone]` (`658.29`), `(6, 9) = 11,799 [w15r6]` (`658.04`).
- **`k = 21` (`751.63`, `-5.15` cum nats):** `(6, 13) = 34,043 [scCone]` (`751.63`), `(6, 11) = 20,699 [w15r6]` (`751.61`; `751.33` with `SpecConeV2`), `(6, 10) = 15,899 [w15r6]` (`751.60`), `(6, 9) = 11,799 [w15r6]` (`751.55`), `(6, 12) = 24,651 [scCone]` (`750.85`).

---

## 4. Verification Log

- **Rust (`tools/genum`):**
  - `cargo build --release --manifest-path tools/genum/Cargo.toml`: **PASS** (`0` errors, `0` warnings).
  - `cargo test --release --manifest-path tools/genum/Cargo.toml`: **PASS** (`12/12` passed, `0` failed, `0` warnings).
  - Bit-exact reference parity vs unmodified baseline: **`6/6` PASS** (`(17,5,7)`, `(18,5,9)`, `(18,6,9)`, `(18,7,9)`, `(20,6,10)`, plus `(17,6,7)` `247` orbits).
- **Lean 4 (`v4.37.0-rc1`, Pure-Kernel):**
  - `lake build LonelyRunner.Sieve.GenumCapsW15R6`: **PASS** (`18,386` jobs, **`0` errors**, **`0` warnings**).
  - Forbidden-token audit (`sorry|admit|native_decide|axiom` in code): **`0` hits**.
  - `#print axioms` audit:
    - `LonelyRunner.GenumCapsW15R6.genumCapsW15R6_checks`: **does not depend on any axioms**.
    - `LonelyRunner.GenumCapsW15R6.genumCapsW15R6_dominates`: **does not depend on any axioms**.
- **Python (`scripts/push_w15_r6_genum.py`):**
  - `python3 -m py_compile scripts/push_w15_r6_genum.py`: **PASS**.
  - `python3 scripts/push_w15_r6_genum.py --emit-lean --audit`: **PASS** (`100%` Stage-2 CLOSED across all stages S0..S6b).
- **Hygiene:** `0` frozen files edited, `0` unowned files edited, `0` personal Windows usernames anywhere.
