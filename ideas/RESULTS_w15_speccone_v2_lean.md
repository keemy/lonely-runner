# Campaign A Wave 15 Formalization: Zero-Enumeration Spectral-Cone v2 (`V3`) in Pure-Kernel Lean 4

**Worker:** `w15-speccone-v2-lean`  
**Owned Files:**
- `LonelyRunner/Sieve/RelationCapsSpecConeV2.lean` (`13,559` lines, Lean `v4.37.0-rc1` `module` + `public import` + `@[expose] public section`)
- `scripts/emit_spec_cone_v2.py` (Python 3.9+ clean deterministic rational `V3` certificate emitter & auditor)
- `ideas/RESULTS_w15_speccone_v2_lean.md`

**Status:** **COMPLETE & KERNEL-VERIFIED** (`lake build LonelyRunner.Sieve.RelationCapsSpecConeV2` PASS — `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]` / empty axioms).

---

## 1. Executive Summary & Headline Verified Targets

We formalized the complete zero-enumeration **Spectral-Cone v2 (`V3`)** algebraic `scCap` breakthrough from `ideas/RESULTS_w15_speccone_v2_probe.md` in pure-kernel Lean 4, exporting kernel-verified `scCapConeV2_17`..`scCapConeV2_20` tables (`n = 17..20`, `k = 18..21`, `r = 4..11`, `a = r+1..n`), universal dominance (`scCapConeV2_dominates_scCapCone`), and drop-in soundness theorems `rankR_det_le_scCapConeV2_17`..`rankR_det_le_scCapConeV2_20` (matching the exact signature of `rankR_det_le_scCapCone17`..`20` in `LonelyRunner.Sieve.RelationCapsSpecCone`).

### All 9 Headline Wave 15 Targets Verified In-Kernel (`scCapConeV2_headline_targets`, empty axioms)

| Dimension | Cell `(r, a)` | `scCapCone` (`V0`) | Post-W14 Best | **`scCapConeV2` (`V3`, Lean Kernel)** | Target Bar | Δ vs `V0` | Δ vs Post-W14 |
|:---|:---:|---:|---:|---:|---:|---:|---:|
| **`k = 18` (`n = 17`)** | `(6, 10)` | `34,190` | `34,190` | **`26,874`** | `≤ 26,874` | `-21.4%` | **`-21.4%`** |
| **`k = 18` (`n = 17`)** | `(7, 9)` | `263,818` | `215,000` | **`195,497`** | `≤ 195,497` | `-25.9%` | **`-9.1%`** |
| **`k = 19` (`n = 18`)** | `(6, 10)` | `29,314` | `23,999` | **`21,533`** | `≤ 21,533` | `-26.5%` | **`-10.3%`** |
| **`k = 19` (`n = 18`)** | `(6, 11)` | `29,314` | `29,314` | **`24,489`** | `≤ 24,489` | `-16.5%` | **`-16.5%`** |
| **`k = 20` (`n = 19`)** | `(6, 10)` | `27,278` | `22,499` | **`20,090`** | `≤ 20,090` | `-26.4%` | **`-10.7%`** |
| **`k = 20` (`n = 19`)** | `(6, 11)` | `27,698` | `27,698` | **`20,443`** | `≤ 20,443` | `-26.2%` | **`-26.2%`** |
| **`k = 21` (`n = 20`)** | `(6, 10)` | `24,651` | `20,499` | **`19,142`** | `≤ 19,142` | `-22.3%` | **`-6.6%`** |
| **`k = 21` (`n = 20`)** | `(6, 11)` | `24,651` | `24,651` | **`20,123`** | `≤ 20,123` | `-18.4%` | **`-18.4%`** |
| **`k = 21` (`n = 20`)** | `(7, 9)` | `172,659` | `149,999` | **`133,948`** | `≤ 133,948` | `-22.4%` | **`-10.7%`** |

### Track `G` Analytic `log B` Impact (`k = 18..21`, 100% Stage-2 CLOSED)
Stacked onto the post-Wave-14 Track `G` baseline (`CubeSharpCore + RelationCapsSpecCone + GenumCapsK19Deep + GenumCapsW14Deep`, `M = 2048, Q = 1024, 1/80`; exact cell caps match `ideas/RESULTS_w15_speccone_v2_probe.md` `44 / 44` bit-for-bit):

| Dimension | Post-W14 `S5` Peak (`log B`) | **`+ SpecConeV2 (V3)` Peak** | Immediate Δ nats | Stage-2 `FP_mgn` | Strategic Effect |
|:---|---:|---:|---:|:---:|:---|
| **`k = 18` (`n = 17`)** | `497.6692` `(5, 8)` | `497.6692` `(5, 8)` | `+0.0000` | `-5.006` (CLOSED) | Clears `#2` binder `(6, 10)` (`497.66 → 495.61`, `-2.05` cell nats), unlocking `2.0+` nats of pure `r = 5` runway |
| **`k = 19` (`n = 18`)** | `574.9728` `(6, 10)` | **`574.9178`** `(6, 8)` | **`-0.0550`** | `-6.742` (CLOSED) | Clears BOTH `(6, 10)` (`574.97 → 574.00`) and `(6, 11)` (`574.27 → 572.65`), leaving only `(6, 8..9)` above `574.00` |
| **`k = 20` (`n = 19`)** | `661.3377` `(6, 10)` | **`660.2619`** `(6, 10)` | **`-1.0759`** | `-4.582` (CLOSED) | Immediate **`-1.08` nats** peak reduction; drops `(6, 11)` by `-2.89` cell nats (`660.76 → 657.87`) |
| **`k = 21` (`n = 20`)** | `754.1367` `(6, 10)` | **`753.6136`** `(6, 9)` | **`-0.5231`** | `-2.915` (CLOSED) | Immediate **`-0.52` nats** peak reduction; drops `(6, 10)` below `(6, 9)` (`754.14 → 753.45`) and `(6, 11)` by `-2.03` cell nats |
| **Sum `k = 18..21`** | — | — | **`-1.6539`** | All CLOSED | **Zero enumeration**; `44 / 44` cells strictly tightened over `scCapCone`, `34 / 44` strictly beat full W14 stack |

---

## 2. Lean 4 Formalization Architecture (`LonelyRunner/Sieve/RelationCapsSpecConeV2.lean`)

The module is a clean additive extension importing `LonelyRunner.Sieve.RelationCapsSpecCone` (leaving all upstream and frozen files untouched), organized into 9 sections:

1. **§1. Rank-2 Spectral-Cone Decomposition (`spectral_cone_rank2_ineq`):**
   Uses `Matrix.IsHermitian.spectral_theorem` on normalized Gram matrices `M = D^{-1/2} G D^{-1/2} ≻ 0` (`M_{ii} = 1`, `tr(M) = j ≥ 3`) to extract sorted eigenvalues `0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ μ_m` and orthonormal eigenvectors `u₁, u₂` satisfying both Rank-1 (`λ₂ ‖y‖² - yᵀ M y ≤ (λ₂ - λ₁) (u₁ · y)²`) and Rank-2 (`λ₃ ‖y‖² - yᵀ M y ≤ (λ₃ - λ₁) ((u₁ · y)² + (u₂ · y)²)`) cone inequalities.
2. **§2. Exact 2-Multiplier Weighted AM-GM Duals (`infeasLow_sound`, `infeasHigh_sound`, `q1Dual_sound`, `q2Dual_sound`):**
   Pure-`ℕ` polynomial verifiers (`checkInfeasLow`, `checkInfeasHigh`, `checkQ1Dual`, `checkQ2Dual`) over arbitrary `λ₂` partition intervals `[lo/1000, hi/1000]` with zero `Nat.sqrt` and zero duality gap, proved via `Real.geom_mean_le_arith_mean_weighted`.
3. **§3. Heterogeneous Cauchy–Schwarz & Joint Rank-1 Pairwise Exclusivity (`card_het_cone_le`, `r1_pair_incompat`):**
   - `card_het_cone_le`: Universal `D^{1/2}` heterogeneous bound `|S| ≤ 2 ⌊(Σ - M_off) / (q₁ - M_off)⌋` covering all `|S| ≥ 2` signature orbits (including non-unit `|S| = 2, 4` and `|S| = 7`).
   - `r1_pair_incompat`: Polynomial-only spherical-triangle incompatibility proving two antipodal pairs `(y₁, y₂)` with `|y₁ · y₂| ≤ M₁₂` cannot simultaneously satisfy `(u₁ · y₁)² ≥ q₁,a` and `(u₁ · y₂)² ≥ q₁,b`.
4. **§4. Exact `P_r² = P_r` Block-Bessel Projection & Global Centered Spectral-Frobenius (`sum_B_quad_fluct_sq_le`, `card_global_sf_le`):**
   - Exact sign-flip orbit orthogonality of all off-diagonal columns `u_{(i,k)}` (`i < k`) and within-group centered diagonal fluctuations, yielding closed-form Markov & Block-Bessel cardinality caps (`markovCap`, `bbCapFromMuV`) for arbitrary symmetric `P_r` (`r ∈ {1, 2}`).
   - Global centered Spectral-Frobenius cap (`globalSfCap_sound`), support-existence filters (`existZeroK2ExactR_sound`, `existZeroK3_sound`), `K = 3` simplex mean max (`simplexMeanMaxK3_sound`), and `K = 3` edge-LP dual (`k3EdgeLpDualInt_sound`).
5. **§5–§7. Pure-`ℕ` `V3` Certificate Verifier & Full Soundness (`checkV3Cert`, `checkV3Cert_sound`):**
   - Complete sign-symmetric signature orbit enumerator (`enumSigs` + `enumSigs_spec`), reusing `coneWt3Cap` (`wt3TableCap_sound`) on unit weight-3 orbits and dispatching coupled `(P₁ ≤ P₂)` sub-box enclosures (`K = 1, 2, 3`, `bucketCapExactK1/K2/K3_sound`) plus pairwise R1-exclusivity independent-set covers (`r1BucketsIncompat_sound`, `checkLeafCap_sound`) across `λ₂`-slice partitions (`checkL2Slice_sound`, `checkSliceList_sound`).
6. **§8. Profile-Level `V3` Verifier, Ultra-to-Spec & Soundness (`checkProfileSCConeV2Ultra`, `checkProfileSCConeV2_of_ultra`, `rankR_profile_det_le_of_checkConeV2`):**
   - Extends `RelationCapsSpecCone`'s lazy Abel DFS to accept per-profile `V3` certificates while preserving full compatibility with `V0` (`wCerts = []`), bridging `normGram_posDef_det_quad` + `fischerSupportOk_sound` + `checkV3Cert_sound` directly to `r6AbelSum_le_riesz`.
7. **§9. Kernel-Verified Tables, Dominance & Drop-In Soundness (`scCapConeV2_{17..20}`, `scCapConeV2_dominates_scCapCone`, `scCapConeV2_headline_targets`, `rankR_det_le_scCapConeV2_{17..20}`):**
   - All `44` tightened `(n, r, a)` cells verified directly by `decide +kernel` (`scCapConeV2_{n}_{r}_{a}_ok`), with all non-tightened cells dispatched cleanly to `rankR_det_le_scCapCone{17..20}` via in-kernel table equality (`scCapConeV2_{17..20}_eq_other_bool`).

---

## 3. Complete Kernel-Verified 44-Cell Cap Reduction Table (`n = 17..20`, `k = 18..21`)

All `44 / 44` cells below match `ideas/RESULTS_w15_speccone_v2_probe.md` bit-for-bit and are individually kernel-certified in `LonelyRunner/Sieve/RelationCapsSpecConeV2.lean` via `decide +kernel`:

| Cell `(n, r, a)` | `scCapCone` (`V0`) | `scCapConeV2` (`V3`) | Δ vs `V0` | Lean Certificate Theorem |
|:---|---:|---:|---:|:---|
| `(17, 6, 8)` | `13,719` | **`12,374`** | `-9.8%` | `scCapConeV2_17_6_8_ok` |
| `(17, 6, 9)` | `29,314` | **`21,722`** | `-25.9%` | `scCapConeV2_17_6_9_ok` |
| **`(17, 6, 10)`** | `34,190` | **`26,874`** | **`-21.4%`** | `scCapConeV2_17_6_10_ok` |
| `(17, 6, 11)` | `34,190` | **`26,874`** | `-21.4%` | `scCapConeV2_17_6_11_ok` |
| `(17, 6, 12)` | `34,190` | **`28,769`** | `-15.9%` | `scCapConeV2_17_6_12_ok` |
| `(17, 6, 13)` | `34,190` | **`33,167`** | `-3.0%` | `scCapConeV2_17_6_13_ok` |
| **`(17, 7, 9)`** | `263,818` | **`195,497`** | **`-25.9%`** | `scCapConeV2_17_7_9_ok` |
| `(17, 7, 10)` | `371,829` | **`301,274`** | `-19.0%` | `scCapConeV2_17_7_10_ok` |
| `(17, 7, 11)` | `454,458` | **`339,857`** | `-25.2%` | `scCapConeV2_17_7_11_ok` |
| `(17, 8, 10)` | `3,346,461` | **`2,711,458`** | `-19.0%` | `scCapConeV2_17_8_10_ok` |
| `(17, 8, 11)` | `4,141,522` | **`3,762,808`** | `-9.1%` | `scCapConeV2_17_8_11_ok` |
| `(18, 6, 8)` | `12,963` | **`11,800`** | `-9.0%` | `scCapConeV2_18_6_8_ok` |
| `(18, 6, 9)` | `25,408` | **`19,294`** | `-24.1%` | `scCapConeV2_18_6_9_ok` |
| **`(18, 6, 10)`** | `29,314` | **`21,533`** | **`-26.5%`** | `scCapConeV2_18_6_10_ok` |
| **`(18, 6, 11)`** | `29,314` | **`24,489`** | **`-16.5%`** | `scCapConeV2_18_6_11_ok` |
| `(18, 6, 12)` | `29,314` | **`24,489`** | `-16.5%` | `scCapConeV2_18_6_12_ok` |
| `(18, 6, 13)` | `32,734` | **`27,136`** | `-17.1%` | `scCapConeV2_18_6_13_ok` |
| `(18, 7, 9)` | `228,667` | **`167,316`** | `-26.8%` | `scCapConeV2_18_7_9_ok` |
| `(18, 7, 10)` | `307,707` | **`274,480`** | `-10.8%` | `scCapConeV2_18_7_10_ok` |
| `(18, 7, 11)` | `376,087` | **`302,583`** | `-19.5%` | `scCapConeV2_18_7_11_ok` |
| `(18, 8, 10)` | `2,769,363` | **`2,470,313`** | `-10.8%` | `scCapConeV2_18_8_10_ok` |
| `(18, 8, 11)` | `4,090,221` | **`3,328,411`** | `-18.6%` | `scCapConeV2_18_8_11_ok` |
| `(19, 6, 8)` | `11,726` | **`11,365`** | `-3.1%` | `scCapConeV2_19_6_8_ok` |
| `(19, 6, 9)` | `22,662` | **`18,101`** | `-20.1%` | `scCapConeV2_19_6_9_ok` |
| **`(19, 6, 10)`** | `27,278` | **`20,090`** | **`-26.4%`** | `scCapConeV2_19_6_10_ok` |
| **`(19, 6, 11)`** | `27,698` | **`20,443`** | **`-26.2%`** | `scCapConeV2_19_6_11_ok` |
| `(19, 6, 12)` | `27,698` | **`22,869`** | `-17.4%` | `scCapConeV2_19_6_12_ok` |
| `(19, 6, 13)` | `27,880` | **`27,027`** | `-3.1%` | `scCapConeV2_19_6_13_ok` |
| `(19, 7, 9)` | `194,206` | **`162,901`** | `-16.1%` | `scCapConeV2_19_7_9_ok` |
| `(19, 7, 10)` | `298,371` | **`252,717`** | `-15.3%` | `scCapConeV2_19_7_10_ok` |
| `(19, 7, 11)` | `371,829` | **`280,967`** | `-24.4%` | `scCapConeV2_19_7_11_ok` |
| `(19, 8, 10)` | `2,685,397` | **`2,343,132`** | `-12.7%` | `scCapConeV2_19_8_10_ok` |
| `(19, 8, 11)` | `4,090,119` | **`3,186,636`** | `-22.1%` | `scCapConeV2_19_8_11_ok` |
| `(20, 6, 8)` | `10,465` | **`9,261`** | `-11.5%` | `scCapConeV2_20_6_8_ok` |
| `(20, 6, 9)` | `19,302` | **`16,465`** | `-14.7%` | `scCapConeV2_20_6_9_ok` |
| **`(20, 6, 10)`** | `24,651` | **`19,142`** | **`-22.3%`** | `scCapConeV2_20_6_10_ok` |
| **`(20, 6, 11)`** | `24,651` | **`20,123`** | **`-18.4%`** | `scCapConeV2_20_6_11_ok` |
| `(20, 6, 12)` | `24,651` | **`20,123`** | `-18.4%` | `scCapConeV2_20_6_12_ok` |
| `(20, 6, 13)` | `24,651` | **`22,113`** | `-10.3%` | `scCapConeV2_20_6_13_ok` |
| **`(20, 7, 9)`** | `172,659` | **`133,948`** | **`-22.4%`** | `scCapConeV2_20_7_9_ok` |
| `(20, 7, 10)` | `298,371` | **`240,151`** | `-19.5%` | `scCapConeV2_20_7_10_ok` |
| `(20, 7, 11)` | `371,829` | **`270,906`** | `-27.1%` | `scCapConeV2_20_7_11_ok` |
| `(20, 8, 10)` | `2,685,333` | **`2,161,357`** | `-19.5%` | `scCapConeV2_20_8_10_ok` |
| `(20, 8, 11)` | `4,090,119` | **`3,019,395`** | `-26.2%` | `scCapConeV2_20_8_11_ok` |

---

## 4. Deterministic Emitter & Verification Audit

### 4.1 Deterministic Certificate Emitter (`scripts/emit_spec_cone_v2.py`)
- **`python3 -m py_compile scripts/emit_spec_cone_v2.py`:** **PASS** (Python 3.9+ clean, zero external non-stdlib dependencies).
- **`python3 scripts/emit_spec_cone_v2.py --audit`:** **PASS (`44 / 44` cells certified in `15.2s`)**:
  - Total certified profiles: `191`
  - Total certified `w`-level `V3` certificates: `194`
  - Total `λ₂`-partition slices: `512`
  - Total `(P₁, P₂)` sub-box leaves: `818`
  - Exact Python-side integer mirror of Lean's `checkV3Cert` passes `194 / 194` before Lean emission.

### 4.2 Lean 4 Build & `#print axioms` Audit
- **`lake build LonelyRunner.Sieve.RelationCapsSpecConeV2`:** **PASS (`Build completed successfully (18354 jobs)`, `1m50s`, `0` errors, `0` warnings)**.
- **Static Hygiene:** `0` occurrences of `sorry`, `native_decide`, `admit`, or custom `axiom` in `LonelyRunner/Sieve/RelationCapsSpecConeV2.lean`.
- **`#print axioms` Audit (via `lake env lean`):**

| Theorem | Axioms |
|:---|:---|
| `spectral_cone_rank2_ineq` | `[propext, Classical.choice, Quot.sound]` |
| `infeasLow_sound` | `[propext, Classical.choice, Quot.sound]` |
| `infeasHigh_sound` | `[propext, Classical.choice, Quot.sound]` |
| `q1Dual_sound` | `[propext, Classical.choice, Quot.sound]` |
| `q2Dual_sound` | `[propext, Classical.choice, Quot.sound]` |
| `card_het_cone_le` | `[propext, Classical.choice, Quot.sound]` |
| `r1_pair_incompat` | `[propext, Classical.choice, Quot.sound]` |
| `sum_B_quad_fluct_sq_le` | `[propext, Classical.choice, Quot.sound]` |
| `card_global_sf_le` | `[propext, Classical.choice, Quot.sound]` |
| `checkV3Cert_sound` | `[propext, Classical.choice, Quot.sound]` |
| `checkProfileSCConeV2_of_ultra` | `[propext, Classical.choice, Quot.sound]` |
| `rankR_profile_det_le_of_checkConeV2` | `[propext, Classical.choice, Quot.sound]` |
| `scCapConeV2_dominates_scCapCone` | `[propext, Classical.choice, Quot.sound]` |
| `scCapConeV2_headline_targets` | *none (`does not depend on any axioms`)* |
| `rankR_det_le_scCapConeV2_17` | `[propext, Classical.choice, Quot.sound]` |
| `rankR_det_le_scCapConeV2_18` | `[propext, Classical.choice, Quot.sound]` |
| `rankR_det_le_scCapConeV2_19` | `[propext, Classical.choice, Quot.sound]` |
| `rankR_det_le_scCapConeV2_20` | `[propext, Classical.choice, Quot.sound]` |
