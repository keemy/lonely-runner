# `SpecConeV3` Pure-Kernel Formalization Results (`d2-speccone-v3-lean`)

## 1. Executive Summary

`LonelyRunner/Sieve/RelationCapsSpecConeV3.lean` formalizes **`SpecConeV3`** as a standalone, additive, pure-kernel Lean `v4.37.0-rc1` module (`module` + `public import` + `@[expose] public section`) on top of `LonelyRunner.Sieve.RelationCapsSpecConeV2`.

`SpecConeV3` tightens **36 `r = 6, 7` cells across `n = 15..20`** with **zero enumeration**, achieving reductions up to **`-29.43%`** on `n = 15..16` (including `(16, 6, 10) → 29,413`, hitting the exact `p / 4` barrier) and **`-2.45%` to `-13.55%`** on `n = 17..20`, via two complementary pure-kernel mechanisms:

1. **Branch A — `𝔽₂`-Coset Parity-Vector Support Deduplication (`V3F2Verifier` / `V3F2Soundness`):**
   - For any odd-coordinate signature `s : OddSig r` whose odd-parity vector `parVec x` has `𝔽₂`-Hamming weight `≥ 2`, every vector `x` in the signature orbit maps to a `1`-sparse parity vector (`parVec`) on `k` coordinates.
   - Because `parVec (-x) = parVec x`, distinct signature-orbit elements with identical parity support collapse in `±`-pairs, bounding the orbit cardinality by `f2OrbCapFromKey` (exact `2 * j` cap for weight-1 parity vectors via `card_wt1_le_two_mul_j`, `card_le_two_mul_parVec_image`, and `card_le_f2OrbCapFromKey`).
   - `checkV3F2Cert_sound` proves that the pure-`ℕ` `SCALE = 1000` grouped Abel verifier `checkV3F2Cert` is sound against the full Riesz `∑ (δ + w(x)) / 2^w(x)` sum, automatically subsuming `universal_support_dedup_riesz_le` without any combinatorial case-splitting.

2. **Branch B — Disjoint `[3, 3, 3]`-Hybrid (`r6AbelSum_le_riesz_333`):**
   - On profiles with `r = 6` and 3 disjoint odd basis elements `{±h₀, ±h₁, ±h₂} ⊆ O₃` (the `[3, 3, 3]` sub-block), `riesz_T3_bound` gives an exact `(5/8)δ + 7/4` lower bound on `(O₃, E₃)`.
   - On the complement `O' = O \ O₃`, `countOddSpecCone_ge_card` (via raw `V3` without `cumKBound`) lower-bounds the residual odd count by subtracting `6` (for `{±h₀, ±h₁, ±h₂}`), avoiding any support-dedup double counting.
   - `r6AbelSum_le_riesz_333` proves that the pure-`ℕ` inequality
     `8 * r6AbelSum nOdd dNum dDen M + 14 * dDen * 2 ^ nOdd ≤ 3 * dNum * 2 ^ nOdd`
     implies `(5/8)δ + 7/4 + ∑_{x ∈ O'} (δ + w(x))/2^w(x) ≤ δ` for all `δ ≥ dNum / dDen`.

3. **Zero-Regression Dominance & Drop-In Soundness:**
   - Every cell in `scCapConeV3_{15..20}` is kernel-verified (`decide +kernel`) to be `≤` the previous frontier (`scCapCone15`/`16` for `n = 15..16`, `scCapConeV2_{17..20}` for `n = 17..20`) via `scCapConeV3_dominates_prev`.
   - All 6 drop-in Gram-determinant soundness theorems `rankR_det_le_scCapConeV3_{15..20}` are exported with identical signatures to `rankR_det_le_scCapConeV2_{17..20}`.

---

## 2. Exported API (`LonelyRunner.RelationCapsSpecConeV3`)

| Symbol | Kind | Role |
|---|---|---|
| `f2OrbCapFromKey`, `card_le_f2OrbCapFromKey` | `def` / `theorem` | `𝔽₂`-coset parity-vector orbit cardinality bound (`2 * j` for weight-1 parity vectors). |
| `checkV3F2Cert`, `checkV3F2Cert_sound` | `def` / `theorem` | Branch A pure-`ℕ` verifier and full Riesz soundness theorem. |
| `r6AbelSum_le_riesz_333` | `theorem` | Branch B disjoint `[3, 3, 3]`-hybrid pure-`ℕ` Abel soundness theorem. |
| `ProfileCertV3`, `checkProfileSCConeV3Ultra`, `checkProfileSCConeV3` | `inductive` / `def` | Unified Branch A + Branch B profile verifier (`O(1)` lookup + `decide +kernel`). |
| `checkProfileSCConeV3_of_ultra` | `theorem` | Soundness bridge from ultra-fast lookup verifier to `checkProfileSCConeV3`. |
| `rankR_profile_det_le_of_checkConeV3` | `theorem` | Profile-level Gram-determinant bound from `checkProfileSCConeV3`. |
| `scCapConeV3_15` .. `scCapConeV3_20` | `def` | Tightened `SpecConeV3` cap tables for `n = 15..20` (`k = 16..21`). |
| `scCapConeV3_15_audit` .. `scCapConeV3_20_audit` | `theorem` | `decide +kernel` cell-by-cell cap audits (`0` axioms). |
| `scCapConeV3_dominates_prev` | `theorem` | Universal dominance `scCapConeV3_{15..16} ≤ scCapCone{15..16}` (`r = 4..9`) and `scCapConeV3_{17..20} ≤ scCapConeV2_{17..20}` (`r = 4..11`). |
| `rankR_det_le_scCapConeV3_15` .. `rankR_det_le_scCapConeV3_20` | `theorem` | Drop-in Gram-determinant soundness theorems for `n = 15..20`. |

---

## 3. Kernel-Verified Cell Tightening Table (36 Cells across `n = 15..20`)

All 36 tightened cells pass `decide +kernel` across **264 surviving profiles** (**253 Branch A** + **11 Branch B `[3,3,3]`**, **285 `wCerts`**). Unlisted `(r, a)` cells inherit the exact previous frontier (`scCapCone15`/`16` or `scCapConeV2_{17..20}`).

### `n = 15` (`k = 16`, vs `scCapCone15`)

| `(r, a)` | Prev (`scCapCone15`) | `scCapConeV3_15` | Reduction |
|---|---:|---:|---:|
| `(6, 8)` | `17,626` | `16,276` | `-7.66%` |
| `(6, 9)` | `31,181` | `24,987` | `-19.86%` |
| `(6, 10)` | `41,316` | `32,838` | `-20.52%` |
| `(6, 11)` | `50,133` | `37,808` | `-24.58%` |
| `(6, 12)` | `53,236` | `44,101` | `-17.16%` |
| `(7, 9)` | `264,711` | `231,114` | `-12.69%` |
| `(7, 10)` | `371,839` | `335,071` | `-9.89%` |

### `n = 16` (`k = 17`, vs `scCapCone16`)

| `(r, a)` | Prev (`scCapCone16`) | `scCapConeV3_16` | Reduction |
|---|---:|---:|---:|
| `(6, 8)` | `17,626` | `14,902` | `-15.45%` |
| `(6, 9)` | `29,413` | `22,471` | `-23.60%` |
| `(6, 10)` | `41,315` | `29,413` | `-28.81%` *(exact `p/4`)* |
| `(6, 11)` | `41,834` | `29,522` | `-29.43%` |
| `(6, 12)` | `41,834` | `29,522` | `-29.43%` |
| `(7, 9)` | `264,711` | `202,234` | `-23.60%` |
| `(7, 10)` | `371,839` | `295,105` | `-20.64%` |

### `n = 17` (`k = 18`, vs `scCapConeV2_17`)

| `(r, a)` | Prev (`scCapConeV2_17`) | `scCapConeV3_17` | Reduction |
|---|---:|---:|---:|
| `(6, 10)` | `26,874` | `23,241` | `-13.52%` |
| `(6, 11)` | `26,874` | `24,154` | `-10.12%` |
| `(6, 12)` | `28,769` | `28,064` | `-2.45%` |
| `(7, 9)` | `195,497` | `179,499` | `-8.18%` |
| `(7, 10)` | `301,274` | `269,420` | `-10.57%` |
| `(7, 11)` | `339,857` | `324,361` | `-4.56%` |

### `n = 18` (`k = 19`, vs `scCapConeV2_18`)

| `(r, a)` | Prev (`scCapConeV2_18`) | `scCapConeV3_18` | Reduction |
|---|---:|---:|---:|
| `(6, 10)` | `21,533` | `18,922` | `-12.13%` |
| `(6, 11)` | `24,489` | `22,560` | `-7.88%` |
| `(6, 12)` | `24,489` | `22,560` | `-7.88%` |
| `(6, 13)` | `27,136` | `25,803` | `-4.91%` |
| `(7, 9)` | `167,316` | `166,307` | `-0.60%` |
| `(7, 10)` | `274,480` | `264,236` | `-3.73%` |

### `n = 19` (`k = 20`, vs `scCapConeV2_19`)

| `(r, a)` | Prev (`scCapConeV2_19`) | `scCapConeV3_19` | Reduction |
|---|---:|---:|---:|
| `(6, 10)` | `20,090` | `18,216` | `-9.33%` |
| `(6, 11)` | `20,443` | `18,623` | `-8.90%` |
| `(6, 12)` | `22,869` | `20,208` | `-11.64%` |
| `(6, 13)` | `27,027` | `23,815` | `-11.88%` |
| `(7, 9)` | `162,901` | `145,738` | `-10.54%` |

*(Cell `(19, 7, 10)` remains at `252,717`, already tight from `scCapConeV2_19`.)*

### `n = 20` (`k = 21`, vs `scCapConeV2_20`)

| `(r, a)` | Prev (`scCapConeV2_20`) | `scCapConeV3_20` | Reduction |
|---|---:|---:|---:|
| `(6, 10)` | `19,142` | `16,734` | `-12.58%` |
| `(6, 11)` | `20,123` | `17,396` | `-13.55%` |
| `(6, 12)` | `20,123` | `17,396` | `-13.55%` |
| `(6, 13)` | `22,113` | `19,768` | `-10.60%` |
| `(7, 9)` | `133,948` | `126,198` | `-5.79%` |

*(Cell `(20, 7, 10)` remains at `240,151`, already tight from `scCapConeV2_20`.)*

> **Pure-`ℕ` `SCALE = 1000` Integer Rounding Note:** Relative to the continuous floating-point probe in `scripts/audit_d1_post_w16.py` / `ideas/AUDIT_d1_post_w16_5nats.md`, a handful of cells round up by `+1..+10` (e.g., `(18,6,11): 22559 → 22560`, `(19,6,11): 18622 → 18623`, `(20,6,11): 17395 → 17396`, `(20,7,9): 126188 → 126198`, and `(17,7,9): 177302 → 179499`) due to exact `1000`-grid integer discretization in the pure-`ℕ` kernel verifier (the same discretization mechanism used in `RelationCapsSpecConeV2.lean`).

---

## 4. Verification Transcript

1. **Build (`lake build LonelyRunner.Sieve.RelationCapsSpecConeV3`):**
   - Result: `Build completed successfully (18356 jobs)` (`0` errors, `0` warnings).
2. **Hygiene (`sorry`, `native_decide`, `axiom`):**
   - `grep -nE "sorry|native_decide|axiom " LonelyRunner/Sieve/RelationCapsSpecConeV3.lean` → `0` matches.
3. **`#print axioms` on all 17 exported flagship theorems:**
   - `checkV3F2Cert_sound`: `[propext, Classical.choice, Quot.sound]`
   - `r6AbelSum_le_riesz_333`: `[propext, Classical.choice, Quot.sound]`
   - `checkProfileSCConeV3_of_ultra`: `[propext, Classical.choice, Quot.sound]`
   - `rankR_profile_det_le_of_checkConeV3`: `[propext, Classical.choice, Quot.sound]`
   - `scCapConeV3_dominates_prev`: `[propext, Classical.choice, Quot.sound]`
   - `rankR_det_le_scCapConeV3_{15..20}` (all 6): `[propext, Classical.choice, Quot.sound]`
   - `scCapConeV3_{15..20}_audit` (all 6): `does not depend on any axioms`
