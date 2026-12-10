# Wave 10 — Concrete-`Q` Tight-Orbit Back-Port (`k = 12..17`)

**Scope:** Back-port Breakthrough #1 (`CompositeTightConcreteQ.lean`: Theorem 1A Concrete-`Q`, Theorem 1B `BadAllS₀`, and Concrete-`Q` Prime-Power Collapse) to all six lower dimensions `k ∈ {12, 13, 14, 15, 16, 17}` (`K ∈ {11..16}`), emit pure-kernel Lean 4 certificates, and wire exact verified concrete-`Q` schedules into both production Rust solvers (`lr_hybrid.rs` and `lr_tree_pure.rs`) while preserving `k = 18..21` behavior 100% identically.

---

## 1. Executive Summary (`k = 12..17`)

| `k` (`K = k-1`) | Factorization `N = k` | Old Uniform `Q₀` | New Global `Q_min` | Gain vs Old `Q₀` | Min Pure-Dyadic `Q = 2^e · p` | Lowest `L = 1` Prime | Consecutive `L = 1` Block | Non-Coprime `BadAllS₀` Flagship (`Q < Q₀`) | Lean Module |
|---:|---|---:|---:|---:|---:|---:|---|---|---|
| **`12`** (`11`) | `2² · 3` | `505` | **`114`** (`2·3·19`) | **`4.43×`** | `122` (`2·61`) | **`137`** (`3.69×`) | `p ≥ 167` (`58/58` in `[167..503]`) | **`Q = 444`** (`12·37`, full `HasLR`) | `ConcreteQCertsK12_16.lean` |
| **`13`** (`12`) | `13` (prime) | `167` / `145` | **`144`** (`12²`) | Exact `K²` | `144` (uniform `∀ Q ≥ 144`) | `149` (`j=0` C.2) | All `p ≥ 149` (`L=1` C.2) | Obstructions: `Q = 137, 131` (`¬ HypTightH`) | `ConcreteQCertsK17.lean` |
| **`14`** (`13`) | `2 · 7` | `771` | **`163`** (prime) | **`4.73×`** | `163` (`1·163`) | **`163`** (`4.73×`) | `p ≥ 307` (`74/74` in `[307..769]`) | **`Q = 714`** (`14·51`, full `d=2 & d=7` `BitRUP` `HasLR`) | `ConcreteQCertsK12_16.lean` |
| **`15`** (`14`) | `3 · 5` | `901` | **`113`** (prime) | **`7.97×`** | `113` (`1·113`) | **`113`** (`7.97×`) | `p ≥ 239` (`103/103` in `[239..887]`) | **`Q = 890`** (`2·5·89`, full `d=3 & d=5` `BitRUP` `HasLR`) | `ConcreteQCertsK12_16.lean` |
| **`16`** (`15`) | `2⁴` | `881` | **`118`** (`2·59`) | **`7.47×`** | `118` (`2·59`) | **`151`** (`5.83×`) | `p ≥ 239` (`101/101` in `[239..881]`) | **`Q = 816`** (`16·51`, full `2→4→8→16` `HasLR`) | `ConcreteQCertsK12_16.lean` |
| **`17`** (`16`) | `17` (prime) | `273` / `257` | **`256`** (`16²`) | Exact `K²` | `256` (uniform `∀ Q ≥ 256`) | `257` (`j=0` C.2) | All `p ≥ 257` (`L=1` C.2) | Obstructions: `Q = 247, 239` (`¬ HypTightH`) | `ConcreteQCertsK17.lean` |

---

## 2. Structural Breakthroughs Formalized

### 2.1 General Concrete-`Q` Prime-Power Collapse (`2 → 2^e`, Zero Coprimality)
In `LonelyRunner/Sieve/ConcreteQCertsK12_16.lean` (§1):
- `diagLift_twoPow_step`: For **any** `K, Q > 0, e ≥ 1` (even or odd `Q`, zero coprimality required), closing `d = 2` at `Q`, `d = 2^e` at `Q`, and `d = 2^e` at `2Q` unconditionally proves `DiagLift K (2^(e+1)) m` at `Q`.
- `diagLift_4_of_d2_Q_and_2Q`: Closes `d = 4` at `Q` from `d = 2` at `{Q, 2Q}` (used across all `92` moduli for `k = 12`).
- `diagLift_16_of_d2_chain`: Closes `d = 16` at `Q` from `d = 2` at `{Q, 2Q, 4Q, 8Q}` (used across all `145` prime-orbit moduli for `k = 16`, with any step `≥ 881` discharged for free by `CompositeTightLow.certTree_K15_d2_881_valid`, eliminating every single `d = 4, 8, 16` tree).

### 2.2 Theorem 1B (`BadAllS₀`) + `BitRUP` Soundness (`diagLift_of_badAllS0_bitRUP`)
In `LonelyRunner/Sieve/ConcreteQCertsK12_16.lean` (§2):
- Combines Theorem 1B (`BadAllS₀` normalized `×d(d - 1)` reduction, zero `gcd(Q, d) = 1` requirement) with the `ℕ`-bitmask `BitRUP` engine from `ConcreteQCertsK20D5.lean`.
- Yields pure-kernel non-coprime `HasLR` closures below the uniform thresholds:
  - `k = 12`: `hypTightH_11_444_badAllS0` / `hasLR_tightLift11_444_badAllS0` (`12 ∣ 444 < 505`, `normMaskTrees` for `d = 2, 3` + `2 → 4` collapse with `2·444 = 888 ≥ 505`).
  - `k = 16`: `hypTightH_15_816_badAllS0` / `hasLR_tightLift15_816_badAllS0` (`16 ∣ 816 < 881`, `normMaskTrees` for `d = 2` + `2 → 4 → 8 → 16` collapse with `2·816 ≥ 881`).
  - `k = 15`: `hypTightH_14_890_badAllS0` / `hasLR_tightLift14_890_badAllS0` (`5 ∣ 890 < 901`, `d = 3` `normMaskTrees` + `d = 5` `BitRUP` in `409` steps!).
  - `k = 14`: `hypTightH_13_714_badAllS0` / `hasLR_tightLift13_714_badAllS0` (`14 ∣ 714 < 771`, `d = 2` `normMaskTrees` + `d = 7` `BitRUP` in `28,228` steps!).

### 2.3 Exact Prime-`k` Structural Minimum & Sharpened `WeightedShiftC2Gen` (`k = 17` & `k = 13`)
In `LonelyRunner/Sieve/ConcreteQCertsK17.lean`:
- **Sharp Uniform Bound `Q ≥ K²` (`hypTightH_prime_of_sq_le`):** Tightens `CompositeTightQ0`'s strict `K² + 1` bound to non-strict `Q ≥ K²` (since `δ · (i + 1) ≤ K² ≤ Q` still prevents wrap-around in the `prop41` polynomial method), proving:
  - `k = 17`: `hypTightH_16_ge256` / `hasLR_tightLift16_ge256` (`∀ Q ≥ 256`, even though `linPatterns 256 17 = false`!).
  - `k = 13`: `hypTightH_12_ge144` / `hasLR_tightLift12_ge144` (`∀ Q ≥ 144`, even though `linPatterns 144 13 = false`!).
- **Exact Structural Obstructions Below `K²`:** For prime `N = K + 1`, explicit 1-sparse lifts `y = e_{K/2 - 1}` (at `Q = K² - (N + 1)/2`) and `Q = K² - N` are genuine non-diagonal `WitnessFreeLift` counterexamples (`¬ HypTightH K Q`):
  - `k = 17`: `not_hypTightH_16_247` (`Q = 247 = 16² - 9 = 13 · 19`), `not_hypTightH_16_239` (`Q = 239 = 16² - 17`, prime!).
  - `k = 13`: `not_hypTightH_12_137` (`Q = 137 = 12² - 7`, prime!), `not_hypTightH_12_131` (`Q = 131 = 12² - 13`, prime!).
  - Additionally, `linPatterns Q N = true` holds for all `Q ≥ K² + 1`, and below `K² + 1` only for multiples of `N` (`gcd(Q, N) = N`).
- **Sharpened `WeightedShiftC2Gen` (`dvd_speedProd_of_c2_stage_of_sq_lt`):** Replaces `n * (n + 1) < 2^j * p` with `n * n < 2^j * p`, eliminating `j = 1` binary lifting (`L = 2 → L = 1`) on:
  - `k = 17`: `{257, 263, 269, 271}` (`dvd_speedProd_seventeen_of_stage_ge257`, all `p ≥ 257` close at `j = 0`).
  - `k = 13`: `{149, 151}` (`dvd_speedProd_thirteen_of_stage_ge145`, all `p ≥ 145` close at `j = 0`).
- **Extended `k = 17` Floor `c2CertGen` Certificates Below `p = 83`:** Pure-kernel `c2CertGen_16_67_3_false` (`p = 67, j = 3, useW = false`) and `c2CertGen_16_79_3_true` (`p = 79, j = 3, useW = true`).

---

## 3. Complete Pure-Dyadic Prime Coverage Schedules (`k = 12, 14, 15, 16`)

### 3.1 `k = 12` (`K = 11, N = 12 = 2² · 3`, old `Q₀ = 505`, `91` primes in `[13..503]`)
All `91` primes (+ `Q_min = 114` = `92` moduli + `BadAllS₀ Q = 444`) have **complete pure-kernel `HypTightH 11 Q` + `HasLR`** certificates in `ConcreteQCertsK12_16.lean` (`hypTightH_11_of_mem_concreteModuli`):
- **`L = 1` consecutive block (`58` primes):** all primes `p ∈ [167..503]`.
- **`L = 1` floor primes (`5` primes):** `137, 139, 149, 151, 157`.
- **`L = 2` (`13` primes):** `61, 67, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 163`.
- **`L = 4` (`10` primes):** `31, 37, 41, 43, 47, 53, 59, 71, 73, 79`.
- **`L = 8` (`4` primes):** `17, 19, 23, 29`.
- **`L = 16` (`1` prime):** `13` (`Q = 208`).

### 3.2 `k = 14` (`K = 13, N = 14 = 2 · 7`, old `Q₀ = 771`, `130` primes in `[17..769]`)
All `130` primes verified for both `d = 2` and `d = 7` via `cdcl_sat`; all `130` `d = 2` closures (`diagLift_13_2_of_mem_concreteModuli`) plus full non-coprime `14 ∣ 714` `d = 2 & d = 7` `BitRUP` (`hypTightH_13_714_badAllS0`) certified in Lean:
- **`L = 1` consecutive block (`74` primes):** all primes `p ∈ [307..769]`.
- **`L = 1` floor primes (`14` primes):** `163, 181, 191, 193, 223, 229, 241, 251, 257, 263, 269, 271, 277, 283`.
- **`L = 2` (`19` primes):** `97, 107, 127, 131, 137, 139, 149, 157, 167, 173, 179, 197, 199, 211, 227, 233, 239, 281, 293`.
- **`L = 4` (`12` primes):** `47, 61, 67, 73, 79, 83, 89, 101, 103, 109, 113, 151`.
- **`L = 8` (`6` primes):** `29, 41, 43, 53, 59, 71`.
- **`L = 16` (`5` primes):** `17, 19, 23, 31, 37`.

### 3.3 `k = 15` (`K = 14, N = 15 = 3 · 5`, old `Q₀ = 901`, `148` primes in `[17..887]`)
All `148` primes verified for both `d = 3` and `d = 5` via `cdcl_sat`; all `148` `d = 3` closures (`diagLift_14_3_of_mem_concreteModuli`) plus `4` full `HypTightH 14 Q` + `HasLR` `d = 5` `BitRUP` closures (`Q = 113` global `Q_min`, `Q = 239` `L = 1` block start, `Q = 509`, and non-coprime `BadAllS₀ Q = 890`) certified in Lean:
- **`L = 1` consecutive block (`103` primes):** all primes `p ∈ [239..887]`.
- **`L = 1` floor primes (`15` primes):** `113, 127, 131, 149, 157, 163, 173, 179, 191, 193, 197, 199, 211, 223, 229`.
- **`L = 2` (`13` primes):** `89, 97, 101, 103, 107, 109, 137, 139, 151, 167, 181, 227, 233`.
- **`L = 4` (`11` primes):** `37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83`.
- **`L = 8` (`4` primes):** `23, 29, 31, 41`.
- **`L = 16` (`2` primes):** `17, 19`.

### 3.4 `k = 16` (`K = 15, N = 16 = 2⁴`, old `Q₀ = 881`, `145` primes in `[17..877]` + `Q ≥ 881`)
All `145` primes (+ `BadAllS₀ Q = 816`) have **complete pure-kernel `HypTightH 15 Q` + `HasLR`** certificates in `ConcreteQCertsK12_16.lean` (`hypTightH_15_of_mem_concreteModuli`, `249` unique `d = 2` trees across the `2 → 4 → 8 → 16` chain; **zero** `L ≥ 16` primes needed!):
- **`L = 1` consecutive block (`100` primes `< 881`, all `p ≥ 239`):** all primes `p ∈ [239..877]` (plus `Q ≥ 881` uniform).
- **`L = 1` floor primes (`9` primes):** `151, 157, 167, 181, 197, 199, 211, 223, 229`.
- **`L = 2` (`25` primes):** `59, 61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 163, 173, 179, 191, 193, 227, 233`.
- **`L = 4` (`6` primes):** `37, 41, 43, 47, 53, 67`.
- **`L = 8` (`5` primes):** `17, 19, 23, 29, 31`.

---

## 4. Rust Solver Wiring (`lr_hybrid.rs` & `lr_tree_pure.rs`)

Both `tools/solver/src/bin/lr_hybrid.rs` and `tools/solver/src/bin/lr_tree_pure.rs` now wire the exact verified concrete-`Q` schedules for `k = 12..17`:
- `n = 11` (`k = 12`): `k12_concrete_q_entry` / `k12_concrete_q0` (`L = 1` for `p ≥ 167`, `33`-prime floor table, fallback `505`).
- `n = 12` (`k = 13`): `144` (`12²`, `ConcreteQCertsK17.hypTightH_12_ge144`).
- `n = 13` (`k = 14`): `k14_concrete_q_entry` / `k14_concrete_q0` (`L = 1` for `p ≥ 307`, `56`-prime floor table, fallback `771`).
- `n = 14` (`k = 15`): `k15_concrete_q_entry` / `k15_concrete_q0` (`L = 1` for `p ≥ 239`, `45`-prime floor table, fallback `901`).
- `n = 15` (`k = 16`): `k16_concrete_q_entry` / `k16_concrete_q0` (`L = 1` for `p ≥ 239`, `45`-prime floor table, fallback `881`).
- `n = 16` (`k = 17`): `256` (`16²`, `ConcreteQCertsK17.hypTightH_16_ge256`).
- **`k = 18..21` (`n = 17..20`) preserved 100% identically** in both binaries (verified by unchanged `test_k19_k20_concrete_q_and_k21_defaults`, `test_k19_k20_k21_q0_and_concrete_q_table`, and `test_k20_concrete_q_l1_hash_parity`).
- Added comprehensive unit tests `test_k12_to_k17_concrete_q_schedules` (`lr_hybrid.rs`) and `test_k12_to_k17_concrete_q_schedules_and_parity` (`lr_tree_pure.rs`) verifying all `91 + 130 + 148 + 145 = 514` composite primes + exact `l1_hash` parity against the old uniform `Q₀` thresholds.

---

## 5. Verification Outputs

1. **Lean Build:**
   - `lake build LonelyRunner.Sieve.ConcreteQCertsK17 LonelyRunner.Sieve.ConcreteQCertsK12_16`: **PASS** (`18,394` jobs, `0` errors, `0` warnings, `real 353.95s`).
2. **Axiom & Hygiene Audit:**
   - `#print axioms` on all flagship theorems in `ConcreteQCertsK12_16` and `ConcreteQCertsK17`: strictly `[propext, Classical.choice, Quot.sound]`.
   - Exhaustive `Lean.collectAxioms` over every theorem in both modules:
     - `LonelyRunner.Sieve.ConcreteQCertsK12_16`: **`582/582` theorems audited, `bad=0`**.
     - `LonelyRunner.Sieve.ConcreteQCertsK17`: **`100/100` theorems audited, `bad=0`**.
   - `0` `sorry`, `0` `admit`, `0` `native_decide`.
3. **Rust Tests & Cross-Check:**
   - `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_hybrid --bin lr_tree_pure`: **PASS** (`lr_hybrid`: `10 passed; 0 failed`; `lr_tree_pure`: `9 passed; 0 failed`; `0` warnings).
   - `RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`: **PASS** (`0` warnings).
