# Wave 7 Results — `w7-concrete-q-wire`

**Branch:** `swarm-w7-concrete-q-wire-9ff0dc38`
**Owned files:**
- `tools/solver/src/bin/lr_tree_pure.rs`
- `LonelyRunner/Sieve/ConcreteQCertsK20D5.lean`
- `scripts/emit_concrete_q_certs.py`
- `scripts/validate_k20_concrete_q_floor.py`
- `ideas/RESULTS_w7_concrete_q_wire.md`

---

## 1. Rust Concrete-`Q` & `Q₀` Wiring (`tools/solver/src/bin/lr_tree_pure.rs`)

### Summary of Changes
1. **Asymptotic `default_q0(n)` fix:** Replaced the legacy fallback `n*(n+1)+1` (`381` for `k = 20`, `421` for `k = 21`) with certified asymptotic thresholds:
   - `k = 19` (`n = 18`): `Q₀ = 325` (down from `343`; saves 1 dyadic doubling on `p ∈ {41, 83, 163, 167, 331, 337}`)
   - `k = 20` (`n = 19`): `Q₀ = 1901` (asymptotic fallback for composite/unlisted cases)
   - `k = 21` (`n = 20`): `Q₀ = 2311` (down from `7141`)
2. **`k = 20` pure-dyadic concrete-`Q` table (`k20_concrete_q0(q)` + `default_q0_for_prime(n, q)`):**
   - Exhaustively probed all **283 primes `p ∈ [23, 1901]`** with `cdcl_sat` on **both** `d = 4` and `d = 5`:
     - **All `224 / 224` primes `p ∈ [337, 1901]`** (plus asymptotic `p ≥ 1901`) close both `d = 4` and `d = 5` at **`L = 1` (`Q = p`)**.
     - **`54 / 59` floor primes in `[37, 331] \ {41, 43}`** match `ConcreteQCertsK20.lean` with **`v₂(L) ≤ 3`** (`L ∈ {1, 2, 4, 8}`, `Q ∈ [254, 662]`):
       - **`L = 1` (`e = 0`, 4 floor primes):** `257, 269, 307, 317`
       - **`L = 2` (`e = 1`, 30 floor primes):** `127, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 271, 277, 281, 283, 293, 311, 313, 331` (31 primes including `331`; 30 in `[23, 317]`)
       - **`L = 4` (`e = 2`, 11 floor primes):** `73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 151` (12 primes)
       - **`L = 8` (`e = 3`, 7 floor primes):** `37, 47, 53, 59, 61, 67, 71` (plus pure-dyadic `31 → 248`)
     - **Pure-dyadic soundness distinction for the 5 `3 ∣ L` primes in `ConcreteQCertsK20.lean`:** Because dyadic solvers visit `2^e · p` and `24 ∤ 32`, `HypTightH 19 (24·29)` does not imply `HypTightH 19 (32·29)` by divisibility. We verified exact pure-dyadic (`d = 4` & `d = 5` UNSAT) thresholds for all 5:
       - `p = 23 → 736 (32·23, e = 5)` (vs `552 = 24·23`)
       - `p = 29 → 464 (16·29, e = 4)` (vs `696 = 24·29`)
       - `p = 31 → 248 (8·31, e = 3)` (vs `372 = 12·31`)
       - `p = 41 → 656 (16·41, e = 4)` (vs `492 = 12·41`)
       - `p = 43 → 688 (16·43, e = 4)` (vs `516 = 12·43`)
3. **`u19Base` soundness gating fix:** Decoupled `std` `[1..19]` (closes at `m >= q0`) from `u19Base` `[1..17, 19, 36]` (closes **only** at certified moduli `m == 743 || m >= 2081`) in `tight_canon_keys` and `TreeContext::new`, preventing unsound premature pruning of `u19Base` at small concrete `Q` (e.g., `p = 127, Q = 254`).
4. **Validation CLI:** Added `--c2-only` mode (`solve_c2_only`) and `q0` / `max_e` JSON fields for exact C.2 tight-orbit benchmarking.
5. **Board broadcast:** Posted the compact threshold table early at board `#230` for `@w7-b5-gpu-hybrid` and `@w7-b3-gpu-intgap`.

### Rust Verification
- `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_tree_pure`: **8 / 8 PASS (`0` warnings)**, including `test_k19_k20_k21_q0_and_concrete_q_table` and `test_k20_concrete_q_l1_hash_parity`.
- `RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`: **PASS (`0` warnings)**.

---

## 2. Pure-Kernel `k = 20, d = 5` Closures (`LonelyRunner/Sieve/ConcreteQCertsK20D5.lean`)

### Architecture (`BitRUP` + Deduplicated `Trie8`)
To fit full pure-kernel `d = 5` concrete-`Q` closures comfortably under the `< 90s` `lake build` budget with zero `native_decide`:
- **Bit-packed `ℕ`-clause RUP engine (`BitRUP`):** Packs each `190`-literal clause into a single `ℕ` bitmask evaluated via Lean 4.37 C++ kernel builtins (`Nat.land`, `Nat.xor`, `Nat.lor`, `Nat.mod _ 3`), achieving **`1.52×–1.9×`** faster kernel reduction than `List ℕ` `checkRUPRange`.
- **Shared deduplicated `Trie8 IndexedD5Box` table:** Deduplicates `1,143` distinct `d = 5` boxes across all 4 moduli into one shared trie.
- **`private noncomputable def` + precomputed `structBit*_lit`:** Marks generated proof data `noncomputable` (cutting LCNF/IR compilation from `~8s` to `59ms`) and verifies structural bitmask lists once instead of per modulus.
- **12-seed CDCL RUP trimming** in `scripts/emit_concrete_q_certs.py` (`--emit-k20-d5`, default `--k20-d5-moduli 568 604 622 743`).

### Materialized Moduli & Theorems
All 4 moduli have `d4_extra = 0` (composing directly with `ConcreteQCertsK20.diagLift_19_4_*`), yielding full `HypTightH 19 Q` and full `HasLR` theorems across all tiers `L ∈ {1, 2, 4, 8}` (plus `696 = 24·29` imported from `ConcreteQCertsK20` = **5 full materialized `HasLR` moduli**):

| `Q` | Factorization | Tier (`v₂(L)`) | `d = 5` Branch A steps (boxes) | `d = 5` Branch B steps (boxes) | Total RUP steps | Headline Theorems |
|---:|---|---:|---:|---:|---:|---|
| **568** | `8 · 71` | `L = 8` (`v₂ = 3`) | 2,282 (264) | 1,053 (193) | 3,335 | `diagLift_19_5_568`, `hypTightH_19_568`, `hasLR_tightLift19_568` |
| **604** | `4 · 151` | `L = 4` (`v₂ = 2`) | 2,100 (245) | 1,146 (207) | 3,246 | `diagLift_19_5_604`, `hypTightH_19_604`, `hasLR_tightLift19_604` |
| **622** | `2 · 311` | `L = 2` (`v₂ = 1`) | 2,393 (293) | 703 (147) | 3,096 | `diagLift_19_5_622`, `hypTightH_19_622`, `hasLR_tightLift19_622` |
| **743** | `1 · 743` | `L = 1` (`v₂ = 0`, flagship + `u19Base`) | 1,997 (273) | 744 (222) | 2,741 | `diagLift_19_5_743`, `hypTightH_19_743`, `hasLR_tightLift19_743` |
| **696** | `24 · 29` | imported from `ConcreteQCertsK20` | — | — | — | unified in `hypTightH_19_of_mem_fullModuli`, `hasLR_tightLift19_of_dvd_mem_fullModuli` |

- **Total `d = 5` RUP steps in `ConcreteQCertsK20D5.lean`:** `12,418` (`2,929,013` bytes).
- **Build time:** `/usr/bin/time -p lake build LonelyRunner.Sieve.ConcreteQCertsK20D5` → **`75.20s` real** (`< 90s`), **`0` errors, `0` warnings**.
- **Axiom & hygiene audit:** `0` `sorry`, `0` `native_decide`, `0` `axiom`; exhaustive `#print axioms` on all **18 / 18** public theorems confirms strictly `[propext, Classical.choice, Quot.sound]`.

---

## 3. `k = 21, d = 7` `BadAllS₀` Probe (`Q < 2200`)

- **Complete scan `Q ∈ [1400, 2200]`:**
  - **Exact global minimum feasible modulus `< 2200` is `Q = 2011` (prime)** (`1,197` boxes, `UNSAT` in `6.90s`; `300` below asymptotic `Q₀ = 2311`, `3.55×` below old `7141`).
  - **Why `Q ≤ 2010` fails:** For `d = 7`, the 1-sparse `e₆` interval `[29/210, 32/231]` has width `1/2310`, requiring `6/(7Q) < 1/2310 ⇒ Q > 1980` for `S_Q^*` to hit all 7 residue classes; `Q = 2011` is the first alignment achieving full residue coverage.
  - **`65 / 68`** `e₆`-killing moduli in `[2011, 2200]` are `UNSAT` (`2011, 2012, 2041, 2043..2045, 2071..2078, ...`), including non-coprime `7 ∣ Q` moduli `2044, 2072, 2107, 2142, 2163, 2170, 2177`.
- **Pure-kernel Lean closure:** `not_badAllS0_20_7_2011_e6` is materialized and verified in `LonelyRunner/Sieve/ConcreteQCertsK20D5.lean` with axioms strictly `[propext, Classical.choice, Quot.sound]`.

---

## 4. Empirical Floor-Prime Validation (`scripts/validate_k20_concrete_q_floor.py`)

All runs checked against `tools/solver/target/release/lr_tree_pure` with **100% bit-exact `l1_hash` parity** across all 68 paired runs (`59` `k = 20` floor primes `[23, 331]` + `6` `k = 19` `Q₀ = 325` primes + `3` Band-1 full runs).

### A. `k = 20` Floor Primes `p ∈ [23, 331]` (`lr_tree_pure --c2-only`, Concrete-`Q` vs Old `Q₀ = 1901`)
- **Closed `TIGHT` (`0` survivors):** **`50 / 59`** (`[59..331] \ {61}`), including **`35 / 35` primes in `[127, 331]`** closing in **`0.08ms–0.35ms`**!
- **Doublings saved:** **`2–3` dyadic doublings saved on every single floor prime** (`L_new = 1..8` on `54/59` primes vs `L_old = 8..128`).
- **Flagship `L = 1` floor primes (`257, 269, 307, 317`):** Close in **`1` root node (`0.08–0.10ms`)** vs `4` nodes (`0.43–0.56ms`) under `Q₀ = 1901` — **`4.8×–5.9×` C.2 wall-time speedup, `4.0×` node reduction, 100% of tight dyadic lifting eliminated**.
- **Note on why C.2-only speedup is `2.1×–5.9×` on `p ≥ 127` vs `10×–100×` in full lifting:**
  1. In `lr_tree_pure --c2-only`, `InvTables` initialization takes a fixed `~0.08ms` floor, and `dfs_c2` lifts the `std` spine linearly (`1` node per doubling) while off-spine non-tight siblings are killed by `WeightedShiftC2` independently of `Q₀` (which is why `p ∈ {23, 29, 31, 37, 41, 43, 47, 53, 61}` hit the `3s` timeout on off-spine siblings for both `Q_new` and `Q₀ = 1901`, even at `15s` on `p = 61`).
  2. In full multi-step dyadic lifting (`lr-solver` / `c2Cert` generation), eliminating 2–3 doubling steps avoids exponential `2^e`-branching lift trees: e.g., on `p = 317`, `lr-solver solve 19 317 1 --max-survivors 100000` finishes in **`210.40ms`** (`0` lifts) vs `steps=[2,2,2]` **`TIMEOUT > 3002.46ms`** (`627,953` lifts, `> 14.3×` wall-time speedup), and on `p = 307` **`143.71ms`** vs **`762.49ms`** (`5.3×` wall-time speedup, `1,787,981` lifts eliminated).

| Prime `p` | `Q_new` (`L_new`, `e_new`) | `Q_old` (`L_old`, `e_old`) | Δ doublings | Verdict | `wall_new` (ms) | `wall_old` (ms) | C.2 Speedup | `nodes_new` | `nodes_old` | `l1_hash` Parity |
|---:|---|---|:---:|:---:|---:|---:|---:|---:|---:|:---:|
| 23 | 736 (32, `e=5`) | 1901 (128, `e=7`) | 2 | TIMEOUT | 3000.27 | 3000.87 | 1.0× | 1,607,680 | 1,705,984 | EXACT |
| 29 | 464 (16, `e=4`) | 1901 (128, `e=7`) | 3 | TIMEOUT | 3050.11 | 3000.61 | 1.0× | 1,907,712 | 1,894,400 | EXACT |
| 31 | 248 (8, `e=3`) | 1901 (64, `e=6`) | 3 | TIMEOUT | 3000.22 | 3055.50 | 1.0× | 1,961,984 | 2,002,944 | EXACT |
| 37 | 296 (8, `e=3`) | 1901 (64, `e=6`) | 3 | TIMEOUT | 3000.24 | 3001.41 | 1.0× | 1,944,576 | 1,975,296 | EXACT |
| 41 | 656 (16, `e=4`) | 1901 (64, `e=6`) | 2 | TIMEOUT | 3000.61 | 3000.41 | 1.0× | 4,710,400 | 4,740,096 | EXACT |
| 43 | 688 (16, `e=4`) | 1901 (64, `e=6`) | 2 | TIMEOUT | 3000.32 | 3000.66 | 1.0× | 4,498,432 | 4,572,160 | EXACT |
| 47 | 376 (8, `e=3`) | 1901 (64, `e=6`) | 3 | TIMEOUT | 3000.86 | 3000.91 | 1.0× | 3,189,760 | 3,166,208 | EXACT |
| 53 | 424 (8, `e=3`) | 1901 (64, `e=6`) | 3 | TIMEOUT | 3002.08 | 3003.90 | 1.0× | 1,723,392 | 1,718,272 | EXACT |
| **59** | 472 (8, `e=3`) | 1901 (64, `e=6`) | 3 | **TIGHT** | 165.75 | 173.92 | 1.05× | 127,501 | 127,504 | EXACT |
| 61 | 488 (8, `e=3`) | 1901 (32, `e=5`) | 2 | TIMEOUT | 3008.17 | 3004.29 | 1.0× | 473,088 | 471,040 | EXACT |
| **67** | 536 (8, `e=3`) | 1901 (32, `e=5`) | 2 | **TIGHT** | 100.47 | 101.01 | 1.01× | 56,355 | 56,357 | EXACT |
| **71** | 568 (8, `e=3`) | 1901 (32, `e=5`) | 2 | **TIGHT** | 113.64 | 116.54 | 1.03× | 80,404 | 80,406 | EXACT |
| **73** | 292 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 29.19 | 28.39 | 0.97× | 20,450 | 20,454 | EXACT |
| **79** | 316 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 2.55 | 2.98 | 1.17× | 1,689 | 1,692 | EXACT |
| **83** | 332 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 21.63 | 21.47 | 0.99× | 9,126 | 9,130 | EXACT |
| **89** | 356 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 0.39 | 0.91 | 2.33× | 147 | 150 | EXACT |
| **97** | 388 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 1.31 | 1.88 | 1.44× | 794 | 797 | EXACT |
| **101** | 404 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 3.74 | 4.11 | 1.10× | 1,768 | 1,771 | EXACT |
| **103** | 412 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 1.33 | 1.91 | 1.44× | 809 | 812 | EXACT |
| **107** | 428 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 0.63 | 1.22 | 1.94× | 259 | 262 | EXACT |
| **109** | 436 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 0.44 | 1.08 | 2.45× | 146 | 149 | EXACT |
| **113** | 452 (4, `e=2`) | 1901 (32, `e=5`) | 3 | **TIGHT** | 0.45 | 1.12 | 2.49× | 182 | 185 | EXACT |
| **127** | 254 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.20 | 0.56 | 2.80× | 12 | 15 | EXACT |
| **131** | 524 (4, `e=2`) | 1901 (16, `e=4`) | 2 | **TIGHT** | 0.19 | 0.51 | 2.68× | 20 | 22 | EXACT |
| **137** | 274 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.13 | 0.52 | 4.00× | 12 | 16 | EXACT |
| **139** | 278 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.13 | 0.53 | 4.08× | 12 | 15 | EXACT |
| **149** | 298 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.12 | 0.53 | 4.42× | 4 | 7 | EXACT |
| **151** | 604 (4, `e=2`) | 1901 (16, `e=4`) | 2 | **TIGHT** | 0.35 | 0.72 | 2.06× | 108 | 110 | EXACT |
| **157** | 314 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.14 | 0.60 | 4.29× | 15 | 18 | EXACT |
| **163** | 326 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.17 | 0.63 | 3.71× | 26 | 29 | EXACT |
| **167** | 334 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.13 | 0.61 | 4.69× | 5 | 8 | EXACT |
| **173** | 346 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.15 | 0.64 | 4.27× | 8 | 11 | EXACT |
| **179** | 358 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.14 | 0.66 | 4.71× | 8 | 11 | EXACT |
| **181** | 362 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.16 | 0.68 | 4.25× | 10 | 13 | EXACT |
| **191** | 382 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.15 | 0.70 | 4.67× | 6 | 9 | EXACT |
| **193** | 386 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.16 | 0.72 | 4.50× | 8 | 11 | EXACT |
| **197** | 394 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.17 | 0.74 | 4.35× | 8 | 11 | EXACT |
| **199** | 398 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.15 | 0.72 | 4.80× | 2 | 5 | EXACT |
| **211** | 422 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.19 | 0.81 | 4.26× | 19 | 22 | EXACT |
| **223** | 446 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.20 | 0.85 | 4.25× | 9 | 12 | EXACT |
| **227** | 454 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.19 | 0.85 | 4.47× | 3 | 6 | EXACT |
| **229** | 458 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.18 | 0.87 | 4.83× | 2 | 5 | EXACT |
| **233** | 466 (2, `e=1`) | 1901 (16, `e=4`) | 3 | **TIGHT** | 0.19 | 0.86 | 4.53× | 5 | 8 | EXACT |
| **239** | 478 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.20 | 0.49 | 2.45× | 3 | 5 | EXACT |
| **241** | 482 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.20 | 0.49 | 2.45× | 5 | 7 | EXACT |
| **251** | 502 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.21 | 0.52 | 2.48× | 6 | 8 | EXACT |
| **257** | **257 (1, `e=0`)** | 1901 (8, `e=3`) | **3** | **TIGHT** | **0.09** | 0.43 | **4.78×** | **1** | 4 | EXACT |
| **263** | 526 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.13 | 0.44 | 3.38× | 3 | 5 | EXACT |
| **269** | **269 (1, `e=0`)** | 1901 (8, `e=3`) | **3** | **TIGHT** | **0.08** | 0.47 | **5.88×** | **1** | 4 | EXACT |
| **271** | 542 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.15 | 0.48 | 3.20× | 3 | 5 | EXACT |
| **277** | 554 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.17 | 0.53 | 3.12× | 6 | 8 | EXACT |
| **281** | 562 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.14 | 0.49 | 3.50× | 4 | 6 | EXACT |
| **283** | 566 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.15 | 0.50 | 3.33× | 5 | 7 | EXACT |
| **293** | 586 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.15 | 0.50 | 3.33× | 3 | 5 | EXACT |
| **307** | **307 (1, `e=0`)** | 1901 (8, `e=3`) | **3** | **TIGHT** | **0.09** | 0.53 | **5.89×** | **1** | 4 | EXACT |
| **311** | 622 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.17 | 0.54 | 3.18× | 3 | 5 | EXACT |
| **313** | 626 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.18 | 0.56 | 3.11× | 4 | 6 | EXACT |
| **317** | **317 (1, `e=0`)** | 1901 (8, `e=3`) | **3** | **TIGHT** | **0.10** | 0.56 | **5.60×** | **1** | 4 | EXACT |
| **331** | 662 (2, `e=1`) | 1901 (8, `e=3`) | 2 | **TIGHT** | 0.21 | 0.60 | 2.86× | 6 | 8 | EXACT |

### B. `k = 19` (`Q₀ = 325` vs `343`) & Full Band-1 Parity
- **`k = 19` saving primes:** `5 / 6` closed `TIGHT` (`p = 83`: `0.86ms` vs `0.95ms`, `p = 163`: `0.13ms` vs `0.20ms`, `p = 167`: `0.13ms` vs `0.20ms`, `p = 331`: `0.11ms` vs `0.17ms` [`1` node at `e = 0`], `p = 337`: `0.10ms` vs `0.17ms` [`1` node at `e = 0`]; `p = 41` TIMEOUT on off-spine siblings).
- **Band-1 full `lr_tree_pure` exact `l1_hash` parity:**
  - `k = 20, p = 37, shard 0/256`: `EMPTY`, `181.64ms` (`q0=296`) vs `193.96ms` (`q0=1901`), `115` L1 covers, `l1_hash = ac35b3c1024ea91ed396c0954a29dc60` **EXACT**.
  - `k = 20, p = 29, shard 0/4096`: `134` L1 covers, `l1_hash = 1ec5ee5697bed8c46f7db280fed4234f` **EXACT**.
  - `k = 19, p = 37, shard 0/1`: `TIGHT`, `519.99ms` (`q0=325`) vs `521.29ms` (`q0=343`), `905` L1 covers, `l1_hash = 3fea4b3661574d3970d00a15b1a2a761` **EXACT**.

---

## 5. Verification Checklist
- [x] `lake build LonelyRunner.Sieve.ConcreteQCertsK20D5`: **PASS (`75.20s` < `90s`, `0` errors, `0` warnings)**
- [x] Exhaustive `#print axioms` on all 18/18 public theorems: **strictly `[propext, Classical.choice, Quot.sound]`** (`0` `sorry`, `0` `native_decide`)
- [x] `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_tree_pure`: **8/8 PASS (`0` warnings)**
- [x] `RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`: **PASS (`0` warnings)**
- [x] `python3 -m py_compile scripts/emit_concrete_q_certs.py scripts/validate_k20_concrete_q_floor.py`: **PASS**
- [x] Only the 5 strictly owned files modified/created (`tools/fleet/fleet.db` untouched/unstaged).
