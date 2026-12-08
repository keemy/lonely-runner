# Workstream 3b Results: Composite Tight-Lift Symmetry Lemmas & Pure-Kernel `k = 20`, `u19Base`, and `k = 21` Closures

## 1. Executive Summary

All deliverables of Workstream 3b (`PLAN_k20_k21.md` §3.1) are complete and **all three** target composite tight-lift hypotheses are now **unconditionally closed in pure-kernel Lean 4** (0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, strictly within `[propext, Classical.choice, Quot.sound]`):

| Target | Theorem | Exact / Verified `Q₀` | Proof Mechanism | Module | Axioms |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `k = 20` std (`K = 19, N = 20`) | `hypTightH_19_ge1901`, `hasLR_tightLift19_ge1901` | **1901** (exact minimal!) | `d = 4` step tree + `d = 5` `20×`-sym static `Trie8` RUP (`357` boxes, `1,858` steps, `22,395` hints) | `CompositeTightK20.lean` | `[propext, Classical.choice, Quot.sound]` |
| `k = 20` variant `u19Base` (`[1..17, 19, 36]`) | `hypTightH_u19_ge2081`, `hasLR_u19Lift_ge2081` | **2081** (exact minimal!) | `d = 4` step / `73`-node `×4` mask tree + `d = 5` `20×`-sym static `Trie8` RUP (`150` boxes, `607` steps, `7,382` hints) | `CompositeTightK20.lean` | `[propext, Classical.choice, Quot.sound]` |
| `k = 21` std (`K = 20, N = 21`) | `hypTightH_20_ge7141`, `hasLR_tightLift20_ge7141` | **7141** | `d = 3` (`Q₀ = 4000`) tree + `d = 7` `42×`-sym static `Trie8` RUP (`1,347` boxes, `80,312` steps, `1,697,848` hints across 16 parallel chunks) | `CompositeTightK21.lean` + `CompositeTightK21/` | `[propext, Classical.choice, Quot.sound]` |
| `k = 20, 21` Rust bridges | `dvd_speedProd_twenty_of_rustTightLift`, `dvd_speedProd_twentyOne_of_rustTightLift` | `1901` / `7141` | Wire `hasLR_tightLift19_ge1901` & `hasLR_tightLift20_ge7141` into `dvd_speedProd_of_composite_tight_lift` | `CompositeTightBridge.lean` | `[propext, Classical.choice, rustTightLiftLog_sound, Quot.sound]` |

---

## 2. Formalized Symmetry Lemmas & Mathematical Note

Both symmetry lemmas from `PLAN_k20_k21.md` §3.1 are formalized for the standard base `u_i = i + 1` in `LonelyRunner/Sieve/CompositeTightOrbit.lean` and for arbitrary `base : Fin K → ℕ` in `LonelyRunner/Sieve/CompositeTightBase.lean`:

- **Interval-model predicate**: `IntervalModelBad K Q0 d m` (and `IntervalModelBadBase K Q0 d base m`) states that for every breakpoint-free interval `[α, β] ⊆ [0, 1]` with `1 / Q0 < β - α` and every `s : ℤ`, some coordinate `i` hits the bad residue `{0, K} mod (K + 1)` under `A_i + s · M · m_i`. By `interval_model`, `WitnessFreeLift K Q d m` implies `IntervalModelBad K Q0 d m` for every `0 < Q0 ≤ Q` (`intervalModelBad_of_witnessFreeLift`).
- **Fixed-`Q` subtlety (why the symmetries live on `IntervalModelBad`)**: Neither `m ↦ m + j·u` nor `m ↦ c·m` preserves `WitnessFreeLift K Q d m` literally at a single fixed `Q` when `d ∤ Q`:
  - *Diagonal shift counterexample*: at `K = 5, Q = 3, d = 2`, `m = (0,0,0,0,0)` has witness `T = 1` (`¬ WitnessFreeLift 5 3 2 m`), whereas `m + 1·u ≡ (1,0,1,0,1) (mod 2)` IS `WitnessFreeLift 5 3 2` (coordinate `2` has `x_2 = 6`).
  - *Unit scaling counterexample*: at `K = 5, Q = 1, d = 3`, `m = (0,0,1,0,1)` IS `WitnessFreeLift 5 1 3`, whereas `2·m = (0,0,2,0,2)` has witness `T = 1`.
  - **Resolution**: Both symmetries are exact equivalences on `IntervalModelBad` (`intervalModelBad_diag_shift`, `intervalModelBad_unit_smul`) and `DiagLift` (`diagLift_diag_shift`, `diagLift_unit_smul`). Specifically:
    - **Diagonal shift (`×d`)**: `m ↦ m + j·u` maps `A_i + s·M·(m_i + j·u_i) = (A_i + s·j·M·u_i) + s·M·m_i`; because `M·u_i = ((K+1)/d)·u_i` shifts the interval index `α ↦ α + (s·j)/d (mod 1)` by a breakpoint-preserving cyclic rotation of `[0, 1]`, the interval-model bad set is preserved (`witnessFreeLift_diag_shift`, `witnessFreeLiftBase_diag_shift`).
    - **Unit scaling (`×(d - 1)`)**: `m ↦ c·m` (`Nat.Coprime c.natAbs d`) reindexes `s ↦ s·c` (with inverse `s ↦ s·c⁻¹ mod d`), preserving `IntervalModelBad` (`intervalModelBad_smul`, `intervalModelBad_unit_smul`, `witnessFreeLift_unit_smul`, `witnessFreeLiftBase_unit_smul`).
- **Normalization theorems & executable checkers**:
  - `exists_zero0_of_not_diagLift` / `exists_zero0_base_of_not_diagLiftBase` (`×d`, valid for prime or composite `d ∣ K + 1` with `Nat.Coprime (base 0) d`): normalizes `m₀ 0 = 0` with `∃ i, m₀ i ≠ 0`.
  - `exists_normalized_of_not_diagLift` / `exists_normalized_base_of_not_diagLiftBase` (`d(d - 1)`, valid for prime `d ∣ K + 1`): normalizes `m₀ i = 0` for `i < r` and `m₀ r = 1` for some `0 < r < K`.
  - Executable normalized `TightMaskTree` checkers: `checkZero0MaskTree` (`diagLift_of_checkZero0MaskTree`), `checkNormMaskTrees` (`diagLift_of_checkNormMaskTrees`), and arbitrary-base counterparts `checkZero0MaskTreeBase`, `checkNormMaskTreesBase`.

---

## 3. Symmetry-Reduced Tree-Size Benchmarks (`scripts/build_tight_tree.py` & `scripts/build_u19_tight_certs.py`)

Both scripts now support `×d` (`--zero0`), `d(d - 1)` (`--sym`), exact Python verifiers matching the Lean checkers, Lean code emission (`--emit-lean`), and symmetry-broken DIMACS CNF export (`--export-cnf`).

Exact measured tree-size reductions (all trees 100% verified by the exact integer checker):

| Case `(K, base, d, Q₀)` | Unreduced `TightCertTree` | Unreduced `TightMaskTree` | `×d` `zero0` `TightMaskTree` | `d(d - 1)` `norm` `TightMaskTree` | Reduction vs Unreduced Mask |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `K = 5, std, d = 3, Q₀ = 91` | `364` | `91` | `41` | **`28`** | **`3.25×`** (`13.0×` vs cert) |
| `K = 9, std, d = 5, Q₀ = 500` | `>30,000` | `4,819` | `1,625` | **`944`** | **`5.10×`** |
| `K = 14, std, d = 5, Q₀ = 3000` | `>30,000` | `>10,001` (aborted) | `5,329` | **`2,579`** | **Closed (previously aborted)** |
| `K = 19, std, d = 4, Q₀ = 2000` | `261` (2→4 step) | `239` | **`99`** | n/a (`d` composite) | **`2.41×`** |
| `K = 19, u19Base, d = 4, Q₀ = 2081` | `245` (2→4 step) | `215` | **`73`** | n/a (`d` composite) | **`2.95×`** (`3.36×` vs step) |
| `K = 19, std, d = 5, Q₀ = 10000` | `>10,001` (aborted) | `>10,001` (aborted) | `12,111` | **`7,244`** | **Closed (previously aborted)** |
| `K = 19, u19Base, d = 5, Q₀ = 10000` | `>10,001` (aborted) | `>10,001` (aborted) | — | **`4,604`** | **Closed (previously aborted)** |
| `K = 20, std, d = 3, Q₀ = 4000` | `805` | `727` | **`263`** | `337` | **`2.76×`** (`zero0` wins for small `d = 3`) |

Two compact normalized `TightMaskTree` proofs are embedded and verified directly in `CompositeTightK20.lean` (§3):
- `diagLift_5_3_ge91_norm`: `K = 5, d = 3, Q₀ = 91` via `diagLift_of_checkNormMaskTrees` (**28 nodes**).
- `diagLift_u19_4_ge2081_zero0`: `K = 19, u19Base, d = 4, Q₀ = 2081` via `diagLiftBase_of_checkZero0MaskTreeBase` (**73 nodes**).

---

## 4. Pure-Kernel Static `Trie8` RUP Architecture & Build Measurements

For `K = 19, d = 5` at exact minimal `Q₀` (`1901` / `2081`) and `K = 20, d = 7` (`Q₀ = 7141`), decision trees blow up whereas symmetry-broken CDCL+RUP refutations remain compact. `LonelyRunner/Sieve/CompositeTightRUP.lean` formalizes a pure-kernel RUP verifier (`decide +kernel`, zero `native_decide`, zero custom axioms) combining:

1. **Exact `d(d - 1)` symmetry-breaking clauses** (`structClauses K d`): one-hot encoding (`K · d` variables), `m₀ 0 = 0`, `∃ i > 0, m₀ i ≠ 0`, and first-nonzero-coordinate `= 1` clauses (`¬(m₀ 1 = 0 ∧ ... ∧ m₀ (r-1) = 0 ∧ m₀ r = v)` for `v ≥ 2`), proved sound directly from `exists_normalized_base_of_not_diagLiftBase`.
2. **Pure-`ℕ` interval-box validation** (`BoxNat`, `checkBoxNatValid`, `boxNatClauseOf`) proved sound against `IntervalModelBadBase`.
3. **Zero-typeclass-dispatch single-`ℕ` bitmask assignment** (`bitHas`, `bitSet` using kernel `Nat.pow`/`Nat.div`/`Nat.mod`/`Nat.add`/`Nat.beq`/`Nat.blt`) + **static 8-way `Trie8` clause database** with parallel-chunked range checker `checkRUPRange` (`checkRUPRange_sound`, `diagLiftBase_of_staticRUP`, `diagLift_of_staticRUP`).

### Exact Proof Sizes & `lake build` Wall-Clock Times (Apple M5 Max, 18 cores)

| Module(s) | Scope | Source Size | Used Boxes | Active RUP Steps | Total Hints | `lake build` Time |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `CompositeTightOrbit.lean` | Core + symmetry lemmas + `k ≤ 18`, `K=19 d=4`, `K=20 d=3` | `312 KB` (`6,037` lines) | — | — | — | `~12s` |
| `CompositeTightBase.lean` | Arbitrary-base symmetry lemmas + `u19Base d=2,4` | `112 KB` (`2,131` lines) | — | — | — | `~6s` |
| `CompositeTightRUP.lean` | Pure-kernel dynamic `Trie4` & static `Trie8` RUP verifiers | `48 KB` (`1,038` lines) | — | — | — | `~4s` |
| `CompositeTightK20.lean` | `k = 20` std (`Q₀ = 1901`) + `u19Base` (`Q₀ = 2081`) + 2 norm/zero0 mask trees | `552 KB` (`3,437` lines) | `357` + `150` | `1,858` + `607` | `22,395` + `7,382` | `~55s` |
| `CompositeTightK21/` (`D0..D7`, `DB`, `C00..C15`) + `CompositeTightK21.lean` | `k = 21` std (`Q₀ = 7141`, `d = 7`, 16 parallel chunks) | `17.6 MB` (`9.38 MB` DB + `8.18 MB` hints) | `1,347` | `80,312` | `1,697,848` | `~3m` (`D0..D7`+`DB`+`C00`) + `11m08s` (`C01..C15`+top) |
| `CompositeTightBridge.lean` | `k = 12, 16, 18, 20, 21` Rust tight-lift bridges | `12 KB` (`189` lines) | — | — | — | `~3s` |

---

## 5. Verification Log (`lake build` & `#print axioms`)

### Final `lake build`
```text
$ lake build LonelyRunner.Sieve.CompositeTightOrbit LonelyRunner.Sieve.CompositeTightBase \
    LonelyRunner.Sieve.CompositeTightRUP LonelyRunner.Sieve.CompositeTightK20 \
    LonelyRunner.Sieve.CompositeTightK21 LonelyRunner.Sieve.CompositeTightBridge
Build completed successfully (18384 jobs).
```
- `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide` across all owned files.

### `#print axioms` Audit (50 / 50 New & Updated Theorems)

All **48** core tight-lift theorems across `CompositeTightOrbit`, `CompositeTightBase`, `CompositeTightRUP`, `CompositeTightK20`, and `CompositeTightK21` depend strictly on `[propext, Classical.choice, Quot.sound]`:

- **`CompositeTightOrbit`** (16 theorems): `intervalModelBad_of_witnessFreeLift`, `intervalModelBad_congr`, `intervalModelBad_diag_shift`, `witnessFreeLift_diag_shift`, `diagLift_diag_shift`, `intervalModelBad_smul`, `intervalModelBad_unit_smul`, `witnessFreeLift_unit_smul`, `diagLift_unit_smul`, `intervalModelBad_box_hit_of_int_check`, `not_intervalModelBad_of_int_check`, `diagLift_of_checkTightMaskTree`, `exists_zero0_of_not_diagLift`, `exists_normalized_of_not_diagLift`, `diagLift_of_checkZero0MaskTree`, `diagLift_of_checkNormMaskTrees` → **`[propext, Classical.choice, Quot.sound]`**.
- **`CompositeTightBase`** (16 theorems): `intervalModelBadBase_of_witnessFreeLiftBase`, `intervalModelBadBase_congr`, `intervalModelBadBase_diag_shift`, `witnessFreeLiftBase_diag_shift`, `diagLiftBase_diag_shift`, `intervalModelBadBase_smul`, `intervalModelBadBase_unit_smul`, `witnessFreeLiftBase_unit_smul`, `diagLiftBase_unit_smul`, `intervalModelBadBase_box_hit_of_int_check`, `not_intervalModelBadBase_of_int_check`, `diagLiftBase_of_checkTightMaskTreeBase`, `exists_zero0_base_of_not_diagLiftBase`, `exists_normalized_base_of_not_diagLiftBase`, `diagLiftBase_of_checkZero0MaskTreeBase`, `diagLiftBase_of_checkNormMaskTreesBase` → **`[propext, Classical.choice, Quot.sound]`**.
- **`CompositeTightRUP`** (5 theorems): `diagLiftBase_of_checkRUPCert`, `diagLift_of_checkRUPCert`, `checkRUPRange_sound`, `diagLiftBase_of_staticRUP`, `diagLift_of_staticRUP` → **`[propext, Classical.choice, Quot.sound]`**.
- **`CompositeTightK20`** (8 theorems): `diagLift_19_5_ge1901`, `hypTightH_19_ge1901`, `hasLR_tightLift19_ge1901`, `diagLift_u19_5_ge2081`, `hypTightH_u19_ge2081`, `hasLR_u19Lift_ge2081`, `diagLift_5_3_ge91_norm`, `diagLift_u19_4_ge2081_zero0` → **`[propext, Classical.choice, Quot.sound]`**.
- **`CompositeTightK21`** (3 theorems): `diagLift_20_7_ge7141`, `hypTightH_20_ge7141`, `hasLR_tightLift20_ge7141` → **`[propext, Classical.choice, Quot.sound]`**.
- **`CompositeTightBridge`** (2 new Rust bridges): `dvd_speedProd_twenty_of_rustTightLift`, `dvd_speedProd_twentyOne_of_rustTightLift` → **`[propext, Classical.choice, rustTightLiftLog_sound, Quot.sound]`** (uses only the pre-existing `rustTightLiftLog_sound` bridge axiom, identical to `twelve`/`sixteen`/`eighteen`).

---

## 6. Guardrail Compliance

- **Modified owned files**: `LonelyRunner/Sieve/CompositeTightOrbit.lean`, `LonelyRunner/Sieve/CompositeTightBase.lean`, `LonelyRunner/Sieve/CompositeTightBridge.lean`, `scripts/build_tight_tree.py`, `scripts/build_u19_tight_certs.py`.
- **New owned files**: `LonelyRunner/Sieve/CompositeTightRUP.lean`, `LonelyRunner/Sieve/CompositeTightK20.lean`, `LonelyRunner/Sieve/CompositeTightK21.lean`, `LonelyRunner/Sieve/CompositeTightK21/{D0..D7,DB,C00..C15}.lean`, `ideas/RESULTS_tight_lift_lean.md`.
- **Frozen & out-of-scope files**: Zero changes to `FastSieve.lean`, `ProductBound.lean`, `ZonotopeKannan.lean`, `ProductBoundQ.lean`, `PrimePowerGate.lean`, `StagedCellsW*.lean`, or `tools/`.
