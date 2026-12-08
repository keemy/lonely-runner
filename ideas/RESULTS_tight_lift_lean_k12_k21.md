# Complete Composite `k = 12..21` Pure-Kernel Tight-Lift Closure (`ideas/RESULTS_tight_lift_lean_k12_k21.md`)

*(Extends `ideas/RESULTS_tight_lift_lean.md` from `k = 20, u19Base, k = 21` to **ALL** composite `k ∈ {12, 14, 15, 16, 18, 20, 21}`.)*

## 1. Executive Summary

Every single composite `k ≥ 12` up to `k = 21` — plus the `k = 20` tight-variant `u19Base = [1..17, 19, 36]` — is now **unconditionally closed in pure-kernel Lean 4** (0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), with **7 of 8 targets proved at their mathematically exact minimal `Q₀` threshold** (verified SAT at `Q₀ - 1`, UNSAT at `Q₀` across every prime-power divisor):

| Composite `k` (`K, N`) | Previous Status | New Status & Exact `Q₀` | `Q₀ - 1` SAT? | Pure-Kernel Proof Mechanism | Module(s) | Rust Bridge (`CompositeTightBridge`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`k = 12`** (`11, 12 = 2²·3`) | Closed `Q₀ = 505` | **Confirmed exact minimal `Q₀ = 505`** | Yes (`d = 2, 3, 4` SAT at `504`) | `2 → 4` step tree + `d = 3` mask tree (`723` → `184` norm) | `CompositeTightLow.lean` | `dvd_speedProd_twelve_of_rustTightLift` (`Q ≥ 505`) |
| **`k = 14`** (`13, 14 = 2·7`) | **OPEN** (`d = 7` blocked, `min_fail = 13/13`) | **CLOSED at exact minimal `Q₀ = 771`** | Yes (`d = 2, 7` SAT at `770`) | `d = 2` tree + `d = 7` `42×`-sym static `Trie8` RUP (`457` boxes, `28,893` steps, `429,869` hints, 8 parallel chunks) | `CompositeTightK14.lean` + `CompositeTightK14/` | `dvd_speedProd_fourteen_of_rustTightLift` (`Q ≥ 771`) |
| **`k = 15`** (`14, 15 = 3·5`) | **OPEN** (`d = 5` blocked, `min_fail = 7/14`) | **CLOSED at exact minimal `Q₀ = 901`** | Yes (`d = 3, 5` SAT at `900`) | `d = 3` tree + `d = 5` `20×`-sym static `Trie8` RUP (`113` boxes, `484` steps, `6,487` hints, single `116 KB` file) | `CompositeTightK15.lean` | `dvd_speedProd_fifteen_of_rustTightLift` (`Q ≥ 901`) |
| **`k = 16`** (`15, 16 = 2⁴`) | Closed `Q₀ = 881` | **Confirmed exact minimal `Q₀ = 881`** | Yes (`d = 2, 4, 8, 16` SAT at `880`) | `2 → 4 → 8 → 16` step trees | `CompositeTightLow.lean` | `dvd_speedProd_sixteen_of_rustTightLift` (`Q ≥ 881`) |
| **`k = 18`** (`17, 18 = 2·3²`) | Closed `Q₀ = 5000` | **SHARPENED `3.08×` to exact minimal `Q₀ = 1621`** | Yes (`d = 2, 3, 9` SAT at `1620`) | `d = 2` tree (`1621`) + **Prime-Power Interval-Model Collapse** (`diagLift_pow_of_intervalModel_prime`) + single **`321`-node `×3` mask tree** for `d = 3` (**zero `3 → 9` step trees!**) | `CompositeTightK18.lean` (legacy `ge5000` preserved in `CompositeTightOrbit.lean`) | `dvd_speedProd_eighteen_ge1621_of_rustTightLift` (`Q ≥ 1621`) + legacy `dvd_speedProd_eighteen_of_rustTightLift` (`Q ≥ 5000`) |
| **`k = 20` std** (`19, 20 = 2²·5`) | Closed `Q₀ = 1901` (commit `3e174d7`) | **Exact minimal `Q₀ = 1901`** | Yes (`d = 2, 4, 5` SAT at `1900`) | `d = 4` step tree + `d = 5` `20×`-sym static `Trie8` RUP (`357` boxes, `1,858` steps, `22,395` hints) | `CompositeTightK20.lean` | `dvd_speedProd_twenty_of_rustTightLift` (`Q ≥ 1901`) |
| **`k = 20` `u19Base`** (`[1..17, 19, 36]`) | Closed `Q₀ = 2081` (commit `3e174d7`) | **Exact minimal `Q₀ = 2081`** | Yes (`d = 2, 4, 5` SAT at `2080`) | `d = 4` step / `73`-node `×4` mask tree + `d = 5` `20×`-sym static `Trie8` RUP (`150` boxes, `607` steps, `7,382` hints) | `CompositeTightK20.lean` | (`hasLR_u19Lift_ge2081` directly) |
| **`k = 21`** (`20, 21 = 3·7`) | Closed `Q₀ = 7141` (commit `3e174d7`) | **Closed `Q₀ = 7141`** | — | `d = 3` (`4000`) + `d = 7` `42×`-sym static `Trie8` RUP (`1,347` boxes, `80,312` steps, `1,697,848` hints, 16 chunks) | `CompositeTightK21.lean` + `CompositeTightK21/` | `dvd_speedProd_twentyOne_of_rustTightLift` (`Q ≥ 7141`) |

---

## 2. New Structural Result: Prime-Power Interval-Model Collapse (`CompositeTightK18.lean`)

Using `intervalModelBad_diag_shift` from `CompositeTightOrbit.lean`, we prove three general lemmas in `LonelyRunner/Sieve/CompositeTightK18.lean`:

1. **`intervalModelBad_of_mul_right`**: `d₁ * d₂ ∣ K + 1 → IntervalModelBad K Q0 (d₁ * d₂) m → IntervalModelBad K Q0 d₁ m` (reindexing `s ↦ s · d₂`).
2. **`intervalModelBad_of_mul_vec`**: `d₁ * d₂ ∣ K + 1 → IntervalModelBad K Q0 (d₁ * d₂) (fun i => (d₁ : ℤ) * k i) → IntervalModelBad K Q0 d₂ k` (using `(K + 1) / d₂ = d₁ · ((K + 1) / (d₁ * d₂))`).
3. **`diagLift_pow_of_intervalModel_prime`**: If every `k : Fin K → ℤ` satisfying `IntervalModelBad K Q0 p k` is diagonal modulo `p`, then by induction on `e`, every `m` satisfying `IntervalModelBad K Q0 (p ^ e) m` is diagonal modulo `p ^ e` (whenever `p ^ e ∣ K + 1`).

**Mathematical consequence:** The exact minimal interval-model threshold `Q₀(K, p^e)` is identically equal to `Q₀(K, p)` for every prime power `p^e ∣ K + 1`, and the entire `p → p² → … → p^e` step-tree hierarchy collapses to a **single** prime-level `d = p` refutation!

**Application to `k = 18` (`K = 17, N = 18 = 2 · 3²`):**
- Previously, closing `d = 9` at `Q₀ = 2500` required `796 + 2,388 = 3,184` step-tree nodes (and at exact minimal `Q₀ = 1621` would require `2,482 + 7,458 = 9,940` step-tree nodes; Lean previously embedded `Q₀ = 5000`).
- With `diagLift_pow_of_intervalModel_prime` + `diagLift_of_intervalModel_checkZero0MaskTree`, a **single `321`-node `×3`-normalized `TightMaskTree`** (`zero0MaskTree_K17_d3_1621`, `32 KB` file) proves BOTH `diagLift_17_3_ge1621` and `diagLift_17_9_ge1621` with **zero step trees**, sharpening `k = 18` from `Q₀ = 5000` down to exact minimal **`Q₀ = 1621`** (`3.08×` reduction, compiles in `< 5s`).

---

## 3. Exact Minimality & Symmetry-Reduced Tree / RUP Proof Measurements

### Exact Minimality Verification (`cdcl_rup_v2` on `d(d - 1)`-normalized CNF)
Every threshold below was verified **SAT at `Q₀ - 1`** (`rc = 2`) and **UNSAT at `Q₀`** (`rc = 0`):
- `k = 12` (`K = 11`): `d = 2` (`504` SAT, `505` UNSAT), `2 → 4` (`505`), `d = 3` (`504` SAT, `505` UNSAT) → exact minimal **`Q₀ = 505`**.
- `k = 14` (`K = 13`): `d = 2` (`770` SAT, `771` UNSAT), `d = 7` (`770` SAT in `0.033s`, `771` UNSAT in `0.42s`) → exact minimal **`Q₀ = 771`**.
- `k = 15` (`K = 14`): `d = 3` (`900` SAT, `901` UNSAT), `d = 5` (`900` SAT, `901` UNSAT in `0.002s`) → exact minimal **`Q₀ = 901`**.
- `k = 16` (`K = 15`): `d = 2`, `2 → 4`, `4 → 8`, `8 → 16` all exact minimal **`Q₀ = 881`** (`880` SAT, `881` UNSAT).
- `k = 18` (`K = 17`): `d = 2`, `d = 3`, `3 → 9` all exact minimal **`Q₀ = 1621`** (`1620` SAT, `1621` UNSAT).

### Symmetry-Reduced `TightMaskTree` Compression (`k = 12, 15, 18` additions in `scripts/build_tight_tree.py`)

| Case `(K, d, Q₀)` | `TightCertTree` | Unreduced `TightMaskTree` | `×d` `zero0` `TightMaskTree` | `d(d - 1)` `norm` `TightMaskTree` |
| :--- | ---: | ---: | ---: | ---: |
| `K = 11, d = 3, Q₀ = 505` | `1,096` | `723` | `225` | **`184`** (`3.93×` vs mask) |
| `K = 14, d = 3, Q₀ = 901` | `445` | `637` | **`261`** (`2.44×` vs mask) | `265` |
| `K = 17, d = 3, Q₀ = 1621` | `2,482` | `969` | **`321`** (`3.02×` vs mask, `7.73×` vs cert) | `350` |

### New Module Sizes & `lake build` Timings (Apple M5 Max, 18 cores)

| Module(s) | Scope | Source Size | Used Boxes | Active RUP Steps | Total Hints | `lake build` Time |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `CompositeTightK14/` (`D0..D7`, `DB`, `C00..C07`) + `CompositeTightK14.lean` | `k = 14` (`K = 13, d = 7, Q₀ = 771`, 8 chunks) | `6.2 MB` (`4.47 MB` DB + `1.98 MB` hints) | `457` | `28,893` | `429,869` | `~75s` (parallel) |
| `CompositeTightK15.lean` | `k = 15` (`K = 14, d = 5, Q₀ = 901`) | `116 KB` (`760` lines) | `113` | `484` | `6,487` | `~10s` |
| `CompositeTightK18.lean` | Prime-power collapse + `k = 18` (`K = 17, Q₀ = 1621`) | `32 KB` (`600` lines) | — (`321`-node `zero0` mask tree) | — | — | `~5s` |
| `CompositeTightBridge.lean` | Rust tight-lift bridges for ALL `k ∈ {12, 14, 15, 16, 18, 20, 21}` | `12 KB` (`234` lines) | — | — | — | `~3s` |

---

## 4. Verification Log (`lake build` & `#print axioms`)

### Final `lake build` (including downstream runner proofs)
```text
$ lake build LonelyRunner.Sieve.CompositeTightLow LonelyRunner.Sieve.CompositeTightOrbit \
    LonelyRunner.Sieve.CompositeTightBase LonelyRunner.Sieve.CompositeTightRUP \
    LonelyRunner.Sieve.CompositeTightK14 LonelyRunner.Sieve.CompositeTightK15 \
    LonelyRunner.Sieve.CompositeTightK18 LonelyRunner.Sieve.CompositeTightK20 \
    LonelyRunner.Sieve.CompositeTightK21 LonelyRunner.Sieve.CompositeTightBridge \
    LonelyRunner.TwelveRunnersStaged LonelyRunner.ThirteenRunnersW LonelyRunner.FourteenRunnersW
Build completed successfully (18751 jobs).
```
- `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` new `axiom` declarations.

### `#print axioms` Audit (35 Theorems Across `k = 12..21`)
- **All 27 core theorems** (`hypTightH_11_ge505`, `hasLR_tightLift11_ge505`, `diagLift_13_7_ge771`, `hypTightH_13_ge771`, `hasLR_tightLift13_ge771`, `K14.sound_C00`, `K14.sound_C07`, `diagLift_14_5_ge901`, `hypTightH_14_ge901`, `hasLR_tightLift14_ge901`, `hypTightH_15_ge881`, `hasLR_tightLift15_ge881`, `intervalModelBad_of_mul_right`, `intervalModelBad_of_mul_vec`, `diagLift_pow_of_intervalModel_prime`, `diagLift_of_intervalModel_checkZero0MaskTree`, `diagLift_17_3_ge1621`, `diagLift_17_9_ge1621`, `hypTightH_17_ge1621`, `hasLR_tightLift17_ge1621`, `hypTightH_17_ge5000`, `hypTightH_19_ge1901`, `hasLR_tightLift19_ge1901`, `hypTightH_u19_ge2081`, `hasLR_u19Lift_ge2081`, `hypTightH_20_ge7141`, `hasLR_tightLift20_ge7141`) → strictly **`[propext, Classical.choice, Quot.sound]`**.
- **All 8 Rust bridges in `CompositeTightBridge.lean`** (`dvd_speedProd_{twelve,fourteen,fifteen,sixteen,eighteen,eighteen_ge1621,twenty,twentyOne}_of_rustTightLift`) → **`[propext, Classical.choice, rustTightLiftLog_sound, Quot.sound]`** (pre-existing bridge axiom only).

---

## 5. Guardrail Compliance

- **Added / modified owned files in this extension commit**:
  - New: `LonelyRunner/Sieve/CompositeTightK14.lean`, `LonelyRunner/Sieve/CompositeTightK14/{D0..D7,DB,C00..C07}.lean`, `LonelyRunner/Sieve/CompositeTightK15.lean`, `LonelyRunner/Sieve/CompositeTightK18.lean`, `ideas/RESULTS_tight_lift_lean_k12_k21.md`.
  - Modified: `LonelyRunner/Sieve/CompositeTightBridge.lean`, `scripts/build_tight_tree.py`.
- **Preserved verbatim**: `ideas/RESULTS_tight_lift_lean.md`, all pre-existing theorem names/signatures (`hypTightH_11_ge505`, `hypTightH_15_ge881`, `hypTightH_17_ge5000`, `dvd_speedProd_{twelve,sixteen,eighteen}_of_rustTightLift`, etc.), and zero edits to frozen Lean files, `PrimePowerGate.lean`, `StagedCellsW*.lean`, or `tools/`.
