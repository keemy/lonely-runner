# Tight-Orbit Threshold (`Q₀`) Search & Pure-Kernel Lean Closures (`ideas/RESULTS_tight_q0.md`)

## 1. Executive Summary

Both Phase B Go gates are cleared, and all single-module pure-kernel theorems are materialized and verified in `LonelyRunner/Sieve/CompositeTightQ0.lean` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]` across all `15/15` public theorems):

| Target | Previous `Q₀` | Exact Minimal `Q₀` | Reduction / Doubling-Level Savings | Pure-Kernel Lean Status (`CompositeTightQ0.lean`) |
| :--- | ---: | ---: | :--- | :--- |
| **`k = 19`** (`K = 18, N = 19` prime) | `343` (`> 18·19`, plus `native_decide` shards `331, 337`) | **`325`** (`18² + 1`, sharp: `324` fails `linPatterns`) | Eliminates `native_decide` shards (`331, 337`); saves **1 full doubling level** in C.2 for **6 primes** (`41, 83, 163, 167, 331, 337`) | **CLOSED** (`linPatterns_of_sq_lt`, `linPatterns_nineteen_ge325`, `c2_tight_orbit_kill_ge325`, `dvd_speedProd_nineteen_of_c2_stage_ge325`, plus unconditional Silver `tight_18_325`: `hypTightH_18_ge325`, `hasLR_tightLift18_ge325`) |
| **`k = 20` std** (`K = 19, N = 20 = 2²·5`) | `1901` | **`1901`** (sharp across ALL `d ∈ {2,4,5,10,20}`) | `1.00×` (obstructed at `1900` across every divisor `d ∣ 20`; not killed by `W`/`few_exc`) | Confirmed sharp (already closed at exact minimal `1901` in `CompositeTightK20.lean`) |
| **`k = 20` `u19Base`** (`[1..17, 19, 36]`) | `2081` | **`2081`** (sharp across ALL `d ∈ {2,4,5,10}`) | `1.00×` (obstructed at `2080` across every divisor via `e₁₁`) | Confirmed sharp (already closed at exact minimal `2081` in `CompositeTightK20.lean`) |
| **`k = 21` std** (`K = 20, N = 21 = 3·7`) | `7141` (`d = 3`: `4000`, `d = 7`: `7141`) | **`2311`** (sharp across ALL `d ∈ {3, 7, 21}`) | **`3.09×` reduction** (`log₂(7141/2311) = 1.63` levels; saves **1–2 full doubling levels** in `lr-solver`/`lr_hybrid`/`lr_tree_pure`) | **`d = 3` CLOSED** (`diagLift_20_3_ge2311`, `635`-node `×6`-norm `TightMaskTree`) + parametric **`hypTightH_20_of_d7_ge2311`** / **`hasLR_tightLift20_of_d7_ge2311`**; `d = 7` verified UNSAT + trimmed RUP (`182,245` steps, ready for multi-file parallel chunking) |

---

## 2. Phase A Computational Search (`scripts/search_tight_q0.py`)

### 2.1 `k = 19` (`K = 18, N = 19` prime): Exact Minimal `Q₀ = 325`
- **Root cause of the old `342` cutoff:** `LinPatternsBound.linPatterns_of_mul_lt` assumed `(K - 1) * K < p` (`p > 342`), forcing `LinPatternsNineteen.lean` to add `native_decide` shards for `p = 331, 337` and leaving composite C.2 moduli `325 ≤ M ≤ 342` uncovered.
- **Exact threshold:** In `linPattern_ceil`, the remainder bound `δ * j ≤ (K - 1)²` only requires **`(K - 1)² < p`** (`324 < p`, i.e., `p ≥ 325`), and `ceilDiv_lt` only requires `K - 1 < p`.
- **Sharpness:** Exhaustive check in `[280, 350]` confirms `Q = 324` fails `linPatterns` (`missing = [1]`), while **every** integer `Q ≥ 325` passes the constructive ceil formula `r = (a * Q + 18) / 19`.
- **C.2 Doubling-Level Savings (`Q₀: 343 → 325`):** Saves 1 full binary-lift level for **6 primes**:
  - `p = 41`: `16p = 656 → 8p = 328`
  - `p = 83`: `8p = 664 → 4p = 332`
  - `p = 163`: `4p = 652 → 2p = 326`
  - `p = 167`: `4p = 668 → 2p = 334`
  - `p = 331`: `2p = 662 → 1p = 331` (and eliminates `native_decide` shard `P331`)
  - `p = 337`: `2p = 674 → 1p = 337` (and eliminates `native_decide` shard `P337`)
- **Unconditional Silver `tight_18_325` (no coprimality `Nat.Coprime Q 19` needed):** Combining `LonelyRunner.prop41` over `𝔽_N` (`N = K + 1` prime) with the direct grid time `T = a * Q + δ` (`δ = (s - a * Q) % N ∈ {0, …, K}`) gives error `0 ≤ δ * (i + 1) / (N * Q) ≤ K² / (N * Q) < 1 / N` for ALL `Q > K²`, closing `HypTightH K Q` and `HasLR v` for every prime `K + 1 ≥ 3` and every `Q ≥ K² + 1` (prime or composite, coprime to `K + 1` or not).

### 2.2 `k = 20` (`K = 19, N = 20 = 2² · 5`): Sharp Multi-Modulus Obstructions
Exhaustive binary search over all maximal breakpoint-free intervals (`2,400` intervals for std `(1..19)`, `2,640` for `u19Base = [1..17, 19, 36]`) using `cdcl_sat` across every divisor `d ∣ 20`:

| Base | Divisor `d` | Boxes at `Q₀ - 1` | Boxes at `Q₀` | Exact Minimal `Q₀` | Explicit SAT Witness at `Q₀ - 1` |
| :--- | ---: | ---: | ---: | ---: | :--- |
| std `(1..19)` | `2` | `150` | `156` | **`1901`** | `e₁₇` (single perturbation at `u₁₇ = 18`) |
| std `(1..19)` | `4` | `506` | `548` | **`1901`** | `3·e₁₇` |
| std `(1..19)` | `5` | `660` | `700` | **`1901`** | `e₁₇` |
| std `(1..19)` | `10` | `1,500` | `1,586` | **`1901`** | `5·(e₁₁ + e₁₇)` |
| std `(1..19)` | `20` | `3,456` | `3,738` | **`1901`** | `10·(e₁₁ + e₁₇)` |
| `u19Base` | `2` | `182` | `186` | **`2081`** | `e₁₁` (single perturbation at `u₁₁ = 12`) |
| `u19Base` | `4` | `624` | `652` | **`2081`** | `e₁₁` |
| `u19Base` | `5` | `870` | `910` | **`2081`** | `e₁₁` |
| `u19Base` | `10` | `1,982` | `2,066` | **`2081`** | `7·e₁₁` |

- **Obstruction analysis:** For `k = 20` std, `m = 10·(e₁₁ + e₁₇)` mod `20` leaves every coordinate's residue mod `2` and mod `5` completely unchanged (`10` odd coordinates, `16` non-multiples of `5`), so neither `few_exc` nor Toner Lemma C.3 (`hasWeightedShift`) prunes it. Thus `Q₀ = 1901` (std) and `Q₀ = 2081` (`u19Base`) are **mathematically exact minimal** across the entire multi-modulus interval-model hierarchy (`d ∈ {2, 4, 5, 10, 20}`).

### 2.3 `k = 21` (`K = 20, N = 21 = 3 · 7`): `3.09×` Reduction (`7141 → 2311`)
Binary search across all `2,688` maximal breakpoint-free intervals for `K = 20` std `(1..20)`:

| Divisor `d` | Previous `Q₀` | Exact Minimal `Q₀` | Reduction | SAT at `2310` | UNSAT at `2311` | Critical Killing Interval |
| :--- | ---: | ---: | ---: | :--- | :--- | :--- |
| `d = 3` | `4000` | **`2311`** | **`1.73×`** | `e₆` (`426` boxes, `0.004s`) | `465` boxes (`0.004s`) | `[29/210, 32/231]` (width `1/2310`) |
| `d = 7` | `7141` | **`2311`** | **`3.09×`** | `e₆` (`1,442` boxes, `0.005s`) | `1,533` boxes (`5.17s`) | `[29/210, 32/231]` (width `1/2310`) |
| `d = 21` | — | **`2311`** | — | `v·e₆` (`v ∈ {1, 3, 7}`) | killed at `2311` | `[29/210, 32/231]` (width `1/2310`) |

- **Doubling-level savings:** `log₂(7141 / 2311) = 1.63` levels. Every `k = 21` prime `p` whose tight-orbit binary-lift modulus `2^j * p` falls in `[2311, 7140]` saves **1–2 full doubling levels** (e.g., Band-1 `p = 41`: `2^8 · 41 = 10496 → 2^6 · 41 = 2624`, saving **2 full doubling levels**!).
- **Certificate structure:**
  - `d = 3` at `Q₀ = 2311`: **`635`-node** `×6`-normalized `TightMaskTree` (`normMaskTrees_20_3_2311`, `656` lines) — formalized directly in `LonelyRunner/Sieve/CompositeTightQ0.lean` (`diagLift_20_3_ge2311`, compiles in `~11s`).
  - `d = 7` at `Q₀ = 2311`: Independently forward-verified trimmed RUP refutation (`586/1,533` used boxes, `182,245` active RUP steps, `3,790,267` hints). Because `K = 20, d = 7` RUP verification requires ~16–32 parallel Lean chunk modules (identical to `CompositeTightK21/{D0..D7,DB,C00..C15}.lean`, which holds `80,312` steps across `25` files) and this worktree strictly owns the single Lean file `CompositeTightQ0.lean`, `CompositeTightQ0.lean` exposes `hypTightH_20_of_d7_ge2311` and `hasLR_tightLift20_of_d7_ge2311` ready to plug in a parallel-chunked `d = 7` RUP module in a dedicated multi-file PR.

---

## 3. Lean 4 Verification Log (`lake build` & `#print axioms`)

### Build Verification
```text
$ lake build LonelyRunner.Sieve.CompositeTightQ0
Build completed successfully (18338 jobs).
```
- `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` new axioms.

### `#print axioms` Audit (`15 / 15` Public Theorems)
Every public theorem in `LonelyRunner.Sieve.CompositeTightQ0` depends **strictly** on `[propext, Classical.choice, Quot.sound]`:
- `ceilDiv_lt_of_pred_lt`, `linPattern_ceil_of_sq_lt`, `linPatterns_of_sq_lt`, `linPatterns_nineteen_ge325`
- `tight_lifts_extProper_coprime_of_sq_lt`, `c2_tight_orbit_kill_ge325`, `no_stageImproper_nineteen_of_c2_stage_ge325`, `dvd_speedProd_nineteen_of_c2_stage_ge325`
- `diagLift_prime_of_sq_lt`, `hypTightH_prime_of_sq_lt`, `hypTightH_18_ge325`, `hasLR_tightLift18_ge325`
- `diagLift_20_3_ge2311`, `hypTightH_20_of_d7_ge2311`, `hasLR_tightLift20_of_d7_ge2311`

---

## 4. Guardrail Compliance

- **Strictly owned files modified/created (3 files only):**
  - `LonelyRunner/Sieve/CompositeTightQ0.lean`
  - `scripts/search_tight_q0.py`
  - `ideas/RESULTS_tight_q0.md`
- **Zero edits** to any frozen or out-of-scope file (`FastSieve.lean`, `FastGenum.lean`, `ProductBound.lean`, `ZonotopeKannan.lean`, `ProductBoundQ.lean`, `CompositeTightOrbit.lean`, `CompositeTightK20.lean`, `CompositeTightK21.lean`, `WeightedShiftC2.lean`, `LinPatternsNineteen.lean`).
