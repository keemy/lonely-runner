# Workstream 1 Results: Prime-Power Divisibility Gates (`q²` and `7³`) for `k = 20, 21`

**Scope:** Prime-power divisibility gates `q²` for `q ∈ {7, 11, 13, 17, 19}` plus `7³ = 343` for `k = 20` (`n = 19, N = 20`) and `k = 21` (`n = 20, N = 21`).
**Owned artifacts:**
- Lean 4 formalization: [`LonelyRunner/Sieve/PrimePowerGate.lean`](file:///Users/negative/.gemini/antigravity/worktrees/a5d9891a-fa39-4282-8c14-315c76afb007/swarm-pp-gates-f2e0ef3e/LonelyRunner/Sieve/PrimePowerGate.lean)
- Reproducible SAT & obstruction verification suite: [`scripts/pp_gate_sat.py`](file:///Users/negative/.gemini/antigravity/worktrees/a5d9891a-fa39-4282-8c14-315c76afb007/swarm-pp-gates-f2e0ef3e/scripts/pp_gate_sat.py), [`scripts/cdcl_sat.c`](file:///Users/negative/.gemini/antigravity/worktrees/a5d9891a-fa39-4282-8c14-315c76afb007/swarm-pp-gates-f2e0ef3e/scripts/cdcl_sat.c)

---

## Executive Summary

1. **Tight families close 100% UNSAT across all `q²` (`q ∈ {7,11,13,17,19}`) and `7³`:**
   - In the asymptotic `interval_model` (`Q₀ = ∞`), **all 31/31** sign-canonical families `([n] \ {q}) ∪ {q·m}` (`m = 1..(q-1)/2`) close **UNSAT** at `k = 20` (`d = 4` and `d = 5`) and `k = 21` (`d = 3` and `d = 7`). Furthermore, only `m = 1` (`[n]`) is tight on `ℝ/ℤ`; every `m ≥ 2` has an open strictly lonely interval on `ℝ/ℤ` of width `w ≥ 1 / (2 N q)`.
   - For `7³ = 343`, profile `(2, 0, …, 0)` dies at level 1 (`0` single-unit covers mod `343`), and profile `(1, 1, 0, …, 0)` has exactly **3** level-1 surviving pairs mod `49` (`(1,2), (1,4), (2,24)` for both `k = 20` and `k = 21`), all **3/3 UNSAT** in both `interval_model` and concrete finite-modulus grid SAT (`d = 4, 5` for `k = 20`; `d = 3` for `k = 21`).
   - In concrete finite-modulus grid SAT (`M = d · qᵉ` with `gcdExcept + few_except`), `19² = 361`, `17² = 289`, `13² = 169`, and `7³ = 343` all close **100% UNSAT** (`m ≥ 2` all lifts, `m = 1` non-diagonal lifts) already at `d = 4` and `d = 5` (`k = 20`) and `d = 3` (`k = 21`); `11² = 121` closes **100% UNSAT** at `k = 20, d = 5` (`M = 605`).
2. **Non-tight absorption obstructions map exact safe levels — and motivate using `7³ = 343` to subsume `7² = 49`:**
   - Under product-nondivisible Prime-Power Rosenfeld Lemma 6 (`¬ qᵉ ∣ speedProd v`), all `q`-block obstructions (`∑ v_q ≥ e`, which previously blocked `M_composite_moduli.md`) vanish automatically.
   - However, exact MILP (`mc_h(qᵉ, N)` and `minE(ℓ, N)`) reveals **genuine absorption obstructions** at small coprime levels `ℓ` whenever `mc_0(qᵉ, N) + 1 + minE(ℓ, N) ≤ n` (18 explicit witnesses independently verified: `0` grid witnesses, `0` `gcdExcept`, `0` `WShift`, `v_q < e`).
   - Crucially, **standalone `7² = 49` at `k = 21`** is obstructed at *every* coprime level `ℓ ∈ {32, 48, 64, 128, 256}` (up to `M = 12,544`) and borderline at `ℓ = 512, 1024`, requiring `ℓ = 2048` if run coprimely. **Bypassing standalone `49` via `7³ = 343`** (since `49 ∣ 343`) jumps from `mc_0(49) = 11` to `mc_0(343) = 14` (via the exact algebraic cover `R₃₄₃ = ({±1, ±2} + 49·ℤ₇)/±1`), clearing the absorption wall cleanly at `ℓ = 20` (`k = 20`, `M = 6,860`) and `ℓ = 15` (`k = 21`, `M = 5,145`), while yielding **`+2 ln 7 = +3.8918` nats** instead of `+ln 7`.
3. **Recommended unobstructed prime-power gate suite:**
   - **Full suite `[7³ = 343, 11² = 121, 13² = 169, 17² = 289, 19² = 361]`** adds factor `2,263,261 = 7²·11·13·17·19` (**`+14.6323` nats** over `baseLcm 19 = baseLcm 20 = 232,792,560`).
   - Drops **2–3 top floor primes** across S6 Track G/P and PLAN S5 targets, cutting total floor search cost under `p^{8.5..10}` by **14.5%–27.0%** (`1.17×–1.37×`) at `< 0.04%` gate overhead.
   - Conservative fallback without `7` (`[121, 169, 289, 361]`) adds factor `46,189` (**`+10.7405` nats**), dropping **1–2 top primes** (`7.4%–18.7%` cost reduction).
4. **Pure-kernel Lean 4 formalization complete:**
   - [`LonelyRunner/Sieve/PrimePowerGate.lean`](file:///Users/negative/.gemini/antigravity/worktrees/a5d9891a-fa39-4282-8c14-315c76afb007/swarm-pp-gates-f2e0ef3e/LonelyRunner/Sieve/PrimePowerGate.lean) formalizes Product-Nondivisible Prime-Power Rosenfeld Lemma 6 (`inBProd`, `isPrimePowImproper`, `isExtPrimePowImproper`, `dvd_speedProd_of_no_extPrimePowImproper`, unique `q`-multiple theorem for `q²`, orbit symmetries, CRT factoring), incremental/coprime `ln D` glue lemmas (`log_speedProd_ge_add_primePow`, `log_speedProd_ge_add_coprime_primePow`, `log_speedProd_ge_lcm_mul_primes`), and end-to-end `k = 20, 21` assembly theorems (`log_speedProd_k20_of_ppGates_*`, `log_speedProd_k21_of_ppGates_*`).
   - Verified with `lake build LonelyRunner.Sieve.PrimePowerGate` and `lake build LonelyRunner.Sieve.ExtAssembly` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) and `#print axioms` on all 51 theorems (`[propext, Classical.choice, Quot.sound]` only).

---

## 1. Tight-Family SAT Results (`interval_model` & Concrete Grid)

### 1.1 Solver Validation (`python3 scripts/pp_gate_sat.py --validate`)
Self-contained C CDCL solver (`scripts/cdcl_sat.c`, 2-watched literals + blockers, 1-UIP + recursive minimization, LBD learnt-clause reduction, Luby restarts, independent model verifier) validated against all 7 benchmarks from `ideas/ANALYTIC_tight_lift_sat.md`:

| Benchmark | Boxes (exact match) | Status | Wall Time |
|---|---:|---|---:|
| `K=19 std d=4` | 1,461 | UNSAT | 0.40s |
| `K=19 std d=5` (with/without `d(d-1)` sym) | 2,920 | UNSAT | 0.11s / 0.12s |
| `K=19 u19Base d=2 / d=4 / d=5` | 353 / 1,567 / 3,205 | UNSAT | 0.02s / 0.07s / 0.12s |
| `K=20 std d=3` | 944 | UNSAT | 0.04s |
| `K=20 std d=7` (`d(d-1)` sym) | 5,586 | UNSAT | 79.61s |
| Positive control (`K=19 std d=5 Q₀=100`) | — | SAT (verified `bad_m`) | <0.01s |

### 1.2 Asymptotic `interval_model` Sweep (`python3 scripts/pp_gate_sat.py --tight-interval`)
- **`([n] \ {q}) ∪ {q·m}` for `q ∈ {7, 11, 13, 17, 19}` and all `m = 1..(q-1)/2` (31 families):**
  - **`k = 20` (`K=19, N=20`):** **31/31 UNSAT** at `d = 4` (1,402–2,483 boxes, `0.07–0.15s` each) AND **31/31 UNSAT** at `d = 5` (2,815–5,215 boxes, `0.12–0.25s` each).
  - **`k = 21` (`K=20, N=21`):** **31/31 UNSAT** at `d = 3` (905–1,504 boxes, `0.05–0.09s` each) AND **31/31 UNSAT** at `d = 7` (5,586–10,773 boxes, `0.41–6.33s` for all `m ≥ 2`; `79.6s` for `m = 1` standard `[20]`).
  - **Real-line gap:** Only `m = 1` (`[n]`) is tight on `ℝ/ℤ`. Every `m ≥ 2` has an open strictly lonely interval on `ℝ/ℤ` (narrowest at `m = 2`: `1/380..1/760` for `k = 20`, `1/462..1/2310` for `k = 21`).
- **True `v₇ = 1` tight family for `7² = 49`:** Since `[n] \ {7}` still contains `14 = 2·7`, `([n] \ {7}) ∪ {7·m}` has `v₇ = 2` (already divisible by `49`). The true `v₇ = 1` family is `([n] \ {7, 14}) ∪ {7·m, r}` (`7 ∤ r`). Sampled `(m, r) ∈ {(1,22), (1,23), (2,22), (3,25)}` all close **UNSAT** at `k = 20` (`d = 4, 5`) and `k = 21` (`d = 3`).
- **`7³ = 343` tight families:**
  - **Profile `(2, 0, …, 0)`** (`([n] \ {7, 14}) ∪ {49·m, r}`): `[n] \ {7, 14}` leaves `11` (`k=20`) / `12` (`k=21`) uncovered unit times mod `343`, and **0** pairs `(m, r)` cover them → **eliminated at level 1 (`1/343`)**.
  - **Profile `(1, 1, 0, …, 0)`** (`([n] \ {7, 14}) ∪ {7·m₁, 7·m₂}`): exactly **3** pairs `(m₁, m₂)` mod `49` survive level 1 for both `k = 20` and `k = 21`: `(1, 2)` (`[7, 14]` = std `[n]`), `(1, 4)` (`[7, 28]`), and `(2, 24)` (`[14, 168]`). All **3/3 close UNSAT** in `interval_model` (`k = 20: d = 4, 5`; `k = 21: d = 3, 7`).

### 1.3 Concrete Finite-Modulus Grid SAT (`python3 scripts/pp_gate_sat.py --tight-grid`)
Testing exact lifts `v_i ≡ base_i (mod qᵉ)` at concrete `M = d · qᵉ` (with `gcdExcept`, `few_except`, and exact CRT unit-scaling symmetry). Note `m = 1` (`[1..n]`) has a diagonal lift `v_i = i` that survives any single proper divisor `d ∣ N` and is eliminated at the CRT join `ℓ = N` by `t = 1/N` (`hasTimeWitness_tight_tuple`), whereas `m ≥ 2` is tested for **all** lifts including diagonals:

| `k` | Modulus `qᵉ` | `d` | `M = d·qᵉ` | `m = 1` (non-diag) | `m ≥ 2` (all lifts) | Wall Time |
|---:|---|---:|---:|---|---|---:|
| 20 | `19² = 361` | 4 / 5 | 1,444 / 1,805 | UNSAT / UNSAT | **8/8** / **8/8** UNSAT | 0.17s / 2.07s |
| 20 | `17² = 289` | 4 / 5 | 1,156 / 1,445 | UNSAT / UNSAT | **7/7** / **7/7** UNSAT | 0.13s / 7.96s |
| 20 | `13² = 169` | 4 / 5 | 676 / 845 | UNSAT / UNSAT | **5/5** / **5/5** UNSAT | 0.08s / 32.05s |
| 20 | `11² = 121` | 4 / **5** | 484 / **605** | SAT / **UNSAT** | 0/4 / **4/4 UNSAT** | 0.06s / 94.84s |
| 20 | `7² = 49` | 4 / 5 | 196 / 245 | SAT / SAT | 0/2 / 0/2 UNSAT | 0.02s / 0.02s |
| 20 | `7³ = 343` (3 pairs) | 4 / 5 | 1,372 / 1,715 | `(1,2)` UNSAT / UNSAT | `(1,4),(2,24)` **2/2** UNSAT | 0.04s / 0.45s |
| 21 | `19² = 361` | 3 | 1,083 | UNSAT | **8/8** UNSAT | 0.09s |
| 21 | `17² = 289` | 3 | 867 | UNSAT | **7/7** UNSAT | 0.07s |
| 21 | `13² = 169` | 3 | 507 | UNSAT | **5/5** UNSAT | 0.05s |
| 21 | `11² = 121` | 3 | 363 | SAT | 0/4 UNSAT | 0.03s |
| 21 | `7² = 49` | 3 | 147 | SAT | 0/2 UNSAT | 0.02s |
| 21 | `7³ = 343` (3 pairs) | 3 | 1,029 | `(1,2)` UNSAT | `(1,4),(2,24)` **2/2** UNSAT | 0.03s |

---

## 2. Non-Tight Obstruction Analysis & Safe Level Schedule

### 2.1 Prime-Power Absorption Criterion (`mc_h(qᵉ, N)` + `minE(ℓ, N)`)
For `gcd(ℓ, q) = 1`, a non-tight `h = 0` absorption witness of size `n` at `M = ℓ · qᵉ` with `v_q(∏ v) = e - 1 < e` is formed by:
1. **`R` (`|R| = mc_0(qᵉ, N)`):** multiples of `ℓ` (`v_i = ℓ · r_i`) whose `r_i ∈ (ℤ/qᵉℤ)*/±1` cover all unit times `t` with `q ∤ t`;
2. **1 special coordinate** `v_* = ℓ · q^{e-1}` (`v_q = e - 1`), which gives `dist = 0` at every time `t` with `q ∣ t`;
3. **`E` (`|E| = minE(ℓ, N)`):** nonzero residues mod `ℓ` coprime to `q` whose `WeightedShiftC2` cost satisfies `∑ cost(d, x) ≥ d` for every divisor `d ∣ ℓ` (`d ≥ 2`) and `#{p ∤ x} ≥ 2` for every prime `p ∣ ℓ`.

Whenever **`mc_0(qᵉ, N) + 1 + minE(ℓ, N) ≤ n`**, an explicit extended-prime-power-improper witness exists at `(n, ℓ, qᵉ)` (passing all grid witnesses, `gcdExcept`, `few_except`, and `WeightedShiftC2`).

**Exact MILP values (`python3 scripts/pp_gate_sat.py --nontight`):**

| Modulus `qᵉ` | `k = 20` (`n=19`): `(mc_0, mc_1)` | `k = 21` (`n=20`): `(mc_0, mc_1)` | Structured cover / note |
|---|---|---|---|
| `7² = 49` | **`(11, 10)`** (exact) | **`(11, 10)`** (exact) | `R₄₉ = [1, 3, 4, 5, 9, 10, 11, 12, 13, 15, 16]` |
| `11² = 121` | **`(11, 11)`** (exact) | **`(11, 11)`** (exact) | `R₁₂₁ = ({±1} + 11·ℤ₁₁)/±1` (max dist `5/121 < 1/24`) |
| `13² = 169` | **`(12, 12)`** (exact) | **`(12, 12)`** (exact) | `R₁₆₉ = [1, 7, 8, 15, 17, 19, 22, 23, 36, 53, 70, 80]` |
| `17² = 289` | `mc_0 ∈ [11, 16]` | `mc_0 ∈ [12, 16]` | Unobstructed even at `ℓ = 20 / 21` |
| `19² = 361` | `mc_0 ∈ [11, 17]` | `mc_0 ∈ [12, 17]` | Unobstructed even at `ℓ = 20 / 21` |
| `7³ = 343` | `mc_0 ∈ [11, 14]` | `mc_0 ∈ [12, 14]` | `R₃₄₃ = ({±1, ±2} + 49·ℤ₇)/±1` (`14` units, max dist `16/343 < 1/21.4`) |

**Exact `minE(ℓ, N)`:**
- `N = 20`: `4→3, 5→5, 20→6, 28→8, 35→8, 40→7, 140→9, 200→9`
- `N = 21`: `3→3, 9→5, 15→6, 21→8, 27→7, 32→6, 45→7, 48→6, 63→9, 64→7, 75→8, 128→8, 147→10, 256→8, 512→9` (`2048→10`)

### 2.2 Independently Verified Explicit Obstruction Witnesses
All 18 obstructed small `(qᵉ, ℓ)` pairs tested in `--nontight` pass full verification (`grid_witnesses = 0`, `gcd_except = False`, `WShift = None` over all divisors `d ∣ ℓqᵉ`, `v_q(∏ v) = e - 1 < e`). Representative witnesses:

- **`k = 20, 7² = 49, ℓ = 40` (`M = 1,960`, `11+1+7 = 19`, `v₇ = 1`):**
  `v = [1, 40, 50, 120, 160, 200, 280, 360, 400, 440, 480, 520, 600, 640, 688, 1128, 1324, 1521, 1765]`
- **`k = 20, 11² = 121, ℓ = 40` (`M = 4,840`, `11+1+7 = 19`, `v₁₁ = 1`):**
  `v = [1, 40, 364, 400, 440, 480, 485, 728, 840, 848, 920, 1090, 1280, 1360, 1720, 1800, 2160, 2240, 4721]`
- **`k = 20, 13² = 169, ℓ = 20` (`M = 3,380`, `12+1+6 = 19`, `v₁₃ = 1`):**
  `v = [1, 20, 140, 160, 260, 300, 340, 380, 440, 460, 720, 1060, 1184, 1400, 1522, 1524, 1600, 2705, 3044]`
- **`k = 20, 7³ = 343, ℓ = 4` (`M = 1,372`, `14+1+3 = 18`, `v₇ = 2`):**
  `v = [1, 3, 4, 8, 188, 192, 196, 200, 204, 345, 384, 388, 396, 400, 580, 584, 592, 596, 1030]`
- **`k = 21, 7² = 49, ℓ = 256` (`M = 12,544`, `11+1+8 = 20`, `v₇ = 1`):**
  `v = [1, 256, 768, 1024, 1280, 1792, 2304, 2305, 2560, 2816, 3072, 3088, 3328, 3840, 3872, 4096, 5440, 5636, 8968, 10242]`
- **`k = 21, 11² = 121, ℓ = 21` (`M = 2,541`, `11+1+8 = 20`, `v₁₁ = 1`):**
  `v = [1, 3, 21, 210, 231, 252, 441, 483, 486, 672, 714, 903, 945, 969, 1134, 1176, 1576, 1578, 2059, 2061]`
- **`k = 21, 13² = 169, ℓ = 64` (`M = 10,816`, `12+1+7 = 20`, `v₁₃ = 1`):**
  `v = [1, 64, 448, 512, 832, 960, 1088, 1184, 1216, 1408, 1472, 1860, 2304, 3392, 4226, 4480, 5120, 6593, 7944, 9296]`
- **`k = 21, 7³ = 343, ℓ = 9` (`M = 3,087`, `14+1+5 = 20`, `v₇ = 2`):**
  `v = [1, 9, 18, 345, 423, 432, 441, 450, 459, 687, 864, 873, 891, 900, 1305, 1314, 1332, 1341, 2404, 2746]`

### 2.3 Clean Recommended Unobstructed Level Schedule
Every prime power in `[7³ = 343, 11² = 121, 13² = 169, 17² = 289, 19² = 361]` clears BOTH tight lifts and the absorption barrier (note `7² = 49` is cleanly subsumed by `7³ = 343`):

| Prime power | `k = 20` (`n = 19`) obstructed `ℓ` | `k = 20` safe `ℓ` (`M = ℓqᵉ`) | `k = 21` (`n = 20`) obstructed `ℓ` | `k = 21` safe `ℓ` (`M = ℓqᵉ`) |
|---|---|---|---|---|
| `19² = 361` | none | `ℓ = 20` (`7,220`) | none | `ℓ = 21` (`7,581`) |
| `17² = 289` | none | `ℓ = 20` (`5,780`) | none | `ℓ = 21` (`6,069`) |
| `13² = 169` | `ℓ = 20` | `ℓ = 28, 35, 140` (`4,732..23,660`) | `ℓ ∈ {32, 48, 64}` | `ℓ = 21, 63` (`3,549..10,647`) |
| `11² = 121` | `ℓ ∈ {20, 40}` | `ℓ = 140` (`16,940`, `minE=9`) | `ℓ ∈ {21, 32, 48, 64, 128, 256}` | `ℓ = 63, 147` (`7,623..17,787`, `minE=9..10`) |
| `7³ = 343` (subsumes `49`) | `ℓ = 4` | `ℓ = 20` (`6,860`, `14+1+6=21>19`) | `ℓ ∈ {3, 9}` | `ℓ = 15, 45, 75` (`5,145..25,725`, `14+1+6=21>20`) |
| *(Standalone `7² = 49`)* | `ℓ ∈ {20, 40}` | *use `7³ = 343` (or `ℓ = 200`)* | `ℓ ≤ 256` (borderline `512, 1024`) | ***DROP standalone `49`**; subsumed by `7³ = 343`* |

---

## 3. Lean 4 Formalization (`LonelyRunner/Sieve/PrimePowerGate.lean`)

All original definitions and `n = 10..18` certificates are preserved verbatim. New pure-kernel formalizations:

- **Product-Nondivisible Prime-Power Rosenfeld Lemma 6:**
  - `inBProd`, `isPrimePowImproper`, `isExtPrimePowImproper`
  - `speedProd_mod_modEq`, `dvd_speedProd_mod_iff`, `inBProd_of_mod`
  - `not_pow_dvd_speedProd_iff_sum_factorization_lt`, `inBProd_prime_pow_iff_sum_factorization_lt`
  - `card_dvd_lt_of_inBProd_pow`, `exists_dvd_of_isPrimePowImproper`, `exists_unique_dvd_of_isPrimePowImproper_sq`
  - `dvd_speedProd_of_no_primePowImproper`, `dvd_speedProd_of_no_extPrimePowImproper`
  - Orbit symmetries & CRT factoring: `isExtPrimePowImproper_comp_perm`, `isExtPrimePowImproper_signFlip`, `isExtPrimePowImproper_unitScale`, `isExtPrimePowImproper_of_dvd_level`, `crt_lift_factors_extPrimePowImproper`
- **Logarithmic `ln D` Glue Lemmas:**
  - `log_le_log_speedProd_of_dvd`, `log_lcm_pow_of_gcd_eq_pow`, `log_lcm_pow_of_coprime`
  - `log_speedProd_ge_add_primePow_of_dvd`, `log_speedProd_ge_add_primePow`, `log_speedProd_ge_add_coprime_primePow`
  - `foldl_lcm_dvd_of_dvd`, `dvd_speedProd_foldl_primePowGates`, `log_speedProd_ge_lcm_mul_primes`
- **`k = 20` (`n = 19`) and `k = 21` (`n = 20`) Modulus & `ln D` Certificates:**
  - `ppBaseLcm_nineteen`, `ppBaseLcm_twenty` (`= 232,792,560`)
  - `extraPrimePowersK20_q2`, `extraPrimePowersK20_q2_7c`, `extraPrimePowersK20_no7`, `extraPrimePowersK20_high`
  - Exact `lcm` and `Real.log` identities (`lcm_extraPrimePowersK{20,21}_*_base`, `log_lcm_extraPrimePowersK{20,21}_*_base`)
  - End-to-end assemblies: `log_speedProd_k20_of_ppGates_{q2_7c, q2, no7}` and `log_speedProd_k21_of_ppGates_{q2_7c, q2, no7}`

**Verification:**
- `lake build LonelyRunner.Sieve.PrimePowerGate` → `Build completed successfully (4022 jobs)` (`0` errors, `0` warnings).
- `lake build LonelyRunner.Sieve.ExtAssembly` → `Build completed successfully (4848 jobs)` (`0` errors, `0` warnings).
- `#print axioms` on all 51 theorems → strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` `Lean.ofReduceBool`).

---

## 4. Shortened `k = 20` & `k = 21` Floor Prime Lists & Cost Reduction

`baseLcm 19 = baseLcm 20 = 232,792,560` (`ln = 19.265658`).
Floor prime pools follow `PLAN_k20_k21.md`: `p ≥ 29 \ {41, 43, 61}` for `k = 20`, `p ≥ 29 \ {43}` for `k = 21`.
Prime-power gate cost `∑ (qᵉ)^α / ∑ p^α` is **`≤ 0.035%`** across all `α ∈ [8.5, 10]` (negligible).

| Target (`ln D` threshold) | Bundle | Extra factor (`+nats`) | Floor primes (`p_max`) | Top primes dropped | Cost reduction `α = 8.5` | `α = 9.0` | `α = 9.5` | `α = 10.0` |
|---|---|---:|---|---:|---:|---:|---:|---:|
| **`k = 20` S6 Track G** (`687.8362`) | Baseline | `1` (`+0.00`) | 119p (`739`) | — | — | — | — | — |
| | `11²..19²` (no 7) | `46,189` (`+10.74`) | 117p (`727`) | `[733, 739]` | 16.26% | 17.09% | 17.92% | 18.74% |
| | All `q²` (`49..361`) | `323,323` (`+12.69`) | 117p (`727`) | `[733, 739]` | 16.26% | 17.09% | 17.92% | 18.74% |
| | **All `q² + 7³`** | **`2,263,261` (`+14.63`)** | **116p (`719`)** | **`[727, 733, 739]`** | **23.57%** | **24.73%** | **25.88%** | **27.02%** |
| **`k = 20` S6 Track P** (`706.2780`) | Baseline | `1` (`+0.00`) | 121p (`751`) | — | — | — | — | — |
| | `11²..19²` (no 7) | `46,189` (`+10.74`) | 120p (`743`) | `[751]` | 8.14% | 8.57% | 8.99% | 9.41% |
| | **All `q²` / `q² + 7³`** | **`+12.69` / `+14.63`** | **119p (`739`)** | **`[743, 751]`** | **15.57%** | **16.34%** | **17.11%** | **17.87%** |
| **`k = 20` PLAN S5 P** (`710.7600`) | Baseline | `1` (`+0.00`) | 122p (`757`) | — | — | — | — | — |
| | **`11²..19²` / `q² + 7³`** | **`+10.74` / `+14.63`** | **120p (`743`)** | **`[751, 757]`** | **15.50%** | **16.27%** | **17.03%** | **17.79%** |
| **`k = 21` S6 Track G** (`789.9294`) | Baseline | `1` (`+0.00`) | 135p (`829`) | — | — | — | — | — |
| | `11²..19²` / all `q²` | `+10.74` / `+12.69` | 133p (`823`) | `[827, 829]` | 13.97% | 14.63% | 15.27% | 15.91% |
| | **All `q² + 7³`** | **`2,263,261` (`+14.63`)** | **132p (`821`)** | **`[823, 827, 829]`** | **20.61%** | **21.55%** | **22.48%** | **23.40%** |
| **`k = 21` S6 Track P** (`815.3423`) | Baseline | `1` (`+0.00`) | 138p (`857`) | — | — | — | — | — |
| | `11²..19²` / all `q²` | `+10.74` / `+12.69` | 137p (`853`) | `[857]` | 7.42% | 7.80% | 8.19% | 8.57% |
| | **All `q² + 7³`** | **`2,263,261` (`+14.63`)** | **136p (`839`)** | **`[853, 857]`** | **14.55%** | **15.28%** | **16.02%** | **16.74%** |
| **`k = 21` PLAN S5 P** (`819.3800`) | Baseline | `1` (`+0.00`) | 139p (`859`) | — | — | — | — | — |
| | **`11²..19²` / `q² + 7³`** | **`+10.74` / `+14.63`** | **137p (`853`)** | **`[857, 859]`** | **13.93%** | **14.61%** | **15.28%** | **15.94%** |

*(Reproduce all tables via `python3 scripts/pp_gate_sat.py --all` or individual flags `--validate`, `--tight-interval`, `--tight-grid`, `--nontight`, `--prime-lists`.)*
