# Workstream 1 Results (`k = 12..21`): Product-Nondivisible Prime-Power Divisibility Gates

**Scope:** Complete extension of Workstream 1 (Product-Nondivisible Prime-Power Rosenfeld Lemma 6 + exact MILP absorption screening + non-tight adversary stress-testing + tight-family `interval_model` & concrete-grid SAT + pure-kernel Lean 4 `ln D` assembly) across **all `k = 12..21`** (`n = 11..20`, `N = 12..21`).
*(The original `k = 20, 21` report [`ideas/RESULTS_pp_gates_k20_k21.md`](RESULTS_pp_gates_k20_k21.md) is preserved verbatim.)*

**Owned artifacts:**
- Lean 4 formalization: [`LonelyRunner/Sieve/PrimePowerGate.lean`](../LonelyRunner/Sieve/PrimePowerGate.lean)
- Reproducible SAT & obstruction verification suite: [`scripts/pp_gate_sat.py`](../scripts/pp_gate_sat.py), [`scripts/cdcl_sat.c`](../scripts/cdcl_sat.c)

---

## Executive Summary (`k = 12..21`)

1. **Sharp classification of obstructed vs. unobstructed prime powers `qᵉ > k` across `k = 12..21`:**
   - **Small primes `q ∈ {2, 3}` (`2⁴ = 16, 2⁵ = 32, 3³ = 27, 3⁴ = 81`) are systematically obstructed** even under product-nondivisible `inBProd` (`¬ qᵉ ∣ speedProd v`), via exact full-level absorption (`mc_0 + 1 + minE(ℓ) ≤ n`), sub-divisor absorption (`d ∣ ℓ`), and small-modulus direct covers. Drop `q ∈ {2, 3}` across all `k = 12..21`.
   - **Standalone `5² = 25` and `7² = 49` are obstructed at small/medium coprime levels `ℓ`** across `k = 12..21` (e.g., `5²` at `k = 12 ℓ = 48`, `k = 13..18 ℓ = k`; `7²` at `k = 12..16, 18, 20, 21`, requiring `ℓ = 256` at `k = 16` and `ℓ = 2048` at `k = 21`).
   - **Cube upgrades `5³ = 125` (`+2 ln 5 = +3.2189` nats, for `k = 12..19`) and `7³ = 343` (`+2 ln 7 = +3.8918` nats, for ALL `k = 12..21`) cleanly clear BOTH absorption AND tight-lift barriers**, subsuming `5² = 25` and `7² = 49` while doubling the logarithmic gain!
   - **All `q²` for `q ∈ {11, 13, 17, 19}` (`q ≤ k`) are 100% unobstructed** across all `k = 12..21`.
2. **Tight-family SAT (`interval_model` + concrete grid `M = d · qᵉ`) closes 100% UNSAT across `k = 12..21`:**
   - For **prime `k ∈ {13, 17, 19}` at `q = k`** (`13² = 169 @ k=13`, `17² = 289 @ k=17`, `19² = 361 @ k=19`): **`0`** tight families `([k-1] \ {j}) ∪ {k·m}` survive level 1 (`1/k²`), and `[1..k-1]` itself dies at `t = k / k² = 1/k`.
   - For **composite `k ∈ {12, 14, 15, 16, 18, 20, 21}`**: **100% UNSAT** in asymptotic `interval_model` across every `q ∈ {7, 11, 13, 17, 19}` (`q < k`), every `m = 1..(q-1)/2`, and every level-1 surviving `7³ = 343` and `5³ = 125` pair.
   - In concrete finite-modulus grid SAT (`M = d · qᵉ` with `gcdExcept + few_except` and CRT unit symmetry): `7³ = 343`, `13² = 169`, `17² = 289`, `19² = 361` close **100% UNSAT** at `d ∈ {2, 3, 4, 5}` across all `k = 12..21`; `11² = 121` closes **100% UNSAT** across all `k = 12..20` (`d = 3/4/5/7`); `5³ = 125` closes **100% UNSAT** at `k = 12..18` (`d = 3/4/6`).
3. **Pure-kernel Lean 4 formalization (`LonelyRunner/Sieve/PrimePowerGate.lean`):**
   - Preserves all pre-existing `n = 10..18` and `k = 20, 21` declarations verbatim and adds three unobstructed bundle tiers (`no7`, `q2_7c`, `5c_7c`), exact `lcm` & `Real.log` bonus identities (`48` theorems), and end-to-end `log_speedProd_k{12..19}_of_ppGates_{q2_7c, 5c_7c}` assembly theorems (`16` theorems).
   - Verified with `lake build LonelyRunner.Sieve.PrimePowerGate LonelyRunner.Sieve.ExtAssembly` (`Build completed successfully (4848 jobs)`, `0` errors, `0` warnings, `0` `sorry`, `0` new `native_decide`) and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
4. **Shortened floor prime lists & `p^{8.5..10.0}` search-cost reductions (`k = 12..21`):**
   - Adds **`+6.29` to `+17.85` nats** over `baseLcm (k - 1)`, dropping **1–3 top primes** at every `k = 12..21` and reducing S6 `baseLcm` Track `G` / `P` floor search cost by **14.5%–49.9%** (`1.17×–2.00×`).

---

## 1. Exact MILP `(mc_0, mc_1)`, `minE(ℓ, N)`, & Obstruction Map (`k = 12..21`)

### 1.1 Exact `mc_0(qᵉ, N)` (`(mc_1)` in parentheses) from HiGHS MILP (`--k12-19-nontight` / `--nontight`)

| `k` (`n`) | `2⁴=16` | `2⁵=32` | `3³=27` | `3⁴=81` | `5²=25` | `5³=125` | `7²=49` | `7³=343` | `11²=121` | `13²=169` | `17²=289` | `19²=361` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **12** (`11`) | 4 (3) | 8 (7) | 5 (4) | 8 (8) | 5 (5) | **9** (9) | 6 (6) | **7*** | **9** (8) | — | — | — |
| **13** (`12`) | 4 (3) | 8 (7) | 5 (4) | 8 (8) | 10 (9) | **9** (9) | 7 (7) | **7*** | **9** (9) | **10** (10) | — | — |
| **14** (`13`) | 4 (3) | 8 (7) | 9 (8) | 8 (8) | 10 (9) | **10** (9) | 7 (7) | **7*** | **10** (10) | **10** (10) | — | — |
| **15** (`14`) | 4 (3) | 8 (7) | 9 (8) | 8 (8) | 10 (9) | **10** (9) | 7 (7) | [9,13] | **10** (10) | **11** (11) | — | — |
| **16** (`15`) | *(base)* | 8 (7) | 9 (8) | 8 (8) | 10 (9) | **11** (10) | 7 (7) | [10,13] | **11** (10) | **12** (11) | — | — |
| **17** (`16`) | *(base)* | 8 (7) | 9 (8) | 9 (9) | 10 (9) | **11** (10) | 11 (10) | [10,14] | **11** (10) | **12** (12) | [10,14] | — |
| **18** (`17`) | *(base)* | 8 (7) | 9 (8) | 9 (9) | 10 (9) | **12** (11) | 11 (10) | [10,14] | **11** (11) | **12** (12) | [10,14] | — |
| **19** (`18`) | *(base)* | 8 (7) | 9 (8) | 9 (9) | 10 (9) | **12** (11) | 11 (10) | [11,14] | **11** (11) | **12** (12) | [11,15] | [11,16] |
| **20** (`19`) | *(base)* | *(obs)* | *(obs)* | *(obs)* | *(obs)* | *(obs@20)* | 11 (10) | [11,14] | **11** (11) | **12** (12) | [11,16] | [11,17] |
| **21** (`20`) | *(base)* | *(obs)* | *(obs)* | *(obs)* | *(obs)* | *(obs@21)* | 11 (10) | [12,14] | **11** (11) | **12** (12) | [12,16] | [12,17] |

*\*Algebraic covers:* `R₃₄₃⁽⁷⁾ = ({±1} + 49·ℤ₇)/±1` (`7` units, max dist `24/343 < 1/14.29`, exact for `k = 12..14`); `R₃₄₃⁽¹⁴⁾ = ({±1, ±2} + 49·ℤ₇)/±1` (`14` units, max dist `16/343 < 1/21.4`, valid for all `k = 15..21`); `R₁₂₁ = ({±1} + 11·ℤ₁₁)/±1` (`11` units, max dist `5/121 < 1/24`, exact for `k = 16..21`).

### 1.2 Exact `minE(ℓ, N)` & Three Non-Tight Obstruction Regimes
Selected exact `minE(ℓ, N)` values (`solve_minE` proper-divisor MILP blocking both `WeightedShiftC2` and `gcdExcept` at every `d ∣ ℓ`):
- `N = 12`: `3→3, 4→3, 6→4, 8→4, 9→4, 12→5, 16→5, 24→5, 36→5, 48→6`
- `N = 13`: `3→3, 4→3, 8→4, 9→4, 12→5, 13→7, 16→5, 24→5, 45→6, 64→6`
- `N = 14`: `4→3, 7→7, 9→4, 12→5, 14→7, 16→5, 18→5, 20→6, 28→7, 105→7`
- `N = 15`: `3→3, 4→3, 8→4, 12→5, 15→6, 16→5, 27→5, 48→6, 60→7`
- `N = 16`: `4→3, 15→6, 16→5, 21→7, 32→6, 48→6, 64→7, 128→7, 256→8`
- `N = 17`: `4→3, 9→4, 12→5, 16→5, 17→9, 24→5, 45→7, 48→6`
- `N = 18`: `4→3, 9→5, 12→5, 18→6, 36→6, 54→7, 64→7, 105→8`
- `N = 19`: `4→3, 12→5, 18→6, 19→10, 27→7, 28→8, 128→8, 147→9`

Non-tight screening (`--k12-19-nontight` + strong sub-divisor/general adversary search) identified **three distinct obstruction mechanisms**, all verified with explicit `0`-witness, `0`-`gcdExcept`, `0`-`WShift`, `v_q < e` tuples:
1. **Full-level absorption (`mc_0(qᵉ, k) + 1 + minE(ℓ, k) ≤ k - 1`):** **26/26** explicit absorption witnesses across `k = 12..19` verified in `--k12-19-nontight` (plus **18/18** for `k = 20, 21` in `--nontight`), ruling out `2⁴ = 16` completely (`k = 12..15`), `2⁵ = 32` through `ℓ = 147` (`k = 19`), `3³ = 27` through `ℓ = 128` (`k = 19`), `5² = 25` through `ℓ = 36`, and `7² = 49` through `ℓ = 128` (`k = 16`) / `ℓ = 256` (`k = 21`).
2. **Sub-divisor absorption (`d ∣ ℓ`, `d < ℓ`) & small-`M` direct covers:** General adversary search caught additional obstructions even when `mc_0 + 1 + minE(ℓ) > n`, e.g.:
   - `k = 12, 7² = 49, ℓ = 12` (`M = 588`): `v = [6, 40, 44, 128, 151, 164, 168, 208, 248, 269, 292]` (8 coordinates `≡ 0 mod 4`, sub-divisor absorption at `d = 4 ∣ 12`!).
   - `k = 12, 5² = 25, ℓ = 48` (`M = 1,200`) and `k = 13, 5² = 25, ℓ = 12, 13` (`M = 300, 325`): explicit verified witnesses.
   - `k = 12..17, 2⁵ = 32` (`ℓ = 9, 15, 21, 25, 45, 17`): explicit verified witnesses at every tested level.
   - `k = 14, 3⁴ = 81, ℓ = 14` (`M = 1,134`): explicit verified witness.
   - `k = 18, 7² = 49, ℓ = 18` (`M = 882`): explicit verified witness.
3. **Clean unobstructed schedule (`best_uncov = 11..262` under strong adversary search; 0 obstructions found):**

| `k` | `5³ = 125` safe `ℓ` | `7³ = 343` safe `ℓ` | `11² = 121` safe `ℓ` | `13² = 169` safe `ℓ` | `17² = 289` safe `ℓ` | `19² = 361` safe `ℓ` |
|---:|---|---|---|---|---|---|
| **12** | `ℓ = 12` (`1,500`) | `ℓ = 12` (`4,116`) | `ℓ = 12` (`1,452`) | — | — | — |
| **13** *(prime)* | `ℓ = 13` (`1,625`) | `ℓ = 13` (`4,459`) | `ℓ = 13` (`1,573`) | `ℓ = 4, 8` (`676..1,352`) | — | — |
| **14** | `ℓ = 14` (`1,750`) | `ℓ = 12, 24` (`4,116..8,232`) | `ℓ = 14` (`1,694`) | `ℓ = 14` (`2,366`) | — | — |
| **15** | `ℓ = 12, 24` (`1,500..3,000`) | `ℓ = 15` (`5,145`) | `ℓ = 15` (`1,815`) | `ℓ = 15` (`2,535`) | — | — |
| **16** | `ℓ = 16` (`2,000`) | `ℓ = 16` (`5,488`) | `ℓ = 16` (`1,936`) | `ℓ = 16` (`2,704`) | — | — |
| **17** *(prime)* | `ℓ = 17` (`2,125`) | `ℓ = 17` (`5,831`) | `ℓ = 17` (`2,057`) | `ℓ = 17` (`2,873`) | `ℓ = 4` (`1,156`) | — |
| **18** | `ℓ = 18` (`2,250`) | `ℓ = 18` (`6,174`) | `ℓ = 18` (`2,178`) | `ℓ = 18` (`3,042`) | `ℓ = 18` (`5,202`) | — |
| **19** *(prime)* | `ℓ = 19` (`2,375`) | `ℓ = 19` (`6,517`) | `ℓ = 19` (`2,299`) | `ℓ = 19` (`3,211`) | `ℓ = 19` (`5,491`) | `ℓ = 4` (`1,444`) |
| **20** | *(obs `ℓ=20`; `q ≥ 7` suite)* | `ℓ = 20` (`6,860`) | `ℓ = 140` (`16,940`) | `ℓ = 28, 35, 140` | `ℓ = 20` (`5,780`) | `ℓ = 20` (`7,220`) |
| **21** | *(obs `ℓ=21`; `q ≥ 7` suite)* | `ℓ = 15, 45, 75` | `ℓ = 63, 147` | `ℓ = 21, 63` | `ℓ = 21` (`6,069`) | `ℓ = 21` (`7,581`) |

---

## 2. Tight-Family SAT Verification (`python3 scripts/pp_gate_sat.py --k12-19-tight`)

1. **Prime `k ∈ {13, 17, 19}` at `q = k` (`169 @ k=13`, `289 @ k=17`, `361 @ k=19`):**
   - Standard `[1..k-1]` is immediately eliminated at level 1 by `t = k / k² = 1/k`.
   - Exhaustive check over all `([k-1] \ {j}) ∪ {k·m}` (`1 ≤ j ≤ k-1`, `1 ≤ m ≤ (k-1)/2`): **0 / 0 / 0** level-1 survivors!
2. **Asymptotic `interval_model` SAT for composite `k ∈ {12, 14, 15, 16, 18}`:**
   - `k = 12` (`d = 3, 4`): `q = 7` (`3/3`), `q = 11` (`5/5`), `5³` pairs `[(1,2),(1,4),(2,12)]` (`3/3`) — **100% UNSAT** (`0.01–0.10s`).
   - `k = 14` (`d = 2, 7`): `q = 7` (`3/3`), `q = 11` (`5/5`), `q = 13` (`6/6`) — **100% UNSAT** (`0.03–1.13s`).
   - `k = 15` (`d = 3, 5`): `q = 7` (`3/3`), `q = 11` (`5/5`), `q = 13` (`6/6`) — **100% UNSAT** (`0.06–0.35s`).
   - `k = 16` (`d = 4`): `q = 7` (`3/3`), `q = 11` (`5/5`), `q = 13` (`6/6`), `7³` pairs `[(1,2),(1,4),(1,6)]` (`3/3`) — **100% UNSAT** (`0.03–0.27s`).
   - `k = 18` (`d = 2, 3, 6`): `q = 7` (`3/3`), `q = 11` (`5/5`), `q = 13` (`6/6`), `q = 17` (`8/8`), `7³` pairs `[(1,2),(1,4),(2,24)]` (`3/3`) — **100% UNSAT** (`0.02–1.29s`).
3. **Concrete Finite-Modulus Grid SAT (`M = d · qᵉ`, `gcdExcept + few_except` + CRT unit symmetry):**
   - `7³ = 343`: **100% UNSAT** at every `k = 12..19` (`d = 3, 4` at `k = 12, 13, 17, 18, 19`; `d = 2, 4` at `k = 14`; `d = 3, 5` at `k = 15`; `d = 4` at `k = 16`; `0.01–0.04s`).
   - `17² = 289`: dies at level 1 (`k = 17`); **100% UNSAT** (`8/8`) at `k = 18, 19` (`d = 3, 4`; `0.06–0.09s`).
   - `13² = 169`: dies at level 1 (`k = 13`); **100% UNSAT** (`6/6`) at `k = 14..19` (`d = 2/3/4/5`; `0.03–0.72s`).
   - `11² = 121`: **100% UNSAT** (`5/5`) at `k = 12, 13` (`d = 3, 4`), `k = 14` (`d = 7`), `k = 15` (`d = 5`), `k = 16, 17, 18` (`d = 4`), `k = 19` (`d = 5`).
   - `5³ = 125`: **100% UNSAT** at `k = 12` (`d = 6`, `3/3` pairs), `k = 13, 15` (`d = 3, 4`), `k = 14` (`d = 4`), `k = 16, 17` (`d = 4`, `(1,1,0)` survivors), `k = 18` (`d = 6`, `5/5` `(1,1,0)` survivors); at `k = 19`, the 5 `(1,1,0)` survivors all have strictly lonely real-line gaps (`≥ 1/1066.2`), well below safe `M = 19 · 125 = 2,375`.

---

## 3. Lean 4 Formalization Summary (`LonelyRunner/Sieve/PrimePowerGate.lean`)

All pre-existing `n = 10..18` and `k = 20, 21` declarations are preserved verbatim. Added for `k = 12..19`:

| `k` (`n`) | `baseLcm n` | `no7` bundle (`×fac`, `+nats`) | `q2_7c` bundle (`×fac`, `+nats`) | `5c_7c` bundle (`×fac`, `+nats`) | End-to-end Lean theorems |
|---:|---:|---|---|---|---|
| **12** (`11`) | `27,720` | `[121]` (`×11`, `+2.40`) | `[343, 121]` (`×539`, `+6.29`) | `[125, 343, 121]` (`×13,475`, `+9.51`) | `log_speedProd_k12_of_ppGates_{q2_7c, 5c_7c}` |
| **13** (`12`) | `360,360` | `[121, 169]` (`×143`, `+4.96`) | `[343, 121, 169]` (`×7,007`, `+8.85`) | `[125, 343, 121, 169]` (`×175,175`, `+12.07`) | `log_speedProd_k13_of_ppGates_{q2_7c, 5c_7c}` |
| **14** (`13`) | `360,360` | `[121, 169]` (`×143`, `+4.96`) | `[343, 121, 169]` (`×7,007`, `+8.85`) | `[125, 343, 121, 169]` (`×175,175`, `+12.07`) | `log_speedProd_k14_of_ppGates_{q2_7c, 5c_7c}` |
| **15** (`14`) | `360,360` | `[121, 169]` (`×143`, `+4.96`) | `[343, 121, 169]` (`×7,007`, `+8.85`) | `[125, 343, 121, 169]` (`×175,175`, `+12.07`) | `log_speedProd_k15_of_ppGates_{q2_7c, 5c_7c}` |
| **16** (`15`) | `720,720` | `[121, 169]` (`×143`, `+4.96`) | `[343, 121, 169]` (`×7,007`, `+8.85`) | `[125, 343, 121, 169]` (`×175,175`, `+12.07`) | `log_speedProd_k16_of_ppGates_{q2_7c, 5c_7c}` |
| **17** (`16`) | `12,252,240` | `[121..289]` (`×2,431`, `+7.80`) | `[343, 121..289]` (`×119,119`, `+11.69`) | `[125, 343, 121..289]` (`×2,977,975`, `+14.91`) | `log_speedProd_k17_of_ppGates_{q2_7c, 5c_7c}` |
| **18** (`17`) | `12,252,240` | `[121..289]` (`×2,431`, `+7.80`) | `[343, 121..289]` (`×119,119`, `+11.69`) | `[125, 343, 121..289]` (`×2,977,975`, `+14.91`) | `log_speedProd_k18_of_ppGates_{q2_7c, 5c_7c}` |
| **19** (`18`) | `232,792,560` | `[121..361]` (`×46,189`, `+10.74`) | `[343, 121..361]` (`×2,263,261`, `+14.63`) | `[125, 343, 121..361]` (`×56,581,525`, `+17.85`) | `log_speedProd_k19_of_ppGates_{q2_7c, 5c_7c}` |
| **20** (`19`) | `232,792,560` | `[121..361]` (`×46,189`, `+10.74`) | `[343, 121..361]` (`×2,263,261`, `+14.63`) | — | `log_speedProd_k20_of_ppGates_{no7, q2, q2_7c}` |
| **21** (`20`) | `232,792,560` | `[121..361]` (`×46,189`, `+10.74`) | `[343, 121..361]` (`×2,263,261`, `+14.63`) | — | `log_speedProd_k21_of_ppGates_{no7, q2, q2_7c}` |

- **`lake build LonelyRunner.Sieve.PrimePowerGate LonelyRunner.Sieve.ExtAssembly`**: `Build completed successfully (4848 jobs)`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`.
- **`#print axioms`** on all 77 audited theorems (all 64 new `k = 12..19` theorems + core + `k = 20, 21`): strictly `[propext, Classical.choice, Quot.sound]`.

---

## 4. Shortened Floor Prime Lists & `p^{8.5..10.0}` Cost Reductions (`k = 12..21`)

All targets are sound `∀ s < j` S6 `baseLcm` Track `G` and Track `P` bounds from [`LonelyRunner/Sieve/BOUNDS.md`](../LonelyRunner/Sieve/BOUNDS.md) (reproducible via `python3 scripts/pp_gate_sat.py --k12-19-prime-lists` and `--prime-lists`).

### 4.1 S6 `baseLcm` Track `G` (`k = 12..21`)

| `k` | S6 Track `G` target | Floor pool | Baseline (`#p`, `p_max`) | `q2_7c` (`#p`, `p_max`, dropped) | `q2_7c` cost cut (`α=8.5..10`) | `5c_7c` (`#p`, `p_max`, dropped) | `5c_7c` cost cut (`α=8.5..10`) |
|---:|---:|---|---|---|---|---|---|
| **12** | `173.7268` | `p > 12` | `38p` (`191`) | `37p` (`181`, `[191]`) | **25.6%–29.4%** | `36p` (`179`, `[181,191]`) | **41.8%–46.6%** |
| | | `B47` | `34p` (`239`) | `33p` (`233`, `[239]`) | **19.3%–21.8%** | `32p` (`229`, `[233,239]`) | **34.8%–38.6%** |
| **13** | `214.5499` | `p > 13` | `45p` (`233`) | `43p` (`227`, `[229,233]`) | **35.8%–39.7%** | `43p` (`227`, `[229,233]`) | **35.8%–39.7%** |
| | | `B167` | `37p` (`383`) | `35p` (`373`, `[379,383]`) | **26.1%–29.5%** | `35p` (`373`, `[379,383]`) | **26.1%–29.5%** |
| **14** | `265.3835` | `p > 14` | `54p` (`281`) | `52p` (`271`, `[277,281]`) | **29.9%–33.4%** | `52p` (`271`, `[277,281]`) | **29.9%–33.4%** |
| | | `B191` | `45p` (`449`) | `43p` (`439`, `[443,449]`) | **21.8%–24.6%** | `43p` (`439`, `[443,449]`) | **21.8%–24.6%** |
| **15** | `314.3662` | `p > 15` | `63p` (`347`) | `61p` (`331`, `[337,347]`) | **32.1%–36.8%** | `60p` (`317`, `[331,337,347]`) | **44.2%–49.9%** |
| | | `B211` | `52p` (`521`) | `51p` (`509`, `[521]`) | **11.4%–13.2%** | `50p` (`503`, `[509,521]`) | **20.7%–23.7%** |
| **16** | `375.3193` | `p > 16` | `73p` (`401`) | `71p` (`389`, `[397,401]`) | **25.1%–28.3%** | `71p` (`389`, `[397,401]`) | **25.1%–28.3%** |
| | | `p ≥ 181` | `62p` (`563`) | `61p` (`557`, `[563]`) | **11.8%–13.7%** | `60p` (`547`, `[557,563]`) | **22.5%–26.1%** |
| **17** | `443.6721` | `p > 17` | `83p` (`463`) | `81p` (`457`, `[461,463]`) | **20.6%–23.2%** | `81p` (`457`, `[461,463]`) | **20.6%–23.2%** |
| | | `p ≥ 257` | `70p` (`683`) | `69p` (`677`, `[683]`) | **8.0%–9.2%** | `68p` (`673`, `[677,683]`) | **15.4%–17.6%** |
| **18** | `516.6089` | `p > 18` | `95p` (`557`) | `93p` (`541`, `[547,557]`) | **22.6%–26.2%** | `92p` (`523`, `[541,547,557]`) | **32.1%–36.9%** |
| | | `p ≥ 257` | `81p` (`761`) | `80p` (`757`, `[761]`) | **7.7%–8.9%** | `79p` (`751`, `[757,761]`) | **15.1%–17.3%** |
| **19** | `597.3011` | `p > 19` | `106p` (`619`) | `104p` (`613`, `[617,619]`) | **16.5%–18.6%** | `104p` (`613`, `[617,619]`) | **16.5%–18.6%** |
| | | `p ≥ 211` | `95p` (`811`) | `92p` (`787`, `[797,809,811]`) | **22.8%–26.3%** | `92p` (`787`, `[797,809,811]`) | **22.8%–26.3%** |
| **20** | `687.8362` | `p≥29\{41,43,61}` | `119p` (`739`) | `116p` (`719`, `[727,733,739]`) | **23.6%–27.0%** | — | — |
| **21** | `789.9294` | `p≥29\{43}` | `135p` (`829`) | `132p` (`821`, `[823,827,829]`) | **20.6%–23.4%** | — | — |

### 4.2 S6 `baseLcm` Track `P` (`k = 12..21`)

| `k` | S6 Track `P` target | Floor pool | Baseline (`#p`, `p_max`) | `q2_7c` (`#p`, `p_max`, dropped) | `q2_7c` cost cut (`α=8.5..10`) | `5c_7c` (`#p`, `p_max`, dropped) | `5c_7c` cost cut (`α=8.5..10`) |
|---:|---:|---|---|---|---|---|---|
| **12** | `177.4459` | `p > 12` / `B47` | `39p` (`193`) / `34p` (`239`) | `38p` (`[193]`) / `33p` (`[239]`) | **21.9–24.6%** / **19.3–21.8%** | `37p` (`[191,193]`) / `33p` (`[239]`) | **41.9–46.8%** / **19.3–21.8%** |
| **13** | `222.9366` | `p > 13` / `B167` | `46p` (`239`) / `38p` (`389`) | `45p` (`[239]`) / `37p` (`[389]`) | **19.3–21.8%** / **13.5–15.3%** | `44p` (`[233,239]`) / `36p` (`[383,389]`) | **34.8–38.6%** / **25.3–28.5%** |
| **14** | `274.5328` | `p > 14` / `B191` | `56p` (`293`) / `46p` (`457`) | `54p` (`[283,293]`) / `45p` (`[457]`) | **28.3–31.7%** / **11.8–13.5%** | `53p` (`[281,283,293]`) / `44p` (`[449,457]`) | **39.6–43.9%** / **22.0–24.9%** |
| **15** | `333.0665` | `p > 15` / `B211` | `66p` (`359`) / `55p` (`547`) | `64p` (`[353,359]`) / `54p` (`[547]`) | **27.4–30.8%** / **11.9–13.9%** | `64p` (`[353,359]`) / `53p` (`[541,547]`) | **27.4–30.8%** / **22.7–26.4%** |
| **16** | `386.2714` | `p > 16` / `p ≥ 181` | `75p` (`419`) / `64p` (`571`) | `73p` (`[409,419]`) / `63p` (`[571]`) | **25.6–29.2%** / **10.5–12.1%** | `73p` (`[409,419]`) / `62p` (`[569,571]`) | **25.6–29.2%** / **20.7–23.7%** |
| **17** | `447.9002` | `p > 17` / `p ≥ 257` | `84p` (`467`) / `71p` (`691`) | `82p` (`[463,467]`) / `69p` (`[683,691]`) | **19.6–21.9%** / **15.5–17.6%** | `81p` (`[461,463,467]`) / `69p` (`[683,691]`) | **28.6–32.0%** / **15.5–17.6%** |
| **18** | `524.6737` | `p > 18` / `p ≥ 257` | `96p` (`563`) / `83p` (`773`) | `94p` (`[557,563]`) / `81p` (`[769,773]`) | **22.5–26.1%** / **14.7–16.8%** | `94p` (`[557,563]`) / `80p` (`[761,769,773]`) | **22.5–26.1%** / **21.3–24.2%** |
| **19** | `610.9581` | `p > 19` / `p ≥ 211` | `108p` (`641`) / `97p` (`823`) | `106p` (`[631,641]`) / `94p` (`[811,821,823]`) | **17.4–19.9%** / **22.1–25.3%** | `106p` (`[631,641]`) / `94p` (`[811,821,823]`) | **17.4–19.9%** / **22.1–25.3%** |
| **20** | `706.2780` | `p≥29\{41,43,61}` | `121p` (`751`) | `119p` (`[743,751]`) | **15.6–17.9%** | — | — |
| **21** | `815.3423` | `p≥29\{43}` | `138p` (`857`) | `136p` (`[853,857]`) | **14.6–16.7%** | — | — |

> [!NOTE]
> **Gate overhead vs. `p_max`:** For all `k ≥ 15` (and on shifted floor pools `B167`/`B191` at `k = 13, 14`), every prime-power modulus `qᵉ ∈ {125, 121, 169, 289, 343, 361}` satisfies `qᵉ < p_max`, giving negligible gate cost (`≤ 0.5%` for `k ≥ 16`, `≤ 0.035%` for `k = 20, 21`). On unshifted `p > k` at `k = 12..14`, `7³ = 343 > p_max` (`191..281`), so `no7` (`[121]` / `[121, 169]`) or `[125, 121, 169]` keeps every gate strictly below `p_max` while `7³ = 343` remains practically cheap on the solver because `inBProd` forces `v₇ ∈ {1, 2}` rather than dense unit tuples.
