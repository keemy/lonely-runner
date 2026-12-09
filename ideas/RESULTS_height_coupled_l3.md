# Phase A Falsification & Barrier Report: Height-Coupled Real-Variable `L3` (`k = 18..21`)

**Verdict: NO-GO.** Height-coupled real-variable `L3` (and its sharpened interval-width, directional, measure/`∑ v_i`/`H₀`, multi-runner lacunary, multi-prime `p ∣ v_max`, and `W`-slice couplings) yields **`0.0000` nats** reduction in `log B`, kills **`0`** `W`-slices in `BudgetTablesW17..20`, and eliminates **`0`** top primes across `k = 18..21`. No Lean module (`LonelyRunner/Sieve/HeightCoupledL3.lean`) was written.

**Owned artifacts:**
- Reproducible exact-rational falsification & regime harness: [`scripts/probe_height_coupled_l3.py`](../scripts/probe_height_coupled_l3.py)
- Barrier report: [`ideas/RESULTS_height_coupled_l3.md`](RESULTS_height_coupled_l3.md)

---

## 1. Executive Summary

| Candidate Mechanism | Outcome | Sharpest Refutation / Quantitative Barrier |
|---|---|---|
| **Naive / directional height-coupled `L3`** (`p w ≥ n · max_{i<n} v_i`) coupled with `∏ v_i < e^B` | **NO-GO** | At `k = 18..21`, balanced speeds sit at `v_i ~ e^{B_G/n} = 1.2×10¹³ .. 9.0×10¹⁶`, exceeding top primes `P_max ∈ [571..983]` by `23.6–32.2` nats (`10¹⁰–10¹⁴×`). A balanced adversary has `v_n / v_{n-1} ≈ 1.00 ≪ n` and `w = v_n/p ~ 10¹⁰..10¹⁴`, triggering **0** prime exclusions. |
| **Sharper interval-width bounds** (`w_max(v'; n+1)` beyond `2/(n(n+1) v_max')`) | **BARRIER** | On the tight vector `v' = (1, ..., n-1)`, exact `w_max(v'; n+1) = 1/((n-1)(n+1)) = 1/((n+1) v_max')` — strictly **half** of `2/((n+1) v_max')`, so `v_n = n` swallows `100%` of the interior of every lonely interval (`μ = 0`). Thus **no** interval-width-only criterion can beat `v_n ≥ 2 v_max'` (still vacuous on balanced speeds `v_n / v_{n-1} ≈ 1`). |
| **Measure / `∑ v_i` / `H₀`-based width bounds** (`w_max ≥ μ(L) / ∑ v_i` or `μ(L) > 0`) | **FALSIFIED** | On `v' = (1..17)` (`n = 18, K = 19`), `μ(L) = 0.009178` (`11.5×` below `2/K = 0.1053`), so `μ(L)/∑ v_i = 6.00×10⁻⁵` is **`5.73×` worse** than naive `2/(n(n+1) v_max') = 3.44×10⁻⁴`. Even at the theoretical ceiling `μ(L) ≤ 2/(n+1)`, balanced speeds have `∑ v_i ≈ (n-1) v_max'`, giving at best `O(1/(n² v_max'))` — identical scaling to naive. Moreover, explicit real-time `K = n` counterexamples with `ML(v') ≥ 1/(K-1)`, `p > K`, `v_n = p w > v_max'` cover all `M` positive-measure intervals simultaneously (`L(v; 1/K) = ∅`). |
| **Multi-prime `p ∣ v_max` exclusion** under `D ∣ ∏ v_i < e^B` | **NO-GO** | Distributing `D ≈ e^B` evenly across all `n` coordinates puts `R_i ≈ D^{1/n} ≈ e^{B/n}` on each `v_i` with `v_n / v_{n-1} ≈ 1.00 ≪ n`, giving **0** contradiction and **0** nats. |
| **Coupling lacunary lower bounds into `W`-sliced `totalW(u)`** (`BudgetTablesW17..20`) | **NO-GO** | `v_n < n v_{n-1}` forces `totalW(u) ≥ 0.5023..0.5031` (and full multi-runner lacunary tail `m < (n+1)/2` adds `< 10⁻⁵`); even a hypothetical `v_n < 2 v_{n-1}` gives only `0.6429`. Every `k = 18..21` first slice `W_hi,1 ∈ [1.5625, 2.4375]` (and peak `W ∈ [1.625, 3.938]`) sits far above this: **`0/40, 0/36, 0/17, 0/19` slices killed (`0.0000` nats)**. |

---

## 2. Exact Analysis of Lonely-Interval Width, Directional Refinement, and Measure Barriers

Let `v = (v_1, ..., v_{n-1}, v_n)` with `v_1 < ... < v_{n-1}`, `v' = (v_1, ..., v_{n-1})`, `v_max' = v_{n-1}`, and `K = n + 1`. By `LRC(n)`, `ML(v') ≥ 1/n`, giving strict gap `1/n - 1/(n+1) = 1/(n(n+1))`.

### 2.1 Naive and Directional Interval-Width Bounds
1. **Naive Lipschitz bound:** Around `t_0` with `min_{i<n} ||t_0 v_i|| ≥ 1/n`, each runner `i < n` stays `≥ 1/(n+1)` on `[t_0 - δ, t_0 + δ]` for `δ = 1/(n(n+1) v_max')`, giving `w_max(v'; n+1) ≥ 2/(n(n+1) v_max')`. Runner `v_n` has open bad intervals of length `2/((n+1) v_n)`, so `w_max ≥ 2/((n+1) v_n)` forces a lonely time whenever **`v_n ≥ n · v_max'`**.
2. **Directional refinement:** Splitting `S_- = {i < n : {t_0 v_i} ≤ 1/2}` and `S_+ = {i < n : {t_0 v_i} ≥ 1/2}`, `v_max'` can decrease toward `0` on only one side of `t_0` (for `n ≥ 3`), giving
   $$w_{\max}(v'; n+1) \ge \frac{1}{n(n+1) v_{(n-1)}} + \min\!\left(\frac{n-1}{2(n+1) v_{(n-1)}},\; \frac{1}{n(n+1) v_{(n-2)}}\right).$$
   On balanced speeds (`v_{(n-2)} ≈ v_{(n-1)}`), this collapses asymptotically to the exact same `2/(n(n+1) v_max')` threshold.

### 2.2 Exact Tight-Vector Ceiling & Interior Swallowing (`K = n + 1`)
Verified via exact `fractions.Fraction` bad-interval union in `scripts/probe_height_coupled_l3.py` (§1) for `n = 4..18`:

| `n` | `K` | `#iv` | Exact `w_max(1..n-1; K)` | Naive `2/(n K v_max')` | `w_max / (2/(K v_max'))` | Exact `μ(L)` | `2/K` | `μ(L) / ∑ v_i` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4` | `5` | `4` | `1/15` (`6.67e-2`) | `3.33e-2` | **`0.5000`** | `0.133333` | `0.4000` | `2.22e-2` |
| `6` | `7` | `6` | `1/35` (`2.86e-2`) | `9.52e-3` | **`0.5000`** | `0.057143` | `0.2857` | `3.81e-3` |
| `10` | `11` | `12` | `1/99` (`1.01e-2`) | `2.02e-3` | **`0.5000`** | `0.028860` | `0.1818` | `6.41e-4` |
| `14` | `15` | `12` | `1/195` (`5.13e-3`) | `7.33e-4` | **`0.5000`** | `0.017260` | `0.1333` | `1.90e-4` |
| `17` | `18` | `20` | `1/288` (`3.47e-3`) | `4.08e-4` | **`0.5000`** | `0.022096` | `0.1111` | `1.62e-4` |
| `18` | `19` | `22` | `1/323` (`3.10e-3`) | `3.44e-4` | **`0.5000`** | **`0.009178`** | `0.1053` | **`6.00e-5`** |

Three immediate barriers follow:
1. **Universal `v_n ≥ 2 v_max'` barrier for ANY interval-width-only proof:** Because `w_max(1..n-1; n+1) = 1/((n-1)(n+1)) = 1/((n+1) v_max')`, the condition `w_max ≥ 2/((n+1) v_n)` **cannot hold** unless `v_n ≥ 2 v_max'` (for `v_n = n`, the open bad set `B_n` swallows `100%` of the interior of every interval of `L(1..n-1; n+1)`, leaving only the `φ(n+1)` isolated boundary points `j/(n+1)` with `μ = 0`).
2. **Near-naive sharpness on non-tight `v'`:** Even at `n = 5 (K = 6)`, `v' = [1, 3, 4, 5]` already attains `w_max = 1/40`, only `1.875×` above naive `1/75` (and `1.667×` above the directional bound).
3. **`μ(L) / ∑ v_i` and `H₀` cannot beat naive scaling:** Since `L(v'; K)` has at most `∑_{i<n} v_i` components, the pigeonhole bound `w_max ≥ μ(L) / ∑ v_i` is already **`5.73×` weaker** than naive on `(1..17)` (`6.00×10⁻⁵` vs `3.44×10⁻⁴`). Even if `H₀` or a Riesz-product bound proved `μ(L)` up to the absolute covering ceiling `2/(n+1)`, balanced speeds (`∑ v_i ≈ (n-1) v_max'`) still force `μ(L)/∑ v_i ≤ 2/((n-1)(n+1) v_max')`, recovering only the same `Θ(1/(n² v_max'))` scaling.

### 2.3 Exact Real-Time Counterexamples with `ML(v') ≥ 1/(K-1)`, `v_n = p w > v_max'`, and `L(v; 1/K) = ∅`
To test whether `μ(L) > 0`, multiple lonely intervals, or `p > K` with `v_p = (0,...,0,1)` can eliminate the `v_n < c · v_max'` regime whenever the **exact** strict-gap hypothesis `ML(v') ≥ 1/(K-1)` holds, we verified explicit real-time `K = n` integer vectors with **zero** lonely times on all of `ℝ/ℤ`:

| `K` | `p > K` | `w` | `v_n = p w` | `v'` (`p ∤ v_i`) | Exact `ML(v') ≥ 1/(K-1)` | `v_n / v_max'` | `L(v'; 1/K)` (`#iv`, `w_max`, `μ`) | `L(v; 1/K)` |
|---:|---:|---:|---:|---|---|---:|---|---:|
| `6` | `11` | `1` | `11` | `[2, 5, 6, 8, 10]` | `2/9 = 0.2222 ≥ 1/5` | **`1.100`** | `4` ivs, `w_max = 1/80`, `μ = 1/40` | **`∅`** |
| `6` | `13` | `2` | `26` | `[2, 10, 12, 14, 16]` | `3/13 = 0.2308 ≥ 1/5` | **`1.625`** | `4` ivs, `w_max = 5/504`, `μ = 5/126` | **`∅`** |
| `7` | `13` | `1` | `13` | `[2, 6, 7, 8, 10, 14]` | `2/11 = 0.1818 ≥ 1/6` | `0.929` | `4` ivs, `w_max = 3/392`, `μ = 23/980` | **`∅`** |
| `7` | `11` | `1` | `11` | `[1, 3, 4, 5, 6, 7]` | `2/11 = 0.1818 ≥ 1/6` | **`1.571`** | `2` ivs, `w_max = 3/196`, `μ = 3/98` | **`∅`** |

**Why `μ(L) > 0` fails structurally:** When all `M` lonely intervals of `L(v'; 1/K)` are centered near rational points `a/q`, a single runner `v_n = p w` (with `q ∣ w`, or aligned mod `q`) places its bad intervals directly on top of all `M` intervals simultaneously, achieving `L(v; 1/K) = ∅` whenever `v_n · w_max < 2/K` regardless of `M` or `μ(L) > 0`.

---

## 3. Exact Quantitative Regime Inequalities at `k = 18..21`

Using our Wave 1 (`M = 2048, Q = 256`, `baseLcm`, sound `∀ s < j`) Track `G` bounds `B_G` from [`BOUNDS.md`](../LonelyRunner/Sieve/BOUNDS.md):

| `k` (`n`) | `B_G` (`baseLcm`) | `B_G / n` (`ln v_geo`) | `P_max` (floor / `q2_7c`) | `ln P_q2` | Gap `B_G/n - ln P_q2` | `v_geo / P_q2` | `ln v_max` (`L3` alone) | `ln v_max` (multi-runner lacunary) |
|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `18` (`17`) | `512.40` | `30.14` | `571` / `719` | `6.58` | **`23.56` nats** | `1.71 × 10¹⁰` | `243.67` | `68.56` |
| `19` (`18`) | `592.85` | `32.94` | `643` / `797` | `6.68` | **`26.26` nats** | `2.53 × 10¹¹` | `282.53` | `77.33` |
| `20` (`19`) | `680.97` | `35.84` | `739` / `919` | `6.82` | **`29.02` nats** | `4.00 × 10¹²` | `325.21` | `81.70` |
| `21` (`20`) | `780.73` | `39.04` | `839` / `983` | `6.89` | **`32.15` nats** | `9.14 × 10¹³` | `373.66` | `91.53` |

*Exact inequalities:*
1. **Single-prime `L3` (`v_n = p w`, `p ~ 500..1000`):** Height-coupled `L3` closes only `p w ≥ n · v_{n-1}`. On a balanced counterexample `v_1 ≈ ... ≈ v_n ≈ e^{B_G/n}`, we have `v_n / v_{n-1} ≈ 1.00 ≪ n` and `w = v_n / p ~ 1.7×10¹⁰ .. 9.1×10¹³`. Even if `p` divides `v_max`, `p w ≥ n v_{n-1}` is violated by a factor of `n` (and `p` need not even divide `v_max`). Result: **`0` top primes eliminated**.
2. **Multi-prime `p ∣ v_max` exclusion:** Even when the full sieve modulus `D = baseLcm(n) · ∏_{p ∈ P} p ≈ e^{B_G}` divides `∏_{i=1}^n v_i`, distributing `D` evenly across all `n` coordinates assigns `R_i ≈ D^{1/n} ≈ e^{B_G/n}` to each `v_i`, yielding `v_n / v_{n-1} ≈ 1.00 ≪ n`. Result: **`0` contradiction, `0` nats**.
3. **Max-speed ceiling (`v_n < n v_{n-1}` & multi-runner lacunary tail):** Applying the gap union bound to the top `m` runners (`1 ≤ m < (n+1)/2`) gives
   $$v_{n-m+1} < \frac{(n-m+1)(n+1)}{n+1-2m}\, v_{n-m} \qquad (2 \le m \le \lfloor (n-1)/2 \rfloor), \qquad v_n < n\, v_{n-1}.$$
   Coupled with `∏ v_i < e^{B_G}`, this bounds `ln v_max` by `68.56 .. 91.53` nats (down from `243.67 .. 373.66` for `m = 1` alone), which is a valid *a posteriori* max-speed ceiling (comparable to Malikiosis–Santos–Schymura `~85`), but it does **not** reduce `B_G` itself because `∏ v_i < e^{B_G}` is already achieved at balanced speeds `v_i ≈ e^{B_G/n}` (`ln v_max ≈ 30.1 .. 39.0`).

---

## 4. Exact `W`-Slice Coupling Audit (`totalW(u)` vs `BudgetTablesW17..20`)

In `SchurShapeW.lean`, `u_i = v_i / v_max ∈ (0, 1]` with `u_0 = 1` and `totalW(u) = ∑_{i=0}^{n-1} u_i² / (1 + 2 u_i - u_i²) ∈ [1/2, n/2]`. Any lower bound `u_1 = v_{n-1}/v_n > 1/C` implies `totalW(u) > 1/2 + w(1/C)`. Comparing against the actual `W_hi` slices in `LonelyRunner/Sieve/BudgetTablesW{17..20}.lean`:

| `k` (`n`) | `W_L3` (`u_1 > 1/n`) | `W_lac` (full tail `m < (n+1)/2`) | Hypothetical `W(u_1 > 1/2)` | First slice `W_hi,1` | Binding peak `W` range | Slices eliminated | `Δ log B` |
|---:|---:|---:|---:|---:|---|---:|---:|
| `18` (`17`) | `0.503106` | `0.503114` | `0.642857` | **`1.5625`** | `[1.625, 3.562]` | **`0 / 40`** | **`0.0000`** |
| `19` (`18`) | `0.502786` | `0.502792` | `0.642857` | **`1.6250`** | `[2.062, 3.938]` | **`0 / 36`** | **`0.0000`** |
| `20` (`19`) | `0.502513` | `0.502518` | `0.642857` | **`2.3125`** | `[2.375, 3.500]` | **`0 / 17`** | **`0.0000`** |
| `21` (`20`) | `0.502278` | `0.502282` | `0.642857` | **`2.4375`** | `[3.250, 3.875]` | **`0 / 19`** | **`0.0000`** |

Because `BudgetTablesW17..20` already cover `[1/2, W_hi,1]` in a single coarse non-binding slice (`W_hi,1 ≥ 1.5625`) and the binding `R++` floor lives at `W ∈ [1.625, 3.938]` (moderately balanced speeds), excluding `W ∈ [0.5, 0.5031]` — or even `[0.5, 0.6429]` — eliminates **zero** slices and saves **exactly `0.0000` nats**.

---

## 5. Viable Niche (Not Worth Formalizing for `k = 18..21`)

The only sound theorem surviving falsification is the classical lacunary / multi-runner gap ceiling:
- If `v_n ≥ n · v_{n-1}` (or `v_{n-m+1} ≥ ((n-m+1)(n+1)/(n+1-2m)) v_{n-m}` for any `1 ≤ m < (n+1)/2`), then `v` has a lonely time at `1/(n+1)`.
- Coupled with `∏ v_i < e^{B_G}`, this gives an elementary *a posteriori* upper bound `ln v_max < 68.56 .. 91.53` at `k = 18..21` without Malikiosis–Santos–Schymura.

Because neither `log B` nor any `k = 18..21` sieve prime improves by even `0.001` nats, formalizing this in `LonelyRunner/Sieve/HeightCoupledL3.lean` is **NO-GO**.

---

## 6. Exact Reproduction Commands

```bash
python3 -m py_compile scripts/probe_height_coupled_l3.py
python3 scripts/probe_height_coupled_l3.py
```
