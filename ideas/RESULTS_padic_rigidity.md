# Phase A Falsification & Barrier Report: `p`-adic One-Zero Rigidity (`L3`), Effective Trakulthongchai Rigidity, and Sharper `W` / `C.2` Low-Valuation Lemmas (`k = 17..21`)

**Verdict: NO-GO** on both candidate tracks `(a)` and `(b)`. No Lean module (`LonelyRunner/Sieve/PadicRigidity.lean`) was written.

**Owned artifacts:**
- Reproducible falsification & census harness: [`scripts/probe_padic_rigidity.py`](../scripts/probe_padic_rigidity.py)
- Barrier report: [`ideas/RESULTS_padic_rigidity.md`](RESULTS_padic_rigidity.md)

---

## 1. Executive Summary

We tested both candidate analytic/arithmetic routes against real `lr-solver` survivors (`k = 7..9` at `p = 101..251`; `k = 18..21` at `p = 31..211`, plus existing floor dumps in `ideas/floor/`) and exact rational interval arithmetic (`fractions.Fraction`):

| Track | Candidate Mechanism | Outcome | Sharpest Refutation |
|---|---|---|---|
| **(a1)** | `L3` `p`-adic one-zero rigidity (`v_p = (0,...,0,1)`, `p > K`) via `t_0 + j/p` shifts or Hensel `mod p^e` | **FALSIFIED** | Real-time `K = n` counterexamples (`[2,5,6,8,10,11]` at `p=11`, `[2,6,7,8,10,13,14]` at `p=13`) with `0` witnesses on all of `ℝ/ℤ`; **AND** exact LRC-threshold (`K = n+1`, `p > K`) Hensel `mod p²` one-zero covers with `0` witnesses on `1/p²` for `K = 8, 10, 18, 20, 21`. |
| **(a2)** | Effective Trakulthongchai (`arXiv 2611.38398`) reciprocal-AP spectrum rigidity to exclude non-tight covers uniformly for large `p` or tighten `W`-sliced bounds | **FALSIFIED** | Real `k = 18..21` non-tight survivors (`p = 47..211`) have generic minimal unit-scaled heights `H_min / p = 0.319–0.453` (median `0.370p` at `p = 127, 211`); meanwhile genuine near-tight real vectors keep generating level-1 covers up to `p ~ H/(2δ)`. |
| **(b1)** | Sharper height-free / `D_d`-black-box `W` at the exact boundary `S_d = d` (dyadic ladders `d = 2, 4, 8` and `3`-adic/`5`-adic/`20`-adic families) | **FALSIFIED** | Exact real-time counterexamples with `ML(D_d) > 1/K`, exact `S_d = d`, and `0` lonely times on `ℝ/ℤ` constructed for `d = 2 (K=6)`, `d = 3 (K=6)`, `d = 4 (K=8, S_2=2/2, S_4=4/4)`, and `d = 8 (K=16, S_2=2/2, S_4=4/4, S_8=8/8)`. |
| **(b2)** | `C.2`-style finite-lift collapse on `k = 20, 21` floor-prime low-valuation survivor families (`p ∈ [47..199]`) | **FALSIFIED** | Live `lr-solver` census shows non-tight families saturate `S_d = d` at both dyadic (`ℓ = 16, 32, 48`) and composite (`ℓ = 20`: `k=20, p=61`, `60/60` survivors have `|D_{20}| = 12` covering `ℤ_{61}^*` with `S_5 = 5/5, S_{20} = 20/20`). Unlike the tight orbit `(1..n)`, `|D_d|` covering `ℤ_p^*` lets lifts branch freely instead of collapsing to 1-parameter scalar multiples. |

---

## 2. Track (a1): Falsification of `L3` `p`-adic One-Zero & Hensel `mod p²` Rigidity

### 2.1 Real-Time `K = n` Counterexamples (`v_p = (0, ..., 0, 1)`, `p > K`)

Any `p`-adic one-zero argument (`L3`) that relies solely on:
1. `v_p(v_n) = 1` and `v_p(v_i) = 0` for `1 ≤ i < n` (with `p > K`),
2. `ML(v_1, ..., v_{n-1}) > 1/K` (which holds by LRC on `n-1` runners), and
3. shifted `t_0 + j/p` or Hensel `1/p^e` covering arguments (without using the exact `K = n + 1` LRC gap vs `K = n`),

is refuted by explicit real integer vectors that have **zero lonely times on all of `ℝ/ℤ`** (and hence zero witnesses on `1/p^e` and `t_0 + j/p` for every `e ≥ 1` and every `t_0 ∈ ℝ`):

| `K` | `n` | Prime `p > K` | Exact Vector `v` | `v_p(v)` | Exact `ML(v)` vs `1/K` | Exact `ML(v \ {p})` | Lonely Intervals on `ℝ/ℤ` |
|---:|---:|---:|---|---|---|---:|---:|
| `6` | `6` | `11` | `[2, 5, 6, 8, 10, 11]` | `(0, 0, 0, 0, 0, 1)` | `2/13 ≈ 0.15385 < 1/6` (at `t = 1/13`) | `2/9 ≈ 0.22222 > 1/6` | **`0`** |
| `7` | `7` | `13` | `[2, 6, 7, 8, 10, 13, 14]` | `(0, 0, 0, 0, 0, 0, 1)` | `2/15 ≈ 0.13333 < 1/7` (at `t = 4/15`) | `2/11 ≈ 0.18182 > 1/7` | **`0`** |

### 2.2 Exact LRC-Threshold (`K = n + 1`) Hensel `mod p²` One-Zero Covers (`0` Witnesses on `1/p²`)

Even at the **exact** LRC threshold `K = n + 1` with `p > K`, Hensel `mod p²` one-zero rigidity is **false**: `n - 1` distinct speeds coprime to `p` together with `v_n = p` can cover **100%** of all `p² - 1` nonzero grid points `t = m / p²` (equivalently, all `|S_good| · p` points `(s, j)` where runner `n` is lonely, `‖s/p‖ ≥ 1/K`):

| `K = n + 1` | `n` | `p` (`p²`) | Exact `mod p²` One-Zero Cover `v` (`v_p = (0,...,0,1)`, all distinct `mod p²`) | `1/p²` Witnesses |
|---:|---:|---:|---|---:|
| `8` | `7` | `11` (`121`) | `[1, 3, 4, 5, 6, 7, 11]` | **`0`** |
| `10` | `9` | `13` (`169`) | `[4, 5, 7, 9, 17, 22, 30, 32, 13]` | **`0`** |
| `18` | `17` | `23` (`529`) | `[9, 19, 41, 42, 73, 88, 107, 125, 140, 153, 158, 195, 209, 232, 241, 259, 23]` | **`0`** |
| `20` | `19` | `23` (`529`) | `[5, 12, 47, 74, 82, 83, 106, 129, 130, 152, 153, 154, 165, 177, 211, 218, 235, 259, 23]` | **`0`** |
| `21` | `20` | `23` (`529`) | `[8, 30, 53, 81, 98, 100, 107, 136, 144, 149, 162, 166, 168, 174, 189, 198, 204, 219, 234, 23]` | **`0`** |

Likewise, uncoupled mod-`p` shifted dilates `t_0 + j/p` fail because `(n - 1)` runners at threshold `1/(n + 1)` have covering capacity `(n - 1) · (2⌊(p-1)/(n+1)⌋ + 1) ≈ 1.8p > p` (`399/211` at `K = 21, p = 211`).

**Conclusion for (a1):** No purely `p`-adic / Hensel `mod p²` rigidity lemma can prove `L3`. Any valid proof of `L3` must combine real-variable geometry with the exact `K = n + 1` LRC threshold (making it as hard as a full positive-density fragment of LRC itself).

---

## 3. Track (a2): Falsification of Effective Trakulthongchai (`arXiv 2611.38398`) Rigidity on Real Covers

We measured the minimal unit-scaled height `H_min(u) = min_{s ∈ ℤ_p^*} max_i |s u_i mod_± p|` on real `lr-solver` level-1 and lifted survivors across `k = 7..9` and `k = 18..21`:

| `k` (`n`) | `p` | `ℓ` | Sample | `H_min / p` (min / med / max) | Notes |
|---:|---:|---:|---:|---|---|
| `7` (`6`) | `251` | `1` | `2` | `0.024 / 0.112 / 0.112` | Non-tight lift `H = 28` has `max_w = 0.00204 < 1/251 = 0.00398` |
| `8` (`7`) | `251` | `1` | `14` | `0.028 / 0.120 / 0.255` | Mix of tight-like (`H = 13, max_w = 0`) and higher-height covers (`H = 64`) |
| `18` (`17`) | `47` | `1` | `40` | `0.319 / 0.319 / 0.426` | Generic height (`H = 15..20`) |
| `19` (`18`) | `53` | `1` | `40` | `0.321 / 0.321 / 0.453` | Generic height (`H = 17..24`) |
| `20` (`19`) | `101` | `32` | `40` | `0.416 / 0.416 / 0.416` | Generic height (`H = 42`, dyadic ladders) |
| `20` (`19`) | `127` | `16` | `40` | `0.150 / 0.370 / 0.370` | Generic height (`H = 47`, dyadic ladders) |
| `20` (`19`) | `211` | `16` | `40` | `0.370 / 0.370 / 0.412` | Generic height (`H = 78..87`, dyadic ladders) |
| `21` (`20`) | `127` | `32` | `40` | `0.370 / 0.370 / 0.370` | Generic height (`H = 47`, dyadic ladders) |
| `21` (`20`) | `211` | `32` | `40` | `0.095 / 0.370 / 0.370` | Generic height (`H = 78`, dyadic ladders; tight orbit at `H = 20`) |

**Double barrier:**
1. **Small-height near-tight real vectors** (such as those organized into reciprocal arithmetic progressions by Trakulthongchai) keep producing genuine level-1 covers up to `p ~ H / (2δ)` whenever their lonely interval width `max_w < 1/p`, so no small `P_0` eliminates non-tight level-1 covers.
2. **Non-tight `k = 18..21` survivors at `p ≤ 1000`** are overwhelmingly **not** small-height lifts at all (`H_min / p ≈ 0.37–0.42`), so excluding them uniformly in `p` requires a quantitative Freiman/Bilu/flatness inverse theorem ("level-1 cover mod `p` ⇒ short integer relation"), which is vacuous below `p ~ (2/s)^n ≈ 3×10^6` at `n = 19` (`GEOMETRY_BREAKTHROUGH_ANALYSIS.md` §6b) and gives `0` nats of improvement to `W`-sliced relation-lattice bounds.

---

## 4. Track (b): Floor Survivor Census (`k = 20, 21`) & Falsification of Sharper `W` / `C.2` Family Lemmas

### 4.1 Live `lr-solver` Floor Survivor Census (`p ∈ [31..211]`)

Beyond the previously catalogued dyadic ladders `(0, 0, 1, 2, ..., m-1, m, ..., m)` at `ℓ ∈ {16, 32, 48}` (which sit on `S_2 = 2/2, S_4 = 4/4, S_8 = 8/8`), live `lr-solver` dumps at composite `ℓ = 20` (`[2, 2, 5]`) and `ℓ = 21` (`[3, 7]`) reveal that non-tight survivors systematically saturate Toner's `W` (`S_d = d`) across **both** 2-adic and 5-adic/20-adic moduli:

| `k` (`n`) | `p` | Chain (`ℓ`) | Dominant `gcd(v, ℓ)` Profile | `|D_ℓ|` (`1/p`-wits) | Toner `S_d / d` |
|---:|---:|---|---|---:|---|
| `20` (`19`) | `47` | `2,2,5` (`20`) | `(4×7, 5, 5, 10, 20×9)` (`37/60`) | `9/19` (`10`) | **`S_2 = 2/2, S_4 = 4/4`**, `S_5 = 7/5, S_{20} = 48/20` |
| `20` (`19`) | `53` | `2,2,5` (`20`) | `(1, 1, 2, 4, 4, 5×..., 20)` (`16/60`) | `1/19` (`48`) | **`S_5 = 5/5`**, `S_2 = 12/2, S_{20} = 94/20` |
| `20` (`19`) | `61` | `2,2,5` (`20`) | `(1×5, 5, 5, 20×12)` (**`60/60`**) | `12/19` (**`0`**) | **`S_5 = 5/5, S_{20} = 20/20`**, `S_2 = 7/2, S_{10} = 15/10` |
| `21` (`20`) | `31` | `3,7` (`21`) | `(1×8, 7×..., 21)` (`36/60`) | `1/20` (`28`) | `S_3 = 19/3, S_7 = 8/7, S_{21} = 93/21` (dense mixed) |
| `20/21` | `101..211` | `16, 32, 48` | Dyadic ladder `v_2 = (0,0,1,2,3,...)` | `13..15` (`0` on `89–97%`) | **`S_2 = 2/2, S_4 = 4/4, S_8 = 8/8`**, `S_{16} = 18/16` |

### 4.2 Exact Real-Time Counterexamples to Height-Free `S_d = d` Sharpening of `W`

Toner's Lemma C.3 (`W`, formalized in `LonelyRunner/Sieve/GcdShiftGen.lean`) proves that if `D_d = {i : d | v_i}` has a lonely time at gap `1/K` and `S_d = ∑_{i ∈ E_d} g_i ⌈2d / (K g_i)⌉ < d`, then `v` has a witness.

Can `W` be sharpened to kill the exact equality boundary `S_d = d` (in particular, the dyadic ladders `S_2 = 2/2, S_4 = 4/4, S_8 = 8/8` or 3-adic `S_3 = 3/3`) using only `v mod d` and the fact that `D_d` has a real lonely time (`ML(D_d) > 1/K`)?

**No — provably false.** For every `d ∈ {2, 3, 4, 8}`, there exist explicit finite integer vectors `v = D_d ∪ E_d` where `D_d` has positive-measure lonely intervals (`ML(D_d) > 1/K`), `E_d` sits on the **exact** `S_d = d` boundary (including exact dyadic-ladder valuation profiles `(0, 0, 1)` at `d = 4` and `(0, 0, 1, 2)` at `d = 8`), and yet `v` has **zero lonely times on all of `ℝ/ℤ`** at gap `1/K`:

| `d` | `K` | `n` | `D_d` (`d ∣ v_i`, `#lonely_iv` at `1/K`) | `E_d` (`d ∤ v_i`) | Exact `S_d` | `v` Lonely Intervals at `1/K` |
|---:|---:|---:|---|---|---|---:|
| `2` | `6` | `6` | `[2, 6, 8, 10]` (`ML = 1/5 > 1/6`, `8` iv) | `[5, 11]` (`g = [1, 1]`) | **`S_2 = 2/2`** | **`0`** |
| `3` | `6` | `7` | `[3, 6, 9, 12]` (`ML = 1/5 > 1/6`, `12` iv) | `[1, 4, 5]` (`g = [1, 1, 1]`) | **`S_3 = 3/3`** | **`0`** |
| `4` | `8` | `10` | `[8, 12, 16, 20, 24, 56, 64]` (`ML ≥ 2/15 > 1/8`, `16` iv) | `[2, 7, 9]` (`g = [1, 1, 2]`) | **`S_2 = 2/2, S_4 = 4/4`** | **`0`** |
| `8` | `16` | `24` | `[8, 16, 24, 32, 40, 48, 56, 80, 88, 96, 104, 112, 120, 128, 144, 152, 160, 168, 176, 184]` (`ML ≥ 2/17 > 1/16`, `16` iv) | `[4, 5, 9, 14]` (`g = [1, 1, 2, 4]`) | **`S_2 = 2/2, S_4 = 4/4, S_8 = 8/8`** | **`0`** |

**Why `C.2`-style finite-lift collapse also fails:** In Toner's Prop C.2, lifting the single tight residue class `(1..n) mod p` by `2^j` collapses the survivor set `S_j` to scalar multiples `B · (1..n)`. In contrast, for `k = 20, 21` floor survivors (both dyadic ladders and the `p = 61, ℓ = 20` family), `D_ℓ` (`12–15` speeds) already covers `ℤ_p^*` with `0` `1/p`-witnesses, so each additional `×2` or `×5` lift preserves `D_{cℓ}` covering `ℤ_p^*` while appending one more `E`-runner — causing the survivor tree to grow rather than collapse.

---

## 5. Sharpest Remaining Open Formulation

Both barriers point to the exact same mathematical wall:

1. **For `L3` (top-prime `p`-adic one-zero exclusion):** No mod-`p²` or `D`-black-box argument can succeed. The sharpest remaining open formulation is **height-coupled real-variable `L3`**: given `v = (v_1, ..., v_{n-1}, p w)` with `p > n + 1`, `p ∤ v_1...v_{n-1} w`, and `ML(v_1, ..., v_{n-1}) ≥ 1/n`, use the **strict gap** `1/n - 1/(n+1) = 1/(n(n+1))` together with an upper bound on `max_{i < n} v_i` (which gives a lonely interval `I` of length `≥ 2 / (n(n+1) max_{i < n} v_i)` for `v_1..v_{n-1}`) to force `p w · |I| ≥ 2/(n+1)`, i.e., `p w ≥ n · max_{i < n} v_i`. Because `max_{i < n} v_i` can exceed `p w` in general, this only closes the regime `p w ≥ n · max_{i < n} v_i` (and fails whenever `p w < max_{i < n} v_i`, as in `v = [2, 5, 6, 8, 10, 11]` at `p = 11`).
2. **For `k = 20, 21` floor primes (`p ∈ [47..199]`):** No height-free `S_d = d` sharpening of `W` is true. The sharpest remaining practical levers are:
   - **Band-1 small-modulus tight-lift Lean lemmas** (`k = 20 p = 37`, `k = 21 p = 41`, handled by `@lean-closures`), where `l1_covers = 1` at `ℓ = 1`;
   - **Composite-level `PrimePowerGate` (`5^3, 7^3, q^2`)** and **ceiling-free `W` chains** (`ℓ = 140` for `k = 20`, `ℓ = 63, 147` for `k = 21`) via joint CDCL SAT lifting (`LR_SAT_JOINT`) and GPU/fleet compute, rather than height-free modular `W` sharpenings.

---

## 6. Exact Reproduction Commands

```bash
# 1. Syntax check
python3 -m py_compile scripts/probe_padic_rigidity.py

# 2. Fast verification of all exact counterexamples & height stats (< 2s)
python3 scripts/probe_padic_rigidity.py --sharp

# 3. Full suite including live lr-solver floor census (~35s)
python3 scripts/probe_padic_rigidity.py
```
