# Hardware-Weighted Tail-Prime Portfolio Optimization (`k = 18, 19, 20, 21`)

**Tool:** [`scripts/optimize_tail_portfolio.py`](../scripts/optimize_tail_portfolio.py)  
**Verification:** All 28 key boundary prime lists across `k = 18..21` verified by Lean `LonelyRunner.LinearMetricW.checkPrimeCert` (`native_decide`, zero errors).  
**Cost Model:** Exact integer subset-product knapsack matching `checkPrimeCert` (zero floating-point rounding traps), 2-seed (`79, 373`) `60,000`-probe Knuth scans (`LR_ORDERLY=4 LR_SPLIT_DEPTH=3`), calibrated against `fleet.db` (`k18_fs_finish`) and M5 Max Metal / CUDA `nw12 → nw14` throughput cliff at `p > 768` (`0.73×` nominal; sensitivity sweep `0.72×, 0.73×, 0.77×`).

---

## Executive Summary — Top Recommended Prime Lists & Swaps

| `k` | Target `B` | Clean Credits / Cherries | Recommended Portfolio Action | Tail / Pair Savings | Seed Agreement | `checkPrimeCert` |
|---:|---:|---|---|---:|:---:|:---:|
| **18** | **`466.50`** | `23` (from closed `529`) + 74 done `fs` primes | **Add `{619, 701}`** (`log = 466.5089`, `~12.5h` 1-GPU / `~2.5h` 5-GPU) — beats `(617, 701)` (`13.1h`) and `(653, 659)` (`16.0h`) | **`-21.6%`** vs `(653, 659)` | `[True, True]` | **PASS** |
| **18** | **`465.00`** | `23` (from closed `529`) + 74 done `fs` primes | **Add `{617, 619}`** (`log = 466.3812`, `~10.2h` 1-GPU / `~2.0h` 5-GPU) | **`-36.2%`** vs `(653, 659)` | `[True, True]` | **PASS** |
| **19** | **`542.00` & `540.50`** | `{31,37,53,71,73}` (`±23` from `529`), floor `127 \ {139,229,233}` | **Drop `{631, 647, 653}` → Add `{659, 661, 683}`** (all `nw12`) | **`-10.30%`** of `577..653` (`-30.7%` on swapped 3) | `[True, True]` | **PASS** |
| **20** | **`626.20` & `625.60`** | `{29,37,59,73,79}` (`+31` or `+23`), floor `127` | **Drop `{701, 727}` → Add `{739, 757}`** (stays 100% `nw12`; `+31` or `+23` also drops `733` completely) | **`-7.74%`** (`-8.58%` + drops `733` = **`-17.5%`** net w/ `23` or `31`) | `[True, True]` | **PASS** |
| **20** | **`626.20`** | `{29,37,59,73,79}`, floor `179` / `211` | Floor `179`: **Drop `{761}` → Add `{797}`** (`-2.63%`); Floor `211`: **Drop `{809, 821}` → Add `{839, 859}`** (`-7.59%`, or w/ `+31`: drop `821` + swap `809 → 839`) | **`-2.6%` to `-13.5%`** | `[True, True]` (`179`) | **PASS** |
| **21** | **`725.00`** | `{31,37,41}` + **`23`** (`529`) **or** **`667 = 23·29`** disjunction, floor `127` | Prefix drops `839 → 829`, then **Drop `{821, 823}` → Add `{839, 859}`** (all `nw14`) | **`-13.62%`** of `773..829` (**`-19.40%`** vs no-PP prefix) | Core `[True, True]`* | **PASS** |

*\*On `k = 21` with `+23`/`667`, both seeds agree on `drop {821, 823} → add {839, 859}` and differ only on a marginal `<3%` third swap (`827 → 881` vs `829 → 857`) within `~5.5%` Knuth SE.*

---

## 1. `k = 18` (`D = 12,252,240`, `B = 466.50` & `465.00`)

### 1.1 Exact Baseline & `fleet.db` Calibration
The 74 already-completed (or finishing: `677` at `51/64`) primes in `k18_fs_main`, `k18_fs_hyb`, `k18_fs_finish`, plus closed cherries `{29, 31, 53, 67, 71}` give:
- `used` (`74` primes): `[29, 31, 53, 67, 71, 179, 197, 211, 227, 233, 251] + primes(257..607) + [641, 643, 647, 661, 677, 683]`, `log(D · ∏ used) = 450.39278`.
- Adding the clean `Q`-only prime credit **`23`** from already-closed `k18_fs_pp p = 529` (`512/512` `EMPTY`) raises `log` to **`453.52827`**, requiring an exact remaining integer product of **`≥ 430,188`** for `B = 466.50` (`≥ 95,964` for `B = 465.00`).
- Calibrating our 2-seed Knuth scan (`LR_ORDERLY=4 LR_SPLIT_DEPTH=3`) against the five completed `k18_fs_finish` primes `{641, 643, 647, 661, 683}` in `tools/fleet/fleet.db` gives a tight linear conversion of **`1.725 × 10⁻¹⁰` 1-GPU-s / Knuth-node** (`1.58–1.86 × 10⁻¹⁰`).

### 1.2 Exact 2-Prime Completion Options (`+23` from Closed `529`, 11 Candidate Primes in `613..719`)

| Target `B` | Rank / Role | Pair `(p₁, p₂)` | Exact Product (`≥ need`) | `log(D · ∏)` | 2-Seed Knuth Mean | `seed79` / `seed373` | Est. 1-GPU Wall | vs `(653, 659)` |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| **`466.50`** (`need ≥ 430,188`) | **#1 Cheapest (REC)** | **`(619, 701)`** | `433,919` | `466.50889` | **`2.6118 × 10¹⁴`** | `2.645e14 / 2.579e14` | **`~12.51 h`** | **`-21.6%`** |
| `466.50` | #2 Cheapest | `(617, 701)` | `432,517` | `466.50565` | `2.7328 × 10¹⁴` | `2.711e14 / 2.755e14` | `~13.09 h` | `-18.0%` |
| `466.50` | #3 Cheapest | `(619, 719)` | `445,061` | `466.53424` | `2.8870 × 10¹⁴` | `2.907e14 / 2.867e14` | `~13.83 h` | `-13.3%` |
| `466.50` | #4 Cheapest | `(617, 719)` | `443,623` | `466.53100` | `3.0080 × 10¹⁴` | `2.972e14 / 3.044e14` | `~14.41 h` | `-9.7%` |
| `466.50` | #5 Cheapest | `(659, 701)` | `461,959` | `466.57151` | `3.0434 × 10¹⁴` | `3.073e14 / 3.014e14` | `~14.58 h` | `-8.6%` |
| `466.50` | Lowest Endpoint | `(653, 659)` | `430,327` | `466.50057` | `3.3314 × 10¹⁴` | `3.289e14 / 3.374e14` | `~15.96 h` | baseline |
| **`465.00`** (`need ≥ 95,964`) | **#1 Cheapest (REC)** | **`(617, 619)`** | `381,923` | `466.38125` | **`2.1253 × 10¹⁴`** | `2.128e14 / 2.123e14` | **`~10.18 h`** | **`-36.2%`** |
| `465.00` | #2 Cheapest | `(613, 619)` | `379,447` | `466.37474` | `2.3907 × 10¹⁴` | `2.471e14 / 2.310e14` | `~11.45 h` | `-28.2%` |
| `465.00` | Lowest Endpoint | `(613, 617)` | `378,221` | `466.37151` | `2.5116 × 10¹⁴` | `2.537e14 / 2.487e14` | `~12.03 h` | `-24.6%` |
| `466.50 / 465.00` (no `23`) | #1 Cheapest (3 primes) | `(613, 617, 619)` | `234,118,799` | `469.66412` | `3.5138 × 10¹⁴` | `3.568e14 / 3.460e14` | `~16.84 h` | `+5.5%` |

**Decision:**
- Under current `B = 466.50`, **`(619, 701)`** is the clear winner on both seeds (`-21.6%` vs `(653, 659)` because `653` is a heavy `1.90e14` spike while `619` is only `1.00e14`; `(619, 701)` also beats `(617, 701)` by `4.4%`).
- If the analytic bound tightens to `B = 465.00`, **`(617, 619)`** finishes `k = 18` in **`~10.2` 1-GPU-h** (`~2.0 h` on the 5-PC GPU fleet, saving `~5.8` 1-GPU-h vs `(653, 659)`).

---

## 2. `k = 19` (`D = 232,792,560`, `B = 542.00` & `540.50`)

Fixed primes: closed cherries `{31, 37, 53, 71, 73}` + Hybrid GPU floor `127..576 \ {139, 229, 233}`. Optimization window: `577..709` (all `nw12`, zero width-cliff distortion).

| Target `B` | Clean Credit | Prefix End (`log`) | Exact Optimal Swap | Post-Swap `log` | Window Savings (`577..653`) | Seed Savings (`s79 / s373`) | Seed Agree |
|---:|---|---|---|---|---:|---:|:---:|
| **`542.00`** | none | `653` (`543.3349`) | **Drop `{631, 647, 653}` → Add `{659, 661, 683}`** | `543.4447` | **`-10.30%`** (`-13.15%` of `601..653`) | `-10.28% / -10.32%` | `[True, True]` |
| **`542.00`** | `+23` (`529`) | `653` (`546.4704`) | **Drop `{631, 647, 653}` → Add `{659, 661, 683}`** | `546.5802` | **`-10.30%`** | `-10.28% / -10.32%` | `[True, True]` |
| **`540.50`** | none | `653` (`543.3349`) | **Drop `{631, 647, 653}` → Add `{659, 661, 683}`** | `543.4447` | **`-10.30%`** | `-10.28% / -10.32%` | `[True, True]` |
| **`540.50`** | `+23` (`529`) | `653` (`546.4704`) | **Drop `{631, 647, 653}` → Add `{659, 661, 683}`** | `546.5802` | **`-10.30%`** | `-10.28% / -10.32%` | `[True, True]` |

**Key Structural Note:**
- Because `log(through 647) + ln(23) = 539.9888` is `0.511` nats short of `540.50` (`2.011` nats short of `542.00`), the clean single-prime credit `23` alone cannot drop a full `600+` tail prime at `542.00` or `540.50` (at `540.50`, its `+5.97`-nat surplus suffices to drop one mid-range prime `≤ 389`, or full `23² = 529` / `B ≤ 539.98` drops `653` completely).
- Across all four regimes, **`Drop {631, 647, 653} → Add {659, 661, 683}`** is uniquely optimal on both seeds (`-30.7%` Knuth / `-28.0%` Metal GPU-adj on the 3 swapped primes, avoiding the `647 ≡ 1 mod 19` resonance spike).

---

## 3. `k = 20` (`D = 232,792,560`, `B = 626.20` & `625.60`, Floors `127, 179, 211`)

Fixed cherries: `{29, 37, 59, 73, 79}` (with optional `+31` and/or `+23` from `529`). Tail window: `641..859` from `ideas/k20_validation/tail.csv`. Hardware penalty: `nw12 → nw14` cliff at `p > 768` (`0.73×` nominal; swept across `0.72×, 0.73×, 0.77×`).

| `B` | Floor | Extra Credits | Prefix End (`log`) | Exact Optimal Swap (`73%` cliff) | Post-Swap `log` | Saved (`73%` / `72%` / `77%`) | Adj. Window Nodes (`e15`) | Seed Agree |
|---:|---:|---|---|---|---:|---|---:|:---:|
| **`626.20`** | `127` | none | `733` (`631.2603`) | **Drop `{701, 727}` → Add `{739, 757}`** | `631.3536` | **`-7.74%`** (inv. `72–77%`) | `136.629` | `[True, True]` |
| **`626.20`** | `127` | **`+31`** | **`727`** (`628.0972`) | **Drop `{701, 727}` → Add `{739, 757}`** | `628.1904` | **`-8.58%`** (inv. `72–77%`) | **`122.104`** | `[True, True]` |
| **`626.20`** | `127` | **`+23`** (`529`) | **`727`** (`627.7987`) | **Drop `{701, 727}` → Add `{739, 757}`** | `627.8919` | **`-8.58%`** (inv. `72–77%`) | **`122.104`** | `[True, True]` |
| **`626.20`** | `127` | `+23, +31` | `727` (`631.2327`) | **Drop `{701, 727}` → Add `{739, 757}`** | `631.3259` | **`-8.58%`** (inv. `72–77%`) | `122.104` | `[True, True]` |
| **`625.60`** | `127` | none | `733` (`631.2603`) | **Drop `{701, 727}` → Add `{739, 757}`** | `631.3536` | **`-7.74%`** (inv. `72–77%`) | `136.629` | `[True, True]` |
| **`625.60`** | `127` | **`+31` or `+23`** | **`727`** (`628.097 / 627.799`) | **Drop `{701, 727}` → Add `{739, 757}`** | `628.190 / 627.892` | **`-8.58%`** (inv. `72–77%`) | **`122.104`** | `[True, True]` |
| **`626.20`** | `179` | none / `+31` / `+23` | `773` (`627.641..631.075`) | **Drop `{761}` → Add `{797}`** | `627.687..631.121` | `-2.63%` (`-2.52%` / `-3.04%`) | `289.582` | `[True, True]` |
| **`626.20`** | `211` | none | `821` (`629.6171`) | **Drop `{809, 821}` → Add `{839, 859}`** | `629.6987` | `-7.59%` (`-7.64%` / `-7.39%`) | `474.543` | `[False, True]` |
| **`626.20`** | `211` | **`+31`** | **`811`** (`626.3405`) | **Drop `{809}` → Add `{839}`** | `626.3769` | `-2.62%` (`-2.64%` / `-2.54%`) | **`430.874`** | `[False, True]` |
| **`626.20`** | `211` | **`+23`** (`529`) | `821` (`632.7526`) | **Drop `{787, 809, 811, 821}` → Add `{839, 857, 859}`** | `626.2212` | **`-13.47%`** (`-13.56%` / `-13.13%`) | `444.324` | `[False, True]` |

**Key Takeaways:**
- At **floor `127`** (recommended), **`Drop {701, 727} → Add {739, 757}`** is **100% invariant** across `B ∈ {626.20, 625.60}`, across the entire `nw14` throughput sweep (`72%–77%`), and across both Knuth seeds. Every selected prime stays in **`nw12` (`≤ 768`)**, and adding **either `23` (from `529`) or `31`** eliminates `733` (`14.53e15` nodes) completely — cutting adjusted tail cost from `136.63e15` to `122.10e15` (**`-10.6%`** on top of the swap; **`-17.5%`** vs the `641..733` baseline prefix).
- Adding **both `23` and `31`** at `626.20` or `625.60` leaves `log(through 719) + ln(23·31) = 624.644 < 625.60` (`0.96` nats short of dropping `727`), so **one** of `{23, 31}` captures 100% of the floor-`127` tail reduction.
- At **floor `179`**, the `761` resonance spike (`3.01e16` nodes) is so severe that swapping `761` (`nw12`) for `797` (`nw14`) still wins across the full `72%–77%` sweep.

---

## 4. `k = 21` (`D = 232,792,560`, `B = 725.00`, Floor `127`)

Fixed cherries: `{31, 37, 41}` + Hybrid GPU floor `127..772`. Tail window: `773..887` (all 18 primes lie inside **`nw14` (`769 ≤ p ≤ 896`)**, so Knuth rankings transfer without width-cliff distortion).

| Clean / Disjunction Credit | Effective Multiplier | Prefix End (`log`) | Exact Optimal Swap | Post-Swap `log` | Window Savings (`773..end`) | Opt. Window Nodes (`773..887`) | vs No-PP Prefix |
|---|---|---|---|---:|---:|---:|---:|
| **None** | `1` | `839` (`729.0368`) | **Drop `{821, 823}` → Add `{859, 881}`** | `729.1501` | `-6.99%` (`-8.36%` of `797..839`) | `1.7792 × 10¹⁸` | `-6.99%` |
| **`23`** (from `529 = 23²`) | `× 23` (`+3.1355`) | **`829`** (`725.4401`) | **Drop `{821, 823}` → Add `{839, 859}`** | `725.5046` | **`-13.62%`** | **`1.5418 × 10¹⁸`** | **`-19.40%`** |
| **`23·29 = 667`** (semiprime disj.) | `× min(23, 29) = 23` (`+3.1355`) | **`829`** (`725.4401`) | **Drop `{821, 823}` → Add `{839, 859}`** | `725.5046` | **`-13.62%`** | **`1.5418 × 10¹⁸`** | **`-19.40%`** |
| **`29`** (from `841 = 29²`) | `× 29` (`+3.3673`) | **`829`** (`725.6719`) | **Drop `{821, 823}` → Add `{839, 859}`** | `725.7364` | **`-13.62%`** | **`1.5418 × 10¹⁸`** | **`-19.40%`** |
| **`23` + `29`** (`529` + `841`) | `× 667` (`+6.5028`) | **`829`** (`728.8074`) | **Drop `{821, 823}` → Add `{839, 859}`** | `728.8719` | **`-13.62%`** | **`1.5418 × 10¹⁸`** | **`-19.40%`** |

**Strategic Takeaway:**
- Closing **a single clean credit** — **`529 = 23²`** (`~24d` 3-GPU, `46.5×` ROI) **or** a **`667 = 23·29` semiprime disjunction** (`23 ∤ Q ∨ 29 ∤ Q`, worst-case branch credit `min(23, 29) = 23`) — drops `839` from the prefix (`839 → 829`) and **frees `839` (`1.28e17`, the cheapest prime above `797`) to replace the `821`/`823` spikes (`5.80e17`) alongside `859` (`2.09e17`)**, cutting the entire `773..887` tail by **`-19.40%`** vs the naive prefix (**`-13.34%`** on top of the no-PP swap).
- Adding **`29` from `841`** on top of `23` (`+6.50` nats total) still leaves `728.81 - ln(829) = 722.09 < 725.00` (`2.91` nats short of dropping a second tail prime), so **`841` (`1.25y`) yields zero incremental tail reduction at `B = 725.00` once `529` (or `667`) is closed** unless combined with additional PP gates (`≥ 2.91` nats).

---

## 5. Lean `checkPrimeCert` Verification Summary

All 28 boundary prime lists emitted by `python3 scripts/optimize_tail_portfolio.py --suite --emit-lean-file /tmp/verify_tail_portfolios.lean` were checked with `lake env lean /tmp/verify_tail_portfolios.lean` (**exit code `0`**, `0` warnings/errors), confirming:
- `k = 18`: `(619, 701)`, `(617, 701)`, `(653, 659)` = **`true`** at `466.50`; `(617, 619)` = **`false`** at `466.50` and **`true`** at `465.00`; `(617, 619)` without `23` = **`false`** at `465.00`.
- `k = 19`: all 4 optimal lists (`542.00 / 540.50` × `±23`) = **`true`**.
- `k = 20`: all 14 optimal lists (`626.20 / 625.60`, floors `127 / 179 / 211`, `±31`, `±23`) = **`true`**.
- `k = 21`: all 4 prime-list scenarios (`no_pp`, `+23`, `+29`, `+23,+29`) = **`true`** at `725.00`.
