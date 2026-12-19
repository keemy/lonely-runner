# Wave N3-W2 Stage-2 PDD Pinch Diagnostic (`k = 21` & `k = 19`)

## Executive Summary

**Neither pinch is an RPP bottleneck, so `Rank3DeepShiftN3` (`9758291`) alone does NOT clear either pinch.** In both cases, `.ign` RPP already has `-19` to `-147` nats of headroom below the round goal.

**Both pinches are 100% cleared with ZERO Lean kernel changes** by **4 surgical pure-Rust upgrades** in `tools/n2synth/src/{hw_rpp,stage2,solver}.rs` (verified end-to-end with 100% exact rational `BigRat` certificates matching `QuarticBoostN2Fusion` / `QuarticN3Kernel`):

1. **Pinch 1 (`k = 21`, `K21_V6`, `D_0`, `--mode n3`, `874 -> 873.5`, `W in [2.47, 2.51]`):**
   - **Cleared at `B_target = 702.0` AND `B_target = 699.0`: `67/67` cells PASS** (`worst_b = 873.162 <= 873.4`, unsplit on `[2.47, 2.51]`).
2. **Pinch 2 (`k = 19`, `K19_V6`, `--d-pp 512,243`, `--mode n3`, `570 -> 569.5`, `reg[8,10,11]`):**
   - **Cleared at `B_target = 532.0` AND `B_target = 529.5`: all 3 regions `reg[8, 10, 11]` PASS** through the full telescoping `s = 6` `WTailLayerN3` cascade + terminal layer.

---

## 1. Pinch 1: `k = 21` (`K21_V6`, `D_0`, `--mode n3`) at `874 -> 873.5`, `W in [2.47, 2.51]`

### Exact Failing Cell, Witness Branch, and Class Sizes
- **Failing cell:** `r = 6, a = 20, d = 23105, s_max = 0` (the sole failing cell out of 67 once float bisection is raised from 7 to 10 steps; at `7` steps `B_target = 702.0` also stalls on this cell at `873.663`).
- **RPP headroom:** `top_b(Vor2D) = 726.342`, `top_b(Hkz3) = 727.037` (`-147` nats below `goal = 873.4`). **`Rank3DeepShiftN3` (`9758291`) has zero effect here.**
- **Stalled state (`B_target = 699.0`, `D_0 = 232,792,560`, `log_nq = 679.684`):**
  - Stock `Vor2D` (`7` bisect steps): `b_end = 875.074` (`+1.67` nats over `873.4`).
  - Stock `Vor2D` (`10` bisect steps): `b_end = 874.046` (`+0.65` nats over `873.4`).
  - Stock `Hkz3` (`10` bisect steps): `b_end = 878.238` (`+4.84` nats over `873.4`).
- **Binding witness branch & class sizes (`j = 2..13`):**
  - Every blocked level has small `rho = 0.0001..0.030` and `x_max = rho * W_hi <= 0.074 << 0.5`:
    - `j = 2`: `k = 14` (`d_eff = dmax = 72`, `rho = 0.0045`, `x = 0.011`)
    - `j = 3`: `k = 13` (`d_eff = dmax = 1440`, `rho = 0.0021`, `x = 0.005`)
    - `j = 4`: `k = 12` (`d_eff = dmax = 46080`, `rho = 0.0034`, `x = 0.008`)
    - `j = 6`: `k = 11` (`d_eff = gp-1 = 55,107,996`, `rho = 0.0050`, `x = 0.013`)
    - `j = 7`: `k = 10` (`d_eff = gp-1 = 399,346,218`, `rho = 0.0018`, `x = 0.005`)
    - `j = 8`: `k = 9` (`d_eff = gp-1 = 4.75e9`, `rho = 0.0022`, `x = 0.005`)
    - `j = 9`: `k = 8` (`d_eff = gp-1 = 1.15e11`, `rho = 0.0121`, `x = 0.030`)
    - `j = 11`: `k = 7` (`d_eff = gp-1 = 7.98e12`, `rho = 0.0035`, `x = 0.009`)
    - `j = 13`: `k = 6` (`d_eff = gp-1 = 3.04e15`, `rho = 0.0295`, `x = 0.074`)
  - **Branch A (`k_0 in C`)** is trivially closed (`.rhoLtHalf`, `x_max < 0.5`).
  - **Branch B (`k_0 notin C`) Boost** fails (`brB = false`), leaving **Coupled `Lagrange-(C, E')`** (`checkStage2LagrangeCoupledNotMemCQ`) as the sole closing witness.

### Exact Root Causes (Pure Synthesizer Precision Loss — Zero Kernel Weakness!)
1. **Coarse `7`-step float bisection (`tools/n2synth/src/solver.rs:2907`):** Increasing `7 -> 10` steps alone drops `r=6 d=23105` by `-0.90` to `-1.03` nats (`873.663 -> 872.764` **PASS** at `B_target = 702.0`; `875.074 -> 874.046` at `B_target = 699.0`).
2. **Coarse `10^0.5 = 3.162x` `mu_c` grid in `coupled_lagrange_log_f` / `synthesize_lagrange_coupled_cert` (`tools/n2synth/src/stage2.rs:2008,2092`):** Using `tbl.c_tab` instead of a `mu_opt`-centered grid (`mu_opt = k / (rho * W_mid)`) loses `0.66..1.99` nats on `k = 6..11`. (Note: per-`r_c` multi-tier `mu` gives `0.000` additional gain over single-`(mu_c, mu_e)` coupled on this pinch; `W`-splitting `[2.47, 2.51]` to `[2.47, 2.49] + [2.49, 2.51]` only saves `0.07` nats and still fails stock.)
3. **Coarse `eff_den = 128` & `1005/1000` rounding in `synthesize_lagrange_min_cert` / `synthesize_lagrange_mout_cert` (`tools/n2synth/src/hw_rpp.rs:468,523,536,593`):**
   - For `mu_c ~ 10^4..10^5`, `t_in ~ 0.33`, so `1/eff_den = 1/128` inflates `(t_r / t_l)^8` by **+21% per coordinate** (`+0.95` nats in `B`), and `1005/1000` adds another `+0.5%` per coordinate (`+0.05` nats in `B`)!
   - Upgrading `eff_den` (`128 -> 2048`, `256 -> 4096`, `10^(p+1)` for `mu > 1e8`), `k_exp` (`2/4/8/12 -> 4/6/10/14`), and `1005/1000 -> 10005/10000` recovers the full coupled-Lagrange gain in exact rational certificates.
4. **Note on `--d512` / `--d-pp` for `k = 21`:** Increasing `D_base` via higher prime powers **hurts** Stage-2 PDD because `log_neff(k) = (B_target - 0.05) - pdd_loss[k]`: `--d512` raises `pdd_loss[11]` from `3.178` to `6.644` (`-3.47` nats on `log_neff`, raising `gp(11)` from `55.1M` to `77.9M`). Keeping `D_0` is strictly better for Pinch 1.

### Verification (Exact Rational `BigRat` Certificates, `B_target = 699.0`, `874 -> 873.5`)
| Configuration | `W` interval | Cells Passed | Worst `b_end` (goal `<= 873.4`) |
|---|---|---|---|
| Stock `n2synth` (`7`-step bisect) | `[2.47, 2.51]` | `66/67` (fails `r=6 d=23105`) | `875.074` (FAIL) |
| `10`-step bisect only | `[2.47, 2.51]` | `66/67` (fails `r=6 d=23105`) | `874.046` (FAIL) |
| **Fix 1+2+3 (sharp `LagrangeCert` + fine-`mu` coupled + `10`-bisect)** | **`[2.47, 2.51]`** | **`67/67` PASS** | **`873.162` (PASS!)** |
| Fix 1+2+3 on full unsplit `reg[20]` | `[2.10, 2.55]` | `65/67` (only `d=23105, 21500` at `875.3, 874.5`) | `872.890` on 65/67 |

---

## 2. Pinch 2: `k = 19` (`K19_V6`, `--d-pp 512,243`, `--mode n3`) at `570 -> 569.5`, `reg[8,10,11]`

### Exact Failing Cells, Witness Branch, and Class Sizes
- **Primary failing cells:**
  1. **`r = 5, a = 8, d = 329, s_max = 10`** (uncut & `stage1_ge` & broken-cascade layers),
  2. **`r = 6, a = 18, d = 31300, s_max = 0`** and **`r = 6, a = 16, d = 24400, s_max = 2`** (merged as `r = 6, d = 31300, s_max = 11` in `low_w_s2_cascade` layer `(6, 1e-8)`).
- **RPP headroom:** `top_vor = 549.97` (`r = 5`), `554.59` (`r = 6, d = 24400`) — **`-14` to `-20` nats below `goal = 569.4`. `Rank3DeepShiftN3` (`9758291`) has zero effect here.**
- **Why `--d-pp 512,243` triggers the pinch:**
  - Upgrading `2^4 -> 2^9` and `3^2 -> 3^5` increases `pdd_loss[k]` by **`5 ln 2 + 3 ln 3 = +6.76` nats** (`k >= 10`) and `+5.5..6.76` nats (`k = 5..9`), shrinking `log_neff(k) = B_target - 0.05 - pdd_loss[k]` by `-6.76` nats (equivalent to a `-6.76`-nat drop in `B_target` for Stage-2 PDD).
- **Why `reg[8, 10, 11]` (`W in [0.880, 1.000]`) stalls across `580..550`:**
  - For `W_lo < 1.0`, `WCompl` (`(1 - rho) W_lo > e/2`) **cannot fire for any `e >= 2` (`k <= 16`)**, Edmonds is negative for `k >= 10`, and `RhoT3w` fails once `f_j > 4 gap_k^2`.
  - Uncut `r = 5, d = 329` stalls at **`b = 657.7`** (`j = 1..12`, `k = 5..16`, `rho < 10^-3`, `lag = 570.3..636.6 > 569.5`) because `b_prior = 570` prevents `b_mid` ladder rounds above `570` (Stage-2 bootstrap Catch-22: `ll_cur` at `f_0` is too high to jump straight to `569.5`).
  - Therefore `reg[8, 10, 11]` **must** close via the telescoping `WTailLayerN3` cascade `low_w_s2_cascade()` (`solver.rs:75-87`):
    `[(6, 1e-22), (6, 1e-13), (6, 1e-8), (6, 1e-5), (6, 1e-3), (6, 1e-2), (10, 1e-9), (14, 1e-18)]`.
- **Exact cascade break point:**
  - Layers `(6, 1e-22)` and `(6, 1e-13)` PASS in `< 0.5s`.
  - Layer `(6, 1e-8)` **FAILS** on `r = 6` (`10^5` jump from `1e-13` combined with coarse `eff_den = 128` in `LagrangeCert` and only `cands_e = {0, 2, 8}` in `synthesize_stage2_tail_le_lagrange_coupled`, `stage2.rs:2424`).
  - Because `try_cascade` (`solver.rs:3945`) skips failed layers, `ge_accum` stays stuck at `(6, 1e-13)`, causing `(6, 1e-5)` (`10^8` jump), `(6, 1e-3)`, `(6, 1e-2)`, and `TERMINAL` to all fail!

### Exact Minimal Fix (Pure Rust — Zero Lean Kernel Changes!)
Combine **Fix 3** (sharp `LagrangeCert` `eff_den` in `hw_rpp.rs`) with:
- **Fix 4a (`tools/n2synth/src/stage2.rs:2412-2425`):** In `synthesize_stage2_tail_le_lagrange_coupled`, expand `cands_e` from `[2, 0, 8]` to `[0, 1, 2, 4, 8, 16]` and `cands_c` / `cands_t` to `[1.0, 0.5, 2.0, 0.25, 0.0] * opt`, using `ceil_sig(6)`.
- **Fix 4b (`tools/n2synth/src/solver.rs:75-87`):** Densify the `s = 6` geometric steps in `low_w_s2_cascade()` so no jump exceeds `10^2`..`10^3` (`10x` in the `1e-8..1e-2` pinch band):
  ```rust
  (6, 1e-22), (6, 1e-16), (6, 1e-11), (6, 1e-8),
  (6, 1e-7), (6, 1e-6), (6, 1e-5), (6, 1e-4), (6, 1e-3), (6, 1e-2),
  (10, 1e-9), (14, 1e-18)
  ```

### Verification (Exact Rational `BigRat` Certificates, `k = 19`, `--d-pp 512,243`, `570 -> 569.5`)
| `B_target` | Region | Cascade Layers (`s = 6`) | Terminal Layer | Result |
|---|---|---|---|---|
| `532.0` | `reg[8]` `[0.880, 0.915]` | `1e-22, 1e-16, 1e-11, 1e-8, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` all OK | **PASS** | **PASS (10 layers)** |
| `532.0` | `reg[10]` `[0.950, 0.975]` | `1e-22, 1e-16, 1e-11, 1e-8, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` all OK | **PASS** | **PASS (10 layers)** |
| `532.0` | `reg[11]` `[0.975, 1.000]` | `1e-22, 1e-16, 1e-11, 1e-8, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` all OK | **PASS** | **PASS (10 layers)** |
| `529.5` | `reg[8]` `[0.880, 0.915]` | `1e-22, 1e-16, 1e-11, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` all OK | **PASS** | **PASS (11 layers)** |
| `529.5` | `reg[10]` `[0.950, 0.975]` | `1e-22, 1e-16, 1e-11, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` all OK | **PASS** | **PASS (11 layers)** |
| `529.5` | `reg[11]` `[0.975, 1.000]` | `1e-22, 1e-16, 1e-11, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` all OK | **PASS** | **PASS (11 layers)** |

---

## 3. Exact Minimal Patch Spec for `tools/n2synth/src/` (Zero Lean Changes!)

1. **`tools/n2synth/src/hw_rpp.rs` (`synthesize_lagrange_min_cert`, `synthesize_lagrange_mout_cert`, lines 468–595):**
   - `eff_den`: `2048` (`mu <= 1e5`), `4096` (`mu <= 1e8`), `10^(((log10(mu)/8).ceil() + 3).clamp(4, 13))` (`mu > 1e8`).
   - `k_exp`: `1 / 4 / 6 / 10 / 14` (thresholds `0 / 0.6 / 1.5 / 3.5`).
   - Simplification interval: `10005 / 10000` (was `1005 / 1000`).
2. **`tools/n2synth/src/stage2.rs` (`coupled_lagrange_log_f`, `synthesize_lagrange_coupled_cert`, lines 1986–2237):**
   - Replace coarse `tbl.c_tab` (`10^0.5` spacing) with `mu_c_opt = k / (rho * 0.5 * (w_lo + w_hi))` scaled by `[0.15, 0.30, 0.50, 0.70, 0.85, 1.0, 1.20, 1.45, 1.80, 2.40]` (+ `0.0`), and `mu_e` in `[0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0]`; use `ceil_sig(6)` for `lag_b`.
3. **`tools/n2synth/src/stage2.rs` (`synthesize_stage2_tail_le_lagrange_coupled`, lines 2412–2595):**
   - Expand `cands_e` to `[0, 1, 2, 4, 8, 16]`, `cands_c`/`cands_t` factors to `[1.0, 0.5, 2.0, 0.25, 0.0]`, and `lag_b = worst.ceil_sig(6)`.
4. **`tools/n2synth/src/solver.rs`:**
   - Line 2907 (`synthesize_cell_chain_n3_ign`): increase float binary search from `7` to `10` steps.
   - Lines 75–87 (`low_w_s2_cascade`): densify `s = 6` cuts to `1e-22, 1e-16, 1e-11, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2` (followed by `(10, 1e-9), (14, 1e-18)`).

With these 4 pure-Rust changes (and `Rank3DeepShiftN3` wired for `reg[17..18]`), Wave N3-W2 has a clear path to `k = 19 -> 529.5`, `k = 20 -> 609.5`, and `k = 21 -> 699.0` with **zero additional Stage-2 Lean kernel theorems required**.
