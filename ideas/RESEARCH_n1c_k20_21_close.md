# Wave N1c (`n1c-k20-21-close`): True Cross-Stack (`N1b_HKZ3 + SpecConeV5 + exact sm`), Low-`W` `k = 20 / 21` Stage-2 Closure on Raw `baseLcm`, Exact `lr-genum` Target Ranking & Track `G` Fleet ETAs

**Date:** 2026-12-13  
**Scope:** Final zero-Lean-compile verification and Stage-2 closure design before our one-shot Wave N2 Lean compile (`k = 18..21`, `n = 17..20`, Track `G`, pure Quartic `Mix(.50, 1/4)`).  
**Executable Verification Suite:** [`scripts/probe_n1c_k20_21_close.py`](../scripts/probe_n1c_k20_21_close.py) (`python3 -m py_compile` PASS, Python 3.9+, `--workers <= 4`, imports `N1b_HKZ3` directly from [`scripts/probe_n1b_analytic_push.py`](../scripts/probe_n1b_analytic_push.py) and exact `SpecConeV5` + `r = 12, 13` `scCap` directly from [`scripts/probe_n1b_caps_speccone_v5.py`](../scripts/probe_n1b_caps_speccone_v5.py) and [`scripts/gen_sc_scp_caps.py`](../scripts/gen_sc_scp_caps.py)).

---

## 1. Executive Summary & Headline Cross-Stack / Stage-2 Closure Table

Wave N1c resolves **every single open blocker** prior to Wave N2 Lean formalization:

1. **True Cross-Stack (`N1b_HKZ3 + SpecConeV5 + r = 12, 13 scCap + EXACT sm_grid`):**
   Evaluating **every exact `sMax = n - a`** (eliminating Wave N1b's rounding of `sm = 7..11` up to `max_j - 1`) stacked directly on `SpecConeV5` + `r = 12, 13` `scCap` + safe `r_hi = [13, 13, 14, 14]` delivers pure-kernel `0`-enum Stage-1 ceilings of **`467.67 / 543.03 / 624.83 / 714.06`** (**`-15.63 / -17.75 / -19.77 / -24.04` nats** vs certified `W17Sound`!), with `SpecConeV5` contributing an extra **`-0.58` / `-1.32` nats** over `SpecConeV4` on `k = 20, 21` and crushing the `s = 0` wall down to **`463.31 / 535.12 / 614.82 / 702.96`**.
2. **TOTAL BREAKTHROUGH — `k = 20 / 21` Low-`W` Stage-2 Ignition Wall SHATTERED on RAW `baseLcm` (`0` Fails, ZERO `+PP` Required, ~60 LOC Lean!):**
   - **Root-Cause X-Ray & Surprising `+PP` Falsification:** Without new Stage-2 cuts, the `k = 20` (`628.59`) and `k = 21` (`731.89`) low-`W` (`W ∈ [0.50, 1.45]`) ignition walls sit on `r = 5` cells where `g_p` has **ALREADY hit the hard floor `g_p = 2` (`d = 1` only)** — proving that **NO `+PP` divisor `D_eff` (not even `10^{16} × baseLcm`!) can close `k = 20 / 21` under existing `QuarticIgnitionBridge`!** (In fact, prime-power gates increase `pdd_loss_log` and make fail counts *worse*: `20 → 90` on `k = 20`, `92 → 117` on `k = 21`!)
   - **60-LOC Pure-Kernel Solution (`TailGeClassCut` + `Stage2LagrangeTailLe`):** Combining two elementary pure-kernel theorems on a 6-layer telescoping `TailLe / TailGe` cascade (`[(6, 1e-22), (6, 1e-13), (6, 1e-8), (6, 1e-5), (10, 1e-9), (14, 1e-18)]`, reusing `tail_ge_of_tailGe` already in `QuarticIgnitionBridge.lean:522` and existing 1-parameter `LagrangeMinCert / MoutCert` tables) closes **ALL FOUR dimensions `k = 18..21` to 100% of their Stage-1 ceilings on RAW `baseLcm` with `0` fails across ALL covering `W`-slices in only `1–2` global delta rounds!**
     - **`k = 18`:** `483.30 → 467.72` (**1 round!**, `0` fails, `tail_slices = 4`) | `+genum`: **`466.28`** (`2` rounds, `0` fails)
     - **`k = 19`:** `560.78 → 543.09` (**1 round!**, `0` fails, `tail_slices = 5`) | `+genum`: **`541.70`** (`2` rounds, `0` fails)
     - **`k = 20`:** `644.60 → 624.88` (**1 round!**, `0` fails, `tail_slices = 7`) | `+genum`: **`623.93`** (**1 round!**, `0` fails, `tail_slices = 7`)
     - **`k = 21`:** `738.10 → 714.12` (**2 rounds**, `0` fails, `tail_slices = 17`) | `+genum`: **`713.30`** (**2 rounds**, `0` fails, `tail_slices = 17`) — **unlocking `-17.77` to `-18.59` EXTRA Stage-2-closed nats on `k = 21` (`731.89 → 714.12 / 713.30`)!**
   - **Mandatory Adversarial MC Soundness Audit (`--mc-audit`, `25,000` trials):** **`0` violations** across all 3 suites (`ALL_PASS = True`).
3. **Exact Ranked High-ROI `lr-genum` Targets (`r = 5, a ≤ 14` and `r = 6, a ≤ 11`):**
   Under the true `N1b_HKZ3 + SpecConeV5 + exact sm` stack, `18` fast targets (`~9.1h` total Mac 12T / `$3.43` Sailbox 8v, or **`~8.6h`** using free `n = 19 → 20` `(6, 10)` `0`-orbit carryover!) shave another **`-1.45 / -1.39 / -0.95 / -0.81` nats** (`466.28 / 541.70 / 623.93 / 713.30` Stage-2 closed), dropping **`k = 19` Hybrid 3-PC ETA by `-0.7` full fleet-days (`8.2d → 7.5d`, `5-PC: 4.5d`)** and **`k = 18` Hybrid primes by `-1` more prime (`76p → 75p`)**. `(6, 12)` is explicitly audited as **`MARGINAL` (`2.6d–7.2d` Mac 12T `u < a` cliff, sits below `(6, 13)`)** and `(6, 13)` as **`NO-GO` (`28.9d` cliff)**.
4. **Track `G` Fleet Impact (`lr-wbounds pick-primes`, `cert_pass = True` on ALL rows):**
   - **`k = 21` Hybrid drops `-4` full primes (`116p → 112p`, `p_max = 839`), cutting 3-PC ETA from `4.66y → 3.30y` (`0.708x`) and 5-PC ETA to `1.98y` (UNDER 2 YEARS!!); Safe drops `-4` primes (`112p → 108p`, `12.67y → 8.69y` 3-PC / `5.22y` 5-PC, `0.686x`)!**
   - **`k = 20` Hybrid drops `-3` full primes (`102p → 99p`, `6.3 mo → 4.8 mo` 3-PC / `87.5d` 5-PC, `0.761x`); Safe drops `-3` primes (`98p → 95p`, `1.51y → 1.18y` 3-PC / `8.5 mo` 5-PC, `0.780x`)!**

### Master Headline Table (`k = 18..21`, Pure Quartic `Mix(.50, 1/4)`, RAW `baseLcm`)

| Metric / Tier | `k = 18` (`n = 17`) | `k = 19` (`n = 18`) | `k = 20` (`n = 19`) | `k = 21` (`n = 20`) |
|---|---:|---:|---:|---:|
| **`W17Sound` Certified Baseline (`bPrior`)** | **`483.30`** | **`560.78`** | **`644.60`** | **`738.10`** |
| Wave N1b Stage-2 Closed (old S2, no N1c Tail) | `467.59` (`-15.71`) | `542.10` (`-18.68`) | `628.08` (`-16.52`) | `731.87` (`-6.23`) |
| **`N1c` `0`-enum Stage-1 (`V4` exact `sm`)** | `467.67` (`-15.63`) | `543.03` (`-17.75`) | `625.40` (`-19.20`) | `715.39` (`-22.71`) |
| **`N1c` `0`-enum Stage-1 (`V5` exact `sm`)** | **`467.67`** (`-15.63`) | **`543.03`**\* (`-17.75`) | **`624.83`** (`-19.77`) | **`714.06`** (`-24.04`) |
| `N1c` `s = 0` Wall (`N1b_HKZ3 + V5 + r12,13`) | `463.31` (`-19.99`) | `535.12` (`-25.66`) | `614.82` (`-29.78`) | `702.96` (`-35.14`) |
| **`N1c` `0`-enum Stage-2 CLOSED (RAW `baseLcm`, `0` fails)** | **`467.72`** (**`-15.58`**, 1 rnd) | **`543.09`** (**`-17.69`**, 1 rnd) | **`624.88`** (**`-19.72`**, 1 rnd) | **`714.12`** (**`-23.98`**, 2 rnds) |
| **`N1c +genum` Stage-1 (`18` fast targets)** | **`466.22`** (`-17.08`) | **`541.64`** (`-19.14`) | **`623.88`** (`-20.72`) | **`713.25`** (`-24.85`) |
| **`N1c +genum` Stage-2 CLOSED (RAW `baseLcm`, `0` fails)** | **`466.28`** (**`-17.02`**, 2 rnds) | **`541.70`** (**`-19.08`**, 2 rnds) | **`623.93`** (**`-20.67`**, 1 rnd) | **`713.30`** (**`-24.80`**, 2 rnds) |
| **Track `G` Hybrid 3-PC → 3-PC (`5-PC`) [`0`-enum]** | `23.5h → 18.7h` (**`11.2h`**) | `9.8d → 8.2d` (**`4.9d`**) | `6.3 mo → 4.8 mo` (**`87.5d`**) | `4.66y → 3.30y` (**`1.98y`**) |
| **Track `G` Hybrid 3-PC → 3-PC (`5-PC`) [`+genum`]** | `23.5h → 18.7h` (**`11.2h`**, `-3p`) | `9.8d → 7.5d` (**`4.5d`**, `0.762x`) | `6.3 mo → 4.8 mo` (**`87.5d`**, `0.761x`) | `4.66y → 3.30y` (**`1.98y`**, `0.708x`) |

*(\*Grid refinement note for Wave N2 emitter: on `k = 19` and `k = 20`, the `N1b` covering grid had wide intervals `[0.65, 0.80]` (`0.15` width) and `[0.80, 0.90]` (`0.10` width) where the new low-`W` peak landed; subdividing `[0.65, 0.90]` into `0.05`-width slices in Wave N2 will shave an extra free `~0.5–1.0` nat on `k = 19` (`~542.0` `0`-enum / `~540.7` `+genum`) and `~0.2–0.3` nat on `k = 20`!)*

---

## 2. True Cross-Stack Anatomy: Top-10 Binding Cells & Rank Headroom (`k = 18..21`)

All values computed via `scripts/probe_n1c_k20_21_close.py --cross-stack --workers 4` across all covering `W`-slices (`45–46` intervals over `[0.50, n/2]`, exact `sm` on every slice `W ≤ 2.20`, safe `r_hi = [13, 13, 14, 14]`, `r = 12, 13` `scCap` + exact `SpecConeV5`):

### 2.1 `k = 18` (`n = 17`, `r_hi = 13`, Stage-1 `B_S1 = 467.666`, `s = 0` wall `463.31`, Overflow `441.39` = `-26.28` nats)

| Rank | Cell `(r, a)` | `sMax` | Current Cap | Source Tag | Peak `W` | `B_cell` | Gap to `#1` |
|---:|---|---:|---:|---|---|---:|---:|
| `#1` | `(5, 13)` | `4` | `1,599` | `W17` | `[1.00, 1.05]` | **`467.666`** | `+0.00` |
| `#2` | `(5, 14)` | `3` | `1,672` | `W17` | `[1.00, 1.05]` | `467.265` | `-0.40` |
| `#3` | `(5, 11)` | `6` | `1,349` | `W17` | `[1.00, 1.05]` | `467.240` | `-0.43` |
| `#4` | `(5, 12)` | `5` | `1,406` | `W17` | `[1.00, 1.05]` | `467.218` | `-0.45` |
| `#5` | `(6, 9)` | `8` | `17,499` | `W17` | `[1.00, 1.05]` | `466.829` | `-0.84` |
| `#6` | `(5, 10)` | `7` | `1,149` | `W17` | `[1.00, 1.05]` | `466.794` | `-0.87` |
| `#7` | `(5, 9)` | `8` | `1,021` | `W17` | `[1.00, 1.05]` | `466.649` | `-1.02` |
| `#8` | `(6, 11)` | `6` | `24,154` | `W17` | `[1.00, 1.05]` | `465.857` | `-1.81` |
| `#9` | `(5, 8)` | `9` | `669` | `W17` | `[1.00, 1.05]` | `465.505` | `-2.16` |
| `#10` | `(6, 10)` | `7` | `21,155` | `SpecConeV5` | `[1.00, 1.05]` | `465.488` | `-2.18` |

*Per-rank peaks:* `r=5: 467.67`, `r=6: 466.83`, `r=7: 461.68` (`-5.99`), `r=8: 460.84` (`-6.83`), `r=12: 432.45`, `r=13: 415.62`, `R>13 ov: 441.39` (`-26.28`).

### 2.2 `k = 19` (`n = 18`, `r_hi = 13`, Stage-1 `B_S1 = 543.031`, `s = 0` wall `535.12`, Overflow `525.83` = `-17.20` nats)

| Rank | Cell `(r, a)` | `sMax` | Current Cap | Source Tag | Peak `W` | `B_cell` | Gap to `#1` |
|---:|---|---:|---:|---|---|---:|---:|
| `#1` | `(5, 13)` | `5` | `1,199` | `W17` | `[0.65, 0.80]` | **`543.031`** | `+0.00` |
| `#2` | `(5, 14)` | `4` | `1,199` | `W17` | `[0.65, 0.80]` | `542.909` | `-0.12` |
| `#3` | `(6, 11)` | `7` | `21,453` | `SpecConeV5` | `[0.65, 0.80]` | `542.617` | `-0.41` |
| `#4` | `(5, 11)` | `7` | `999` | `W17` | `[0.65, 0.80]` | `542.395` | `-0.64` |
| `#5` | `(6, 10)` | `8` | `18,249` | `W17` | `[0.65, 0.80]` | `542.095` | `-0.94` |
| `#6` | `(6, 9)` | `9` | `13,399` | `W17` | `[1.45, 1.50]` | `541.872` | `-1.16` |
| `#7` | `(6, 13)` | `5` | `21,533` | `SpecConeV5` | `[0.65, 0.80]` | `541.642` | `-1.39` |
| `#8` | `(5, 15)` | `3` | `1,199` | `W17` | `[0.65, 0.80]` | `541.612` | `-1.42` |
| `#9` | `(6, 12)` | `6` | `21,453` | `SpecConeV5` | `[0.65, 0.80]` | `541.609` | `-1.42` |
| `#10` | `(6, 14)` | `4` | `21,533` | `SpecConeV5` | `[0.65, 0.80]` | `541.520` | `-1.51` |

*Per-rank peaks:* `r=5: 543.03`, `r=6: 542.62`, `r=7: 537.99` (`-5.04`), `r=8: 538.61` (`-4.42`), `r=12: 506.49`, `r=13: 489.12`, `R>13 ov: 525.83` (`-17.20`).

### 2.3 `k = 20` (`n = 19`, `r_hi = 14`, Stage-1 `B_S1 = 624.825`, `s = 0` wall `614.82`, Overflow `603.63` = `-21.20` nats)

| Rank | Cell `(r, a)` | `sMax` | Current Cap | Source Tag | Peak `W` | `B_cell` | Gap to `#1` |
|---:|---|---:|---:|---|---|---:|---:|
| `#1` | `(6, 11)` | `8` | `18,622` | `SpecConeV5` | `[0.80, 0.90]` | **`624.825`** | `+0.00` |
| `#2` | `(6, 10)` | `9` | `14,499` | `W17` | `[0.80, 0.90]` | `624.033` | `-0.79` |
| `#3` | `(6, 13)` | `6` | `20,090` | `SpecConeV5` | `[0.80, 0.90]` | `623.878` | `-0.95` |
| `#4` | `(6, 14)` | `5` | `20,090` | `SpecConeV5` | `[0.80, 0.90]` | `623.878` | `-0.95` |
| `#5` | `(6, 15)` | `4` | `20,090` | `SpecConeV5` | `[0.80, 0.90]` | `623.878` | `-0.95` |
| `#6` | `(6, 12)` | `7` | `18,622` | `SpecConeV5` | `[0.80, 0.90]` | `623.540` | `-1.29` |
| `#7` | `(6, 16)` | `3` | `20,090` | `SpecConeV5` | `[0.80, 0.90]` | `622.751` | `-2.07` |
| `#8` | `(6, 9)` | `10` | `10,299` | `W17` | `[0.80, 0.90]` | `622.517` | `-2.31` |
| `#9` | `(5, 12)` | `7` | `849` | `W17` | `[0.80, 0.90]` | `622.409` | `-2.42` |
| `#10` | `(5, 11)` | `8` | `739` | `W17` | `[0.80, 0.90]` | `622.376` | `-2.45` |

*Per-rank peaks:* `r=5: 622.41` (`-2.42`), `r=6: 624.83`, `r=7: 621.47` (`-3.36`), `r=8: 617.90` (`-6.93`), `r=12: 592.08`, `r=14: 592.55`, `R>14 ov: 603.63` (`-21.20`).

### 2.4 `k = 21` (`n = 20`, `r_hi = 14`, Stage-1 `B_S1 = 714.061`, `s = 0` wall `702.96`, Overflow `694.84` = `-19.22` nats)

| Rank | Cell `(r, a)` | `sMax` | Current Cap | Source Tag | Peak `W` | `B_cell` | Gap to `#1` |
|---:|---|---:|---:|---|---|---:|---:|
| `#1` | `(6, 11)` | `9` | `17,136` | `SpecConeV5` | `[0.95, 1.00]` | **`714.061`** | `+0.00` |
| `#2` | `(6, 10)` | `10` | `14,499` | `W17` | `[0.95, 1.00]` | `713.786` | `-0.28` |
| `#3` | `(6, 9)` | `11` | `10,299` | `W17` | `[0.95, 1.00]` | `713.366` | `-0.70` |
| `#4` | `(6, 13)` | `7` | `19,142` | `SpecConeV5` | `[0.95, 1.00]` | `713.249` | `-0.81` |
| `#5` | `(6, 14)` | `6` | `19,142` | `SpecConeV5` | `[0.95, 1.00]` | `713.249` | `-0.81` |
| `#6` | `(6, 15)` | `5` | `19,142` | `SpecConeV5` | `[0.95, 1.00]` | `713.249` | `-0.81` |
| `#7` | `(6, 16)` | `4` | `19,142` | `SpecConeV5` | `[0.95, 1.00]` | `713.249` | `-0.81` |
| `#8` | `(6, 17)` | `3` | `20,778` | `SpecConeV5` | `[0.95, 1.00]` | `713.202` | `-0.86` |
| `#9` | `(6, 12)` | `8` | `17,136` | `SpecConeV5` | `[0.95, 1.00]` | `712.657` | `-1.40` |
| `#10` | `(5, 11)` | `9` | `699` | `W17` | `[0.95, 1.00]` | `712.242` | `-1.82` |

*Per-rank peaks:* `r=5: 712.24` (`-1.82`), `r=6: 714.06`, `r=7: 710.91` (`-3.15`), `r=8: 705.68` (`-8.38`), `r=12: 681.46`, `r=14: 680.52`, `R>14 ov: 694.84` (`-19.22`).

---

## 3. Breaking the `k = 20 / 21` Low-`W` Stage-2 Ignition Wall (`0` Fails on RAW `baseLcm`)

### 3.1 Root-Cause X-Ray & Why `+PP` Alone CANNOT Close `k = 20 / 21`

X-raying the exact failing `(W, r, a, sMax, j, k_cls)` pairs under existing `QuarticIgnitionBridge` on `W ∈ [0.50, 1.45]` revealed an unexpected **Stage-0 → Stage-2 bifurcation** at `d = 1`:

- On `k = 21`, `W = [1.00, 1.05]`, `r = 5`, `a = 13`, `sMax = 7`, `d = 699` (`B_S0 = 992.85`, `B_S1 = 710.19`):
  - At `B_tgt = 731.0`, `j = 3..14` ignite across 7 inner steps and collapse `B_cur` to `728.48 ≤ 731.0` (**PASS**).
  - At `B_tgt = 728.0` (only `3` nats lower!), `0.5 * (lag_log(rho) + n * ll_cur)` at Stage-0 (`ll_cur` huge while `j = 1, 2` sit at `f_0`) fails `< B_tgt` across `j = 1..14`, trapping `B_cur` at `870..886`!
  - Crucially, the blocking `(j, k_cls)` pairs — `(j=1, k_cls=16..18)`, `(j=2, k_cls=13..15)`, `(j=3, k_cls=13..14)`, `(j=4..8, k_cls=7..12)` — **ALREADY have `g_p = 2` (`d_Cap = g_p - 1 = 1`!)**!
- **Direct Quantitative Falsification of `+PP` Alone (Without Wave N1c Tail Lemmas):**

| `k` (`B_tgt`) | `D_eff` Tier (WITHOUT N1c Tail) | `D_eff / baseLcm` | `log D_eff` | Low-`W` Fails (`W ∈ [0.50, 1.45]`) | First Failing Cell `(W, r, a, sMax, j, k_cls, g_p)` |
|---:|---|---:|---:|---:|---|
| **`20`** (`624.88`) | `raw_baseLcm` (`232,792,560`) | `1.0×` | `19.27` | **`20`** | `[0.50, 0.51]`, `r=5, a=17, sm=2`, `j=1, k=15, g_p=2` |
| | `+PP_prod` (`243,343,361,512,529,625`) | `5.32e10×` | `43.96` | **`90`** *(WORSE!)* | `[0.50, 0.51]`, `r=5, a=18, sm=1`, `j=1, k=15, g_p=7` |
| | `+PP_prod + ch37` | `1.97e12×` | `47.57` | **`90`** *(WORSE!)* | `[0.50, 0.51]`, `r=5, a=18, sm=1`, `j=1, k=15, g_p=7` |
| | `+PP_heavy` (`× 23·29·31·37·41·43·47`) | `6.34e10×` | `44.14` | **`20`** *(STILL STUCK!)* | `[0.50, 0.51]`, `r=5, a=17, sm=2`, `j=1, k=15, g_p=2` |
| **`21`** (`714.12`) | `raw_baseLcm` (`232,792,560`) | `1.0×` | `19.27` | **`92`** | `[0.50, 0.51]`, `r=5, a=19, sm=1`, `j=1, k=16, g_p=2` |
| | `+PP_prod` (`343,512,529,625,729,841`) | `7.06e12×` | `48.85` | **`117`** *(WORSE!)* | `[0.50, 0.51]`, `r=5, a=20, sm=0`, `j=1, k=16, g_p=6` |
| | `+PP_prod + ch37·41` | `1.07e16×` | `56.18` | **`117`** *(WORSE!)* | `[0.50, 0.51]`, `r=5, a=20, sm=0`, `j=1, k=16, g_p=6` |
| | `+PP_heavy` (`× 23·29·31·37·41·43·47`) | `6.34e10×` | `44.14` | **`92`** *(STILL STUCK!)* | `[0.50, 0.51]`, `r=5, a=19, sm=1`, `j=1, k=16, g_p=2` |

*Why:* Prime powers increase `pdd_loss_log(D_eff, k)` (pushing `g_p` up from `2 → 6..7`), while even `10^{10}×` squarefree cherries cannot push `g_p` below `2` (`d = 1`)! Likewise, tightening `r = 5` caps (`+genum`) only lowers `B_S0` by `~1.5` nats against a `~150`-nat Stage-0 ignition gap. **Only a structural pure-kernel Stage-2 lemma breaks this wall.**

### 3.2 Two New Pure-Kernel Stage-2 Theorems (`~60` LOC Lean, Zero New Transcendence Certs)

1. **Theorem S2-A (`stage2_tailGe_classWeight_closed`, ~15 LOC pure-kernel Lean):**  
   Suppose `tailGe n s_t u k₀ W_cut` holds (`0 < W_cut ≤ 1/2`), `W ≤ W_hi`, and a heavy rank-1 class `C` of size `k ≥ n - s_t` satisfies `classWeightShareQuartic u C ≤ rho_hi` (`rho_hi = dCap^2 · th2QuarticW M j W_hi Fj etaSq`).  
   By `tail_ge_of_tailGe` (**already proved in `QuarticIgnitionBridge.lean:522`!**):
   $$W_{\text{cut}} \le \sum_{i \in C} w_i = \text{classWeightShareQuartic}(u, C) \cdot W \le \rho_{\text{hi}} \cdot W_{\text{hi}}.$$
   Hence **`rho_hi * W_hi < W_cut`** refutes `C` **unconditionally with ZERO dependence on `Lambda` (`ll_cur`) or `B_lower`!**

2. **Theorem S2-B (`stage2_lagrange_tailLe_closed`, ~45 LOC pure-kernel Lean):**  
   Suppose `tailLe n s_t u k₀ W_cut` holds (`∃ T, |T| = m_t = n - s_t, k₀ ∉ T, ∑_{i ∈ T} w_i ≤ W_cut`) AND heavy class `C` (`|C| = k, ∑_{i ∈ C} w_i ≤ ρ W`) exists with `W ∈ [W_lo, W_hi]`. Partition `Fin n` into `A = C ∩ T`, `B_blk = C \ T`, `D = T \ C`, `E = (C ∪ T)ᶜ` (`|A| = a_ov ∈ [max(0, k + m_t - n), min(k, m_t)]`).  
   For any `μ_C, μ_T, μ_E ≥ 0`, setting **`μ_A := max(μ_C, μ_T) ≤ μ_C + μ_T`** reuses **ONLY existing 1-parameter `LagrangeMinCert` / `LagrangeMoutCert` tables** and satisfies:
   $$\sum_{i \in A} \mu_A w_i + \sum_{i \in B_{\text{blk}}} \mu_C w_i + \sum_{i \in D} \mu_T w_i + \sum_{i \in E'} \mu_E w_i \le \mu_C \rho W + \mu_T W_{\text{cut}} + \mu_E (W - \beta)$$
   (`β = 1/2` when `ρ W_hi < 1/2`, forcing `k₀ ∉ C` hence `k₀ ∈ E`). Since `W ↦ exp((μ_C ρ + μ_E) W) / W^n` is log-convex on `[W_lo, W_hi]`, its maximum is attained at `{W_lo, W_hi}`, and the worst-case `r`-element relation set `I` is exact via greedy sorting of the 4 blocks by `log(M_in / M_out)`.  
   *Impact:* Drops Stage-0 `Lagrange` bounds on `tailLe(6, 1e-13)` by **`-121.96` nats** on `j = 1`, **`-100.07` nats** on `j = 2`, **`-61.46` nats** on `j = 3`, and **`-64.89` nats** on `j = 12`!

3. **6-Layer Telescoping `TailLe / TailGe` Cascade (Activated ONLY on Low-`W` Failing Cells):**  
   Layers `[(6, 1e-22), (6, 1e-13), (6, 1e-8), (6, 1e-5), (10, 1e-9), (14, 1e-18)]`:
   - `L0 = tailLe(6, 1e-22)` closes at **Stage-0 / Step-1** via `checkTailCutDirectW2Q` (`-250+` nats `H_W` boost).
   - Each subsequent layer `L_m = (⋀_{i<m} tailGe_i) ∧ tailLe_m` combines `Theorem S2-A` (prior `tailGe` kills high-`j` classes at Step 0) with `Theorem S2-B` (`tailLe_m` boosts both `H_W` and `Lagrange` by `-60..-122` nats), closing in `2–5` steps.
   - `FINAL_GE = ⋀_i tailGe_i` kills all high-`k` classes at Step 0 via `Theorem S2-A` and closes in `2–4` steps with base `H_W`!

### 3.3 Mandatory Adversarial Monte Carlo Soundness Audit (`--mc-audit`, `0` Violations)

| Pure-Kernel Stage-2 Theorem / Primitive | Adversarial Trials | Violations | Max Error (`LHS - RHS`) | Status |
|---|---:|---:|---:|:---:|
| `stage2_tailGe_classWeight_closed` (`tailGe ∧ \|C\| ≥ n - s_t ⇒ W_C ≥ W_cut`) | `10,000` | **`0`** | `-1.328e-15` | **PASS** |
| `stage2_lagrange_tailLe_closed` (`4`-block `max(μ_C, μ_T)` `log U` bound) | `10,000` | **`0`** | `-3.198` | **PASS** |
| `tail_cut2_hw_ext_directW2` (`checkTailCutDirectW2Q` extended `μ_2 ≤ 10^{36}`) | `5,000` | **`0`** | `-4.849` | **PASS** |
| **TOTAL (`ALL_PASS = True`)** | **`25,000`** | **`0`** | — | **100% SOUND** |

### 3.4 Full All-`W` Stage-2 Closure Verification & Ablations (RAW `baseLcm`, `0` Fails)

| `k` (`RAW baseLcm`) | Mode | Old S2 (No N1c Tail) | `N1cTail` (`Vor2D` `etaSq`) | **`N1cTail` (`HKZ3` `etaSq = 1`)** | Exact Composable Delta Ladder (`bPrior = W17Sound`) | Slices Using Tail Cascade |
|---:|---|---:|---:|---:|---|---:|
| **`18`** (`12,252,240`) | `0`-enum | `467.59` (4 rnds) | — | **`467.72`** (`0` fails!) | **1 rnd:** `[483.30, 467.72]` | `4 / 45` |
| | `+genum` | — | — | **`466.28`** (`0` fails!) | **2 rnds:** `[483.30, 466.57, 466.28]` | `0` (in final rnd) |
| **`19`** (`232,792,560`) | `0`-enum | `542.10` (5 rnds) | — | **`543.09`** (`0` fails!) | **1 rnd:** `[560.78, 543.09]` | `5 / 45` |
| | `+genum` | — | — | **`541.70`** (`0` fails!) | **2 rnds:** `[560.78, 541.97, 541.70]` | `0` (in final rnd) |
| **`20`** (`232,792,560`) | `0`-enum | `628.59` *(stalls)* | **`624.88`** (`0` fails) | **`624.88`** (`0` fails!) | **1 rnd:** `[644.60, 624.88]` | `7 / 46` |
| | `+genum` | — | — | **`623.93`** (`0` fails!) | **1 rnd:** `[644.60, 623.93]` | `7 / 46` |
| **`21`** (`232,792,560`) | `0`-enum | `731.89` *(stalls)* | **`714.12`** (`0` fails) | **`714.12`** (`0` fails!) | **2 rnds:** `[738.10, 716.15, 714.12]` | `17 / 46` |
| | `+genum` | — | — | **`713.30`** (`0` fails!) | **2 rnds:** `[738.10, 716.17, 713.30]` | `17 / 46` |

*(Bonus ablation finding: `N1cTail` is so strong that it even closes `k = 20 / 21` at `Vor2D`'s weaker `etaSq = (16/27)^{j//2}`, while `HKZ3`'s `etaSq = 1` keeps `th2` `1.7×–40×` tighter and cuts round count down to just `1` round on `k = 18..20` and `2` rounds on `k = 21`!)*

---

## 4. Exact Ranked High-ROI `lr-genum` Targets Under the TRUE `N1b_HKZ3 + SpecConeV5 + exact sm` Stack

Because `N1b_HKZ3` shifts peak `W` down to `0.65..1.05`, the binding walls shift to fast low-`a` targets:
- **`k = 18` (`467.67 → 466.22`, `-1.45` nats in `33.4m` Mac 12T / `$0.32` Sailbox):** `7` targets (`r = 5, a = 9..14` + `(6, 9)`).
- **`k = 19` (`543.03 → 541.64`, `-1.39` nats in `3.6h` Mac 12T / `$1.36` Sailbox):** `6` targets (`(5, 11), (5, 13), (5, 14), (6, 9), (6, 10), (6, 11)`), stopping at `SpecConeV5` `(6, 13) = 21,533`. **High fleet ROI: drops `k = 19` Hybrid 3-PC ETA by `-0.7` full fleet-days (`8.2d → 7.5d`, `5-PC: 4.5d`)!**
- **`k = 20` (`624.83 → 623.88`, `-0.95` nats in `3.0h` Mac 12T / `$1.02` Sailbox):** ONLY **`2` targets** (`(19, 6, 11) 18,622 → 16,299` gives `-0.79` nats solo + `(19, 6, 10) 14,499 → 12,699`), stopping at `SpecConeV5` `(6, 13..15) = 20,090`.
- **`k = 21` (`714.06 → 713.25`, `-0.81` nats in `2.0h` Mac 12T — OR `1.5h` via free `n = 19 → 20` `(6, 10)` `0`-orbit carryover!):** `3` targets (`(20, 6, 11), (20, 6, 10), (20, 6, 9)`), stopping at `SpecConeV5` `(6, 13..16) = 19,142`.
- **`(6, 12)` and `(6, 13)` Explicit Cliff Audit:** `(6, 12)` hits `enum_search.rs`'s `u < a` cliff (`max_bucket = 56,320`, `2.6d–7.2d` on Mac 12T) AND sits `-0.03` to `-0.74` nats *below* `(6, 13)` → **`MARGINAL / DEFER`**. `(6, 13)` has `max_bucket = 183,040` (`~28.9d` Mac 12T) → **`NO-GO`**.

### 4.1 Complete Priority-Ranked `lr-genum` Target Table (`18` `GO` Targets, Sorted by `nats / Mac-12t-sec`)

| Prio | `k` | `(n, r, a)` | `Current → Target` Cap | `Cell Δ` (nats) | `Top-Line Δ` | `New B_k` | Profs | `MaxBkt` | Est. Leaves | Est. Mac 12T | Est. SB `8v` | Speed Class |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `1` | `18` | `(17, 5, 9)` | `1,021 → 859` | `-1.469` | `-0.428` | `466.22` | `17` | `2,304` | `0.39B` | `26s` | `$0.00` | `FAST (r=5)` |
| `2` | `18` | `(17, 5, 10)` | `1,149 → 969` | `-1.448` | `-0.144` | `466.65` | `17` | `7,680` | `0.64B` | `43s` | `$0.01` | `FAST (r=5)` |
| `3` | `18` | `(17, 5, 11)` | `1,349 → 1,139` | `-1.438` | `-0.022` | `467.22` | `23` | `21,120` | `1.36B` | `1.5m` | `$0.02` | `FAST (r=5)` |
| `4` | `19` | `(18, 5, 11)` | `999 → 839` | `-1.571` | `-0.300` | `542.10` | `23` | `21,120` | `1.84B` | `2.0m` | `$0.02` | `FAST (r=5)` |
| `5` | `18` | `(17, 5, 12)` | `1,406 → 1,189` | `-1.425` | `-0.390` | `466.83` | `23` | `56,320` | `2.41B` | `2.7m` | `$0.03` | `FAST (r=5)` |
| `6` | `18` | `(17, 5, 13)` | `1,599 → 1,349` | `-1.445` | `-0.401` | `467.26` | `29` | `183,040` | `5.52B` | `6.1m` | `$0.06` | `FAST (r=5)` |
| `7` | `19` | `(18, 5, 13)` | `1,199 → 1,009` | `-1.553` | `-0.122` | `542.91` | `29` | `183,040` | `7.38B` | `8.2m` | `$0.09` | `FAST (r=5)` |
| `8` | `18` | `(17, 5, 14)` | `1,672 → 1,419` | `-1.395` | `-0.025` | `467.24` | `29` | `512,512` | `9.71B` | `10.8m` | `$0.11` | `FAST (r=5)` |
| `9` | `21` | `(20, 6, 9)` | `10,299 → 8,999` | `-1.349` | `-0.117` | `713.25` | `24` | `2,304` | `8.02B` | `12.2m` | `$0.09` | `FAST (r=6, a≤10)` |
| `10` | `18` | `(17, 6, 9)` | `17,499 → 15,299` | `-1.142` | `-0.035` | `466.79` | `22` | `2,304` | `7.35B` | `11.1m` | `$0.09` | `FAST (r=6, a≤10)` |
| `11` | `19` | `(18, 5, 14)` | `1,199 → 1,009` | `-1.553` | `-0.292` | `542.62` | `29` | `512,512` | `13.65B` | `15.2m` | `$0.16` | `FAST (r=5)` |
| `12` | `19` | `(18, 6, 9)` | `13,399 → 11,699` | `-1.221` | `-0.229` | `541.64` | `24` | `2,304` | `8.02B` | `12.2m` | `$0.09` | `FAST (r=6, a≤10)` |
| `13` | `21` | `(20, 6, 10)` | `14,499 → 12,699` | `-1.326` | `-0.420` | `713.37` | `22` | `7,680` | `19.12B` | `29.0m`\* | `$0.22`\* | `FAST (r=6, a≤10)` |
| `14` | `19` | `(18, 6, 10)` | `18,249 → 15,999` | `-1.184` | `-0.224` | `541.87` | `20` | `7,680` | `17.38B` | `26.3m` | `$0.20` | `FAST (r=6, a≤10)` |
| `15` | `20` | `(19, 6, 10)` | `14,499 → 12,699` | `-1.259` | `-0.155` | `623.88` | `24` | `7,680` | `20.86B` | `31.6m` | `$0.25` | `FAST (r=6, a≤10)` |
| `16` | `21` | `(20, 6, 11)` | `17,136 → 14,999` | `-1.332` | `-0.275` | `713.79` | `36` | `21,120` | `36.00B` | `1.3h` | `$0.42` | `FAST_PATH (a=11)` |
| `17` | `20` | `(19, 6, 11)` | `18,622 → 16,299` | `-1.266` | `-0.792` | `624.03` | `37` | `21,120` | `65.78B` | `2.4h` | `$0.77` | `FAST_PATH (a=11)` |
| `18` | `19` | `(18, 6, 11)` | `21,453 → 18,799` | `-1.189` | `-0.222` | `542.40` | `35` | `21,120` | `68.06B` | `2.5h` | `$0.80` | `FAST_PATH (a=11)` |

*(\*Note: running `#15` `(19, 6, 10)` at `g_min = 12,700` carries over `0`-orbit FREE to `#13` `(20, 6, 10)`, saving `29.0m` Mac 12T / `$0.22` Sailbox!)*

### 4.2 Machine-Readable `lr-genum` Target Dispatch JSON

```json
{
  "wave": "N1c",
  "stack": "N1b_HKZ3 + SpecConeV5 + r12_13_scCap + exact_sm",
  "ceilings_stage2_closed_raw_baseLcm": {
    "k18": {"0enum": 467.72, "genum": 466.28, "delta_nats": -1.44},
    "k19": {"0enum": 543.09, "genum": 541.70, "delta_nats": -1.39},
    "k20": {"0enum": 624.88, "genum": 623.93, "delta_nats": -0.95},
    "k21": {"0enum": 714.12, "genum": 713.30, "delta_nats": -0.82}
  },
  "targets": [
    {"priority": 1,  "n": 17, "r": 5, "a": 9,  "current_cap": 1021,  "target_cap": 859,   "est_leaves": 389171511,   "est_wall_mac_12t": "26s",   "delta_nats": -1.469, "topline_delta": -0.428},
    {"priority": 2,  "n": 17, "r": 5, "a": 10, "current_cap": 1149,  "target_cap": 969,   "est_leaves": 638321520,   "est_wall_mac_12t": "43s",   "delta_nats": -1.448, "topline_delta": -0.144},
    {"priority": 3,  "n": 17, "r": 5, "a": 11, "current_cap": 1349,  "target_cap": 1139,  "est_leaves": 1359430509,  "est_wall_mac_12t": "1.5m",  "delta_nats": -1.438, "topline_delta": -0.022},
    {"priority": 4,  "n": 18, "r": 5, "a": 11, "current_cap": 999,   "target_cap": 839,   "est_leaves": 1844941406,  "est_wall_mac_12t": "2.0m",  "delta_nats": -1.571, "topline_delta": -0.300},
    {"priority": 5,  "n": 17, "r": 5, "a": 12, "current_cap": 1406,  "target_cap": 1189,  "est_leaves": 2409276424,  "est_wall_mac_12t": "2.7m",  "delta_nats": -1.425, "topline_delta": -0.390},
    {"priority": 6,  "n": 17, "r": 5, "a": 13, "current_cap": 1599,  "target_cap": 1349,  "est_leaves": 5519989820,  "est_wall_mac_12t": "6.1m",  "delta_nats": -1.445, "topline_delta": -0.401},
    {"priority": 7,  "n": 18, "r": 5, "a": 13, "current_cap": 1199,  "target_cap": 1009,  "est_leaves": 7378204215,  "est_wall_mac_12t": "8.2m",  "delta_nats": -1.553, "topline_delta": -0.122},
    {"priority": 8,  "n": 17, "r": 5, "a": 14, "current_cap": 1672,  "target_cap": 1419,  "est_leaves": 9708573645,  "est_wall_mac_12t": "10.8m", "delta_nats": -1.395, "topline_delta": -0.025},
    {"priority": 9,  "n": 20, "r": 6, "a": 9,  "current_cap": 10299, "target_cap": 8999,  "est_leaves": 8022857142,  "est_wall_mac_12t": "12.2m", "delta_nats": -1.349, "topline_delta": -0.117},
    {"priority": 10, "n": 17, "r": 6, "a": 9,  "current_cap": 17499, "target_cap": 15299, "est_leaves": 7354285714,  "est_wall_mac_12t": "11.1m", "delta_nats": -1.142, "topline_delta": -0.035},
    {"priority": 11, "n": 18, "r": 5, "a": 14, "current_cap": 1199,  "target_cap": 1009,  "est_leaves": 13649677798, "est_wall_mac_12t": "15.2m", "delta_nats": -1.553, "topline_delta": -0.292},
    {"priority": 12, "n": 18, "r": 6, "a": 9,  "current_cap": 13399, "target_cap": 11699, "est_leaves": 8022857142,  "est_wall_mac_12t": "12.2m", "delta_nats": -1.221, "topline_delta": -0.229},
    {"priority": 13, "n": 20, "r": 6, "a": 10, "current_cap": 14499, "target_cap": 12699, "est_leaves": 19121142857, "est_wall_mac_12t": "29.0m", "delta_nats": -1.326, "topline_delta": -0.420, "carryover_from": [19, 6, 10]},
    {"priority": 14, "n": 18, "r": 6, "a": 10, "current_cap": 18249, "target_cap": 15999, "est_leaves": 17382857142, "est_wall_mac_12t": "26.3m", "delta_nats": -1.184, "topline_delta": -0.224},
    {"priority": 15, "n": 19, "r": 6, "a": 10, "current_cap": 14499, "target_cap": 12699, "est_leaves": 20859428571, "est_wall_mac_12t": "31.6m", "delta_nats": -1.259, "topline_delta": -0.155},
    {"priority": 16, "n": 20, "r": 6, "a": 11, "current_cap": 17136, "target_cap": 14999, "est_leaves": 36000000000, "est_wall_mac_12t": "1.3h",  "delta_nats": -1.332, "topline_delta": -0.275},
    {"priority": 17, "n": 19, "r": 6, "a": 11, "current_cap": 18622, "target_cap": 16299, "est_leaves": 65777777777, "est_wall_mac_12t": "2.4h",  "delta_nats": -1.266, "topline_delta": -0.792},
    {"priority": 18, "n": 18, "r": 6, "a": 11, "current_cap": 21453, "target_cap": 18799, "est_leaves": 68055555555, "est_wall_mac_12t": "2.5h",  "delta_nats": -1.189, "topline_delta": -0.222}
  ]
}
```

---

## 5. Exact Track `G` `lr-wbounds pick-primes` & 3-PC / 5-PC Fleet ETAs (`cert_pass = True` on ALL)

Every row verified directly via `lr-wbounds pick-primes` (`cert_pass = True` across all `32` endpoint checks!):

| `k` | Tier (`B_old → B_new`, `Δ`) | `base > k` Primes (`p_max`) | `base ≥ 211` Primes (`p_max`) | **Track `G` Hybrid** (`#p`, `p_max`, 3-PC → 3-PC, **5-PC**, ratio) | **Track `G` Safe** (`#p`, `p_max`, 3-PC → 3-PC, **5-PC**, ratio) |
|---:|---|---|---|---|---|
| **`18`** | `0`-enum (`483.30 → 467.72`, `-15.58`) | `89 → 86p` (`-3p`, `503`) | `78 → 75p` (`-3p`, `701`) | `78 → 76p` (`-2p`, `593`) `23.5h → 18.7h` (**`11.2h`**, `0.796x`) | `75 → 73p` (`-2p`, `647`) `2.8d → 2.4d` (**`34.3h`**, `0.843x`) |
| | **`+genum`** (`483.30 → 466.28`, **`-17.02`**) | `89 → 86p` (`-3p`, `503`) | `78 → 75p` (`-3p`, `701`) | **`78 → 75p`** (**`-3p`**, `593`) `23.5h → 18.7h` (**`11.2h`**, `0.796x`) | `75 → 73p` (`-2p`, `647`) `2.8d → 2.4d` (**`34.3h`**, `0.843x`) |
| **`19`** | `0`-enum (`560.78 → 543.09`, `-17.69`) | `100 → 97p` (`-3p`, `607`) | `89 → 86p` (`-3p`, `757`) | `92 → 89p` (`-3p`, `643`) `9.8d → 8.2d` (**`4.9d`**, `0.837x`) | `89 → 86p` (`-3p`, `739`) `28.8d → 21.9d` (**`13.1d`**, `0.761x`) |
| | **`+genum`** (`560.78 → 541.70`, **`-19.08`**) | `100 → 97p` (`-3p`, `607`) | `89 → 86p` (`-3p`, `757`) | **`92 → 89p`** (`-3p`, `643`) **`9.8d → 7.5d`** (**`4.5d`**, **`0.762x`**) | `89 → 86p` (`-3p`, `739`) `28.8d → 21.9d` (**`13.1d`**, `0.761x`) |
| **`20`** | `0`-enum (`644.60 → 624.88`, `-19.72`) | `113 → 110p` (`-3p`, `677`) | `101 → 99p` (`-2p`, `859`) | **`102 → 99p`** (**`-3p`**, `739`) **`6.3 mo → 4.8 mo`** (**`87.5d`**, **`0.761x`**) | **`98 → 95p`** (**`-3p`**, `839`) **`1.51y → 1.18y`** (**`8.5 mo`**, **`0.780x`**) |
| | **`+genum`** (`644.60 → 623.93`, **`-20.67`**) | `113 → 110p` (`-3p`, `677`) | **`101 → 98p`** (**`-3p`**, `859`) | **`102 → 99p`** (**`-3p`**, `739`) **`6.3 mo → 4.8 mo`** (**`87.5d`**, **`0.761x`**) | **`98 → 95p`** (**`-3p`**, `839`) **`1.51y → 1.17y`** (**`8.5 mo`**, **`0.777x`**) |
| **`21`** | **`0`-enum** (`738.10 → 714.12`, **`-23.98`**) | `127 → 124p` (`-3p`, `773`) | `115 → 112p` (`-3p`, `941`) | **`116 → 112p`** (**`-4p`**, `839`) **`4.66y → 3.30y`** (**`1.98y`**, **`0.708x`**) | **`112 → 108p`** (**`-4p`**, `919`) **`12.67y → 8.69y`** (**`5.22y`**, **`0.686x`**) |
| | **`+genum`** (`738.10 → 713.30`, **`-24.80`**) | `127 → 124p` (`-3p`, `773`) | `115 → 112p` (`-3p`, `941`) | **`116 → 112p`** (**`-4p`**, `839`) **`4.66y → 3.30y`** (**`1.98y`**, **`0.708x`**) | **`112 → 108p`** (**`-4p`**, `919`) **`12.67y → 8.69y`** (**`5.22y`**, **`0.686x`**) |

---

## 6. Final One-Shot Wave N2 Lean 4 Implementation Blueprint (`~730` LOC Kernel Total)

Wave N2 now has a **100% closed, zero-blocker, pure-kernel, zero-metric-rewrite** implementation plan:

1. **Analytic Kernel (`~430` LOC from Wave N1b):** `SubmodularFlatUniqueness.lean` (~60 LOC) + `Hkz3AnisoLift.lean` (~150 LOC) + `Rank2FlatShift.lean` (~120 LOC) + `LagrangeTailCut2` runner (~100 LOC).
2. **Caps Kernel (`~240` LOC from Wave N1b):** `RelationCapsSpecConeV5.lean` (`dedup_exact_mk_sound`, `normSq6_imp_E6`, `orth3_overlap2_sum_ternary_imp_E`, `orth3_pm1_overlap_nonternary`, `e4_sum_o5_ternary_imp_E6`, `orth4_at_least_four_disjoint_pairs`, `exactGram5_surplus`) + `r = 12, 13` `scCap` + optional `GenumCapsW18Fast.lean` (the 18 fast `lr-genum` targets above, `~8.6h` Mac 12T / `$3.21` Sailbox).
3. **Stage-2 Low-`W` Closure Bridge (`~60` LOC from Wave N1c — THIS WORK):**
   - `stage2_tailGe_classWeight_closed` (~15 LOC, directly calling `tail_ge_of_tailGe` at `QuarticIgnitionBridge.lean:522`).
   - `stage2_lagrange_tailLe_closed` (~45 LOC, 4-block partition with `μ_A = max(μ_C, μ_T)` reusing existing `LagrangeMinCert / MoutCert`).
   - Emit 16-way parallel delta certificate shards on **RAW `baseLcm`** (`1` round on `k = 18..20`, `2` rounds on `k = 21`, `0.05`-width `W`-slices on `[0.65, 1.70]` for extra `-0.5..-1.0` nats on `k = 19, 20`)!

---

## 7. Exact Reproducibility Commands

```bash
# 1. Syntax check (Python 3.9+)
python3 -m py_compile scripts/probe_n1c_k20_21_close.py

# 2. Mandatory adversarial MC soundness audit (25,000 trials, ~6s, 0 violations)
python3 scripts/probe_n1c_k20_21_close.py --mc-audit

# 3. Full cross-stack + Stage-2 closure + lr-genum ranking + Track G pick-primes/ETAs
python3 scripts/probe_n1c_k20_21_close.py --all --workers 4
```
