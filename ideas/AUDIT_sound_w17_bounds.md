# Exact 100%-Sound `W17Quartic` Bounds Audit (`k = 12..21`, `n = 11..20`)

**Audit Date:** 2026-12-12  
**Auditor Script:** [`scripts/probe_sound_w17_bounds.py`](../scripts/probe_sound_w17_bounds.py) (Python 3.9+ clean, exact mirror of `QuarticSharpCore`, `QuarticFlagDispatch.lean`, `SpecConeSound.lean`, and `emit_w17_quartic_{k12_17,k18_19,k20_21}.py`)  
**Scope:** Exact quantification of all 5 soundness fixes from swarm `#586` / `#588` across **all `k = 12..21`** (`n = 11..20`; Track `P` for `k = 12`, Track `G` for `k = 13..21`), `proof_bundles/k{12..17}` coverage check, and `k = 18..21` `lr-wbounds pick-primes` & 3-PC `@ 95%` ETA recalibration.

---

## 1. Executive Summary

1. **`k = 12..17` `proof_bundles`: 6 / 6 `NO GAP` with huge safety margins (`+11.6` to `+20.4` base nats; `+17.7` to `+23.6` nats with bundled `pp_gates`).**
   - Every single existing `proof_bundles/k{12..17}` bundle already covers the **exact 100%-sound `W17Quartic` bound** without computing a single new prime — and in fact leaves **1–3 top primes droppable** (reuse-only) in every dimension!
   - On `k = 12, 13, 14`, combining the sound coloop-count cap `s ≤ n - a_supp` (Fix 1b, NEVER dropping `s = 0`) with the un-pooled `HKZ-3` (`etaSq = 1`) Stage-2 track (Fix 2b) and per-cell `QuarticFlagDispatch` closure actually produces **tighter** 100%-sound bounds than the old published `W17Quartic` certificates (`-2.66 / -2.42 / -2.48` nats vs old W17; `-9.55 / -10.02 / -11.00` nats vs W16 `W15Sharp`)!
   - On `k = 15, 16, 17`, the exact 100%-sound bounds are `301.60 / 356.73 / 420.96` (`+0.14 / +4.69 / +4.54` nats vs old W17, still **`-9.70 / -10.90 / -12.27` nats better than W16 `W15Sharp`**). Adding `LagrangeTailCut2` (already kernel-proved for `k = 20, 21`) further cuts `k = 16, 17` to `353.02 / 416.90` (within `+0.98 / +0.48` nats of old W17!).
2. **`k = 18, 19` Track `G`: 100%-sound `W17Quartic` remains strictly better than W16 `W15Sharp` (`-13.44` / `-1.88` nats).**
   - **`k = 18`:** exact 100%-sound `log B = 483.30` (`+7.89` vs old W17 `475.41`, **`-13.44` vs W15Sharp `496.74`**). Full `+Wave 11 PP + 3 Closed Cherries` 3-PC `@ 95%` ETA: **Hybrid `p ≥ 131`: `~23.5h`** (`1.11×` old W17 `21.1h`, **`0.78×` W15Sharp**); **Safe `p ≥ 211`: `~2.83d` (`67.9h`)** (`1.09×` old W17 `2.6d`, **`0.86×` W15Sharp**).
   - **`k = 19`:** exact 100%-sound `log B = 570.62` (`+21.18` vs old W17 `549.44`, **`-1.88` vs W15Sharp `572.50`**). Full `+Wave 11 PP + 4 Closed Cherries` 3-PC `@ 95%` ETA: **Hybrid `p ≥ 127`: `~11.7d`** (`1.30×` old W17 `9.0d`, `1.00×` W15Sharp); **Safe `p ≥ 211`: `~31.8d`** (`1.31×` old W17 `24.2d`, **`0.91×` W15Sharp**).
3. **`k = 20, 21` Track `G`: Self-contained Quartic Stage-0 hits an ignition wall (`+12.44` / `+29.02` nats ABOVE `W15Sharp`), even though Stage-1 itself beats `W15Sharp` by `-13.95` / `-14.79` nats!**
   - Exact 100%-sound self-contained Quartic bounds are **`670.85` (`k = 20`)** and **`780.63` (`k = 21`)**, vs W15Sharp `658.41 / 751.61` and unshifted sound Stage-1 ceilings `644.46 / 736.82`.
   - **Root cause:** Stage-0 `(20/27) * flagFdelta n j 0` at `W ∈ [2.80, 3.30]` starts at `b0 ≈ 865` (`k = 20`) / `986` (`k = 21`), leaving a `+26.4 / +43.8` nat Stage-2 ignition gap above Stage-1.
   - **Strategic recommendation for `k = 20, 21`:** Retain `W15Sharp` (`658.43 / 751.63`) as the active certified bound until a tighter Stage-0 bridge (e.g., `W`-coupled or Euclidean Stage-0 where `C_pw = 1`) unlocks the `-14` nat Stage-1 gain (`644.46 / 736.82`).
4. **Two critical engineering discoveries for regenerating sound Lean certificates on `QuarticFlagDispatch.lean` (`ab94855`):**
   - **Port `rhoT3w + PddLadder` into `QuarticFlagDispatch`:** `QuarticFlagDispatch.lean`'s native `dmax + pdd` alone (without `rhoT3w + PddLadder`) suffers a **`+10.5` to `+41.3` nat** Stage-2 penalty across `k = 12..21` (`176.6`..`821.9`). The `rhoT3w` and `PddLadder` lemmas are already pure-kernel in `StagedCellsW17Quartic{18,19}.lean`; porting them recovers the full `10–41` nats immediately.
   - **Raise `r_hi` via unconditional odd-Hadamard `(maxOddLe n)^r`:** Leaving `r_hi` at the old values (`9, 9, 8, 8` on `k = 16, 17, 20, 21`) makes the Fix-5 overflow cell `(r_hi, (maxOddLe n)^r_hi)` cost `+5.88 / +13.94 / +27.96 / +12.42` nats! Raising `r_hi` to `10, 11, 12, 13` (zero new `SpecCone` tables required) cuts Fix-5 overflow cost to **`0.00` nats on `k = 12..16, 18..20`** and **`+0.23` nats on `k = 17`**.

---

## 2. Per-`k` (`k = 12..21`) Complete Attribution Table

All values are exact `log B` scenario ceilings (`B_scen`; add `+0.03..+0.05` nats for rational `B_target` certificate rounding). Baseline `reproS1` verifies bit-for-bit cap-table parity (`0` diffs across all `n = 12..20` vs `emit_w17_quartic_{k12_17,k18_19,k20_21}.py`) and matches published `old W17` `B_scen` / `rppW_ceil` within `0.01–0.05` nats on `k = 18..20` and `0.9–2.1` nats on `k = 12..17` (continuous `shift` vs `shift_den = 32` grid quantization).

| `k` (`n`) | Track | W16 (`W15Sharp`) | Old `W17` (`reproS1`) | `+Fix1a` (`s<j` S1) | `+Fix1b` (`s≤n-a` S1, recov) | `+Fix2` (`etaVor2D`, +lad / noLad) | `+Fix3` (`C_pw=27/20`, vs `Q=2` half) | `+Fix5` (`def r_hi` / `raised r_hi`) | Sound `Vor2D` `colcap` / `QFD-native` | Sound `HKZ-3` (`eta=1`) `s<j` / `colcap` | **Exact Best 100%-Sound `log B`** | **Δ vs Old W17** | **Δ vs W16 (`W15Sharp`)** | Bonus `TC2` (`k=16..19`) |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **12 (11)** | P | `175.75` | `168.86` (`166.10`) | `170.03` | `166.10` (`-3.93`) | `170.05` / `171.55` | `170.05` (`171.06`) | `170.05` / `170.05` | `167.24` / `176.61` | `170.13` / **`166.20`** | **`166.20`** *(HKZ-3)* | **`-2.66`** | **`-9.55`** | — |
| **13 (12)** | G | `215.33` | `207.73` (`204.42`) | `210.01` | `204.42` (`-5.59`) | `210.03` / `212.64` | `210.03` (`210.07`) | `210.03` / `210.03` | `208.49` / `218.55` | `210.12` / **`205.31`** | **`205.31`** *(HKZ-3)* | **`-2.42`** | **`-10.02`** | — |
| **14 (13)** | G | `262.54` | `254.02` (`249.20`) | `256.87` | `251.33` (`-5.54`) | `256.89` / `260.44` | `256.89` (`256.89`) | `256.89` / `256.89` | `254.87` / `269.42` | `256.99` / **`251.54`** | **`251.54`** *(HKZ-3)* | **`-2.48`** | **`-11.00`** | — |
| **15 (14)** | G | `311.29` | `301.45` (`296.58`) | `306.95` | `301.26` (`-5.69`) | `306.97` / `312.51` | `306.97` (`306.97`) | `306.97` / `306.97` | `303.61` / `320.56` | `307.08` / **`301.60`** | **`301.60`** *(HKZ-3)* | **`+0.14`** | **`-9.70`** | — |
| **16 (15)** | G | `367.63` | `352.04` (`350.27`) | `361.38` | `356.71` (`-4.67`) | `361.40` / `362.48` | `361.40` (`361.40`) | `367.28` / `361.40` | **`356.73`** / `370.96` | `361.53` / `356.92` | **`356.73`** *(Vor2D)* | **`+4.69`** | **`-10.90`** | **`353.02`** |
| **17 (16)** | G | `433.22` | `416.42` (`412.74`) | `420.71` | `416.61` (`-4.11`) | `420.73` / `424.59` | `420.73` (`420.73`) | `434.67` / **`420.96`** | **`420.96`** / `435.71` | `421.14` / `421.14` | **`420.96`** *(Vor2D)* | **`+4.54`** | **`-12.27`** | **`416.90`** |
| **18 (17)** | G | `496.74` | `475.41` (`475.46`) | `491.55` | `482.99` (`-8.56`) | `491.57` / `504.18` | `491.57` (`493.20`) | `491.57` / `491.57` | `485.59` / `515.90` | `491.77` / **`483.30`** | **`483.30`** *(HKZ-3)* | **`+7.89`** | **`-13.44`** | **`483.08`** |
| **19 (18)** | G | `572.50` | `549.44` (`549.43`) | `570.21` | `561.49` (`-8.72`) | `570.23` / `582.72` | `571.10` (`589.31`) | `571.10` / `571.10` | **`570.62`** / `603.90` | `571.10` / `570.68` | **`570.62`** *(Vor2D)* | **`+21.18`** | **`-1.88`** | `571.19` |
| **20 (19)** | G | `658.41` | `623.35` (`623.40`) | `646.24` | `644.46` (`-1.78`) | `659.87` / `681.68` | `671.22` (`695.68`) | `699.18` / `671.22` | **`670.85`** / `711.66` | `671.30` / `670.87` | **`670.85`** *(Vor2D)* | **`+47.49`** | **`+12.44`** | *(uses TC2)* |
| **21 (20)** | G | `751.61` | `712.61` (`713.59`) | `739.07` | `736.82` (`-2.25`) | `768.04` / `789.38` | `781.12` (`812.69`) | `793.54` / `781.12` | **`780.63`** / `821.89` | `780.84` / `780.77` | **`780.63`** *(Vor2D)* | **`+68.02`** | **`+29.02`** | *(uses TC2)* |

**Column legend:**
- `Old W17 (reproS1)`: Published `B_scen` from `BOUNDS.md` / `RESULTS_d4_*.md`, followed in parentheses by our continuous-shift Stage-1 reproduction using the old shifted formula.
- `+Fix1a (s<j S1)`: Unshifted `effective_j = j` Stage-1 ceiling (`s ∈ {0, ..., j-1}`, no coloop cap, no Stage-2, no overflow).
- `+Fix1b (s≤n-a S1, recov)`: Adding the 100%-sound `s ≤ min(j-1, n - a_supp)` coloop cap (NEVER dropping `s = 0`), with Stage-1 recovery vs Fix 1a.
- `+Fix2 (etaVor2D, +lad / noLad)`: Full Stage-2 closure over Fix 1a using `etaSq = (16/27)^(j//2)` with `rhoT3w + PddLadder` (`+lad`) vs `dmax + pdd + rhoT3w` without `PddLadder` (`noLad`).
- `+Fix3 (C_pw=27/20, vs Q=2 half)`: Adding Stage-0 scaling `(20/27) * flagFdelta` (and Tier-B `r = 4` `/ (27/20)`) vs `(1/2) * flagFdelta` (`Q_max = 2` naive fallback).
- `+Fix5 (def r_hi / raised r_hi)`: Adding explicit `R > r_hi` overflow cell `(r_hi, (maxOddLe n)^r_hi)` at the old `default_rhi` (`7, 8, 8, 9, 9, 9, 11, 11, 8, 8`) vs raised `r_hi` (`8, 9, 9, 9, 10, 11, 12, 12, 12, 13`, unconditional odd-Hadamard).
- `Sound Vor2D colcap / QFD-native`: Full all-5-fixes 100%-sound bound with `Vor2D` + `s ≤ n - a_supp` + raised `r_hi` using `rhoT3w + PddLadder` vs **`QuarticFlagDispatch.lean` (`ab94855`) native `dmax + pdd` only** (no `rhoT3w`, no `PddLadder`).
- `Sound HKZ-3 (eta=1) s<j / colcap`: Full all-5-fixes 100%-sound bound using the un-pooled `∑ t_l` `HKZ-3` track (`etaSq = 1`, `hkz3CertC16` denominators), both `s < j` and `s ≤ n - a_supp`.
- `Bonus TC2`: Full 100%-sound bound on `k = 16..19` when additionally applying the `LagrangeTailCut2` two-branch split already used on `k = 20, 21`.

---

## 3. Deep Dive: Impact & Mechanics of Each Soundness Fix

### Fix 1: Unshifted `R++` Radii (`effective_j = j`) & Sound Coloop Cap (`s ≤ n - a_supp`)

- **Why pure unshifted (`s < j`) hurts Stage-1 by `+3.9` to `+25.5` nats:**
  - At every `j ≥ 2` on `k = 12..19` (and at `j = 2, 3, 9..13` on `k = 20, 21`), the worst coloop count in `s ∈ {0, ..., j - 1}` is **`s = j - 1`** (`j - s = 1`, Case-B `W_F → 0+` spike), which pulls `r_j` down by `10%–17%` compared to `s = 0` (e.g., on `k = 18` at `W ∈ [1.00, 1.05]`, `r_3(s=0) = 0.03424` vs `r_3(s=2) = 0.02854`).
  - Removing the invalid `j ↦ j + 1` shift therefore increases pure `s < j` Stage-1 ceilings by `+3.93` (`k = 12`), `+5.59` (`k = 13`), `+7.67` (`k = 14`), `+10.37` (`k = 15`), `+11.11` (`k = 16`), `+7.97` (`k = 17`), `+16.09` (`k = 18`), `+20.78` (`k = 19`), `+22.84` (`k = 20`), and `+25.47` (`k = 21`) nats relative to `reproS1`.
- **100%-sound coloop-count cap `s ≤ min(j - 1, n - a_supp)` (NEVER dropping `s = 0`!):**
  - If a rank-`r` basis matrix `A` has support size `a_supp` (number of nonzero columns), then at most `n - a_supp` runners are zero on all `r` rows (coloops), so `s ≤ n - a_supp` is an exact, 100%-sound combinatorial bound (`QuarticFlagDispatch.checkRppColoopQuarticLevelBoundedQ` at `ab94855`, where `s = 0` is ALWAYS included).
  - Whenever `j ≥ n + 2 - a_supp` (which holds for the dominant high-support cells like `r = 3, a = 11` on `k = 12`, `r = 6, a = 17` on `k = 18`, `r = 6, a = 18` on `k = 19`), this cap **eliminates `s = j - 1`** cleanly and recovers **`-3.93` to `-8.72` Stage-1 nats** on `k = 12..19` and **`-1.78 / -2.25` nats** on `k = 20, 21`!
  - In particular, on `k = 12, 13`, the old binding `s < j` cell (`r = 3, a = n`, `sMax = 0`) drops all the way back to the `reproS1` floor (`166.10 / 204.42`), so with `HKZ-3` (`etaSq = 1`), the 100%-sound bounds on `k = 12, 13, 14` **beat the old published `W17Quartic` certificates by `-2.66 / -2.42 / -2.48` nats**!

### Fix 2: Stage-2 `th2QuarticW` with `etaSq = (16/27)^(j//2)` vs Un-Pooled `HKZ-3` (`etaSq = 1`) & `rhoT3w + PddLadder`

- **Sharpness of `etaVor2D j = (16/27)^(j//2)`:**
  - Negating `checkCellRowVor2D` only gives `dpVor(t) ≤ F_j` (not `∑ t_l ≤ F_j`). The alternating HKZ-2 + HKZ-3 feasible vector `t = (1, 3/4, 1, 3/4, ...)` achieves `dpVor(t) / (∑ t_l / j)^j = (16/27)^(j//2)` (exact, unimprovable under HKZ-2 + HKZ-3 alone).
- **Finding 2a — Un-pooled `∑ t_l` `HKZ-3` track (`etaSq = 1`) recovers `-1.04` to `-3.33` nats on `k = 12..15, 18`:**
  - Under `s < j`, `etaVor2D` adds `0.00` Stage-2 penalty on `k = 12..18` when `rhoT3w + PddLadder` is active.
  - Under `s ≤ n - a_supp` (`colcap`), however, the tighter Stage-1 floor exposes a `+1.1` to `+4.1` nat `etaVor2D` Stage-2 bottleneck on `k = 12, 13, 14, 15, 18`.
  - Switching those 5 dimensions to the un-pooled `∑ t_l` `HKZ-3` pooling track (`Hkz3Pooling.hkz3CertC16`, where negating `checkCellRowHkz3` directly gives `∑ t_l ≤ F_j`, so **`etaSq = 1` is 100% sound!**) costs only `+0.07..+0.29` nats in Stage-1 and **wins cleanly on `k = 12, 13, 14, 15, 18`**:
    - `k = 12`: `166.20` (`HKZ-3`) vs `167.24` (`Vor2D`) → **`-1.04` nats**
    - `k = 13`: `205.31` (`HKZ-3`) vs `208.49` (`Vor2D`) → **`-3.18` nats**
    - `k = 14`: `251.54` (`HKZ-3`) vs `254.87` (`Vor2D`) → **`-3.33` nats**
    - `k = 15`: `301.60` (`HKZ-3`) vs `303.61` (`Vor2D`) → **`-2.01` nats**
    - `k = 18`: `483.30` (`HKZ-3`) vs `485.59` (`Vor2D`) → **`-2.29` nats**
  - On `k = 16, 17, 19, 20, 21`, `Vor2D` ties or edges out `HKZ-3` by `0.02–0.19` nats (`356.73`, `420.96`, `570.62`, `670.85`, `780.63`).
- **Finding 2b — `QuarticFlagDispatch.lean` (`ab94855`) native `dmax + pdd` alone loses `+10.5` to `+41.3` nats:**
  - Compare `sound_vor2d_colcap` (with `rhoT3w + PddLadder`) against `sound_qfd_native_dmax_pdd` (only `dmax + pdd`, as currently wired in `QuarticFlagDispatch.lean` `ab94855`):
    - `k = 12..17`: `+9.37 / +10.06 / +14.55 / +16.95 / +14.23 / +14.75` nats worse (`176.61 / 218.55 / 269.42 / 320.56 / 370.96 / 435.71`)!
    - `k = 18..21`: `+30.31 / +33.27 / +40.81 / +41.26` nats worse (`515.90 / 603.90 / 711.66 / 821.89`)!
  - Even dropping only `PddLadder` (keeping `rhoT3w`) costs `+1.1` to `+21.8` nats (`+12.6` on `k = 18`, `+12.5` on `k = 19`, `+21.8` on `k = 20`, `+21.3` on `k = 21`).
  - **Action item:** Porting `rhoT3w` and `PddLadder` (both already pure-kernel in `StagedCellsW17Quartic{18,19}.lean`) into `QuarticFlagDispatch.lean` is mandatory to achieve the tight sound bounds in Section 2.

### Fix 3: Quartic Pairwise-Shift Constant `C_pw = 135/100 = 27/20` (`≈ 1.341247`)

- **Tier-B `r = 4` `q14 / q29 / ex_list` floors on `k = 16, 17` (`0.00` nat impact):**
  - Dividing the Tier-B `r = 4` floors by `27/20` — or **dropping Tier-B `r = 4` completely** — leaves Stage-1 unchanged to the last decimal place (`361.3796` on `k = 16`, `420.7127` on `k = 17`), because under Fix 1 (`effective_j = j`), the `r = 5` (`k = 16`) and `r = 6` (`k = 17`) cells now strictly dominate `r = 4`.
- **Stage-0 `(20/27) * flagFdelta n j 0` bootstrapping:**
  - **`k = 12..18`:** **`0.00` nat penalty** vs `s0 = 1.0`! (By contrast, the naive `Q_max = 2` `1/2` Stage-0 factor costs `+1.01` on `k = 12`, `+0.04` on `k = 13`, and `+1.62` on `k = 18`.)
  - **`k = 19`:** `+0.87` nats over `s0 = 1.0` (`571.10` vs `570.23` under `s < j`, and `570.62` under `colcap`), whereas `Q_max = 2` (`1/2`) would cost `+19.08` nats (`589.31`) — proving `C_pw = 27/20` is worth **`18.2` nats** on `k = 19`!
  - **`k = 20, 21` — Genuine Self-Contained Quartic Stage-0 Ignition Wall:**
    - At `W ∈ [2.80, 3.30]`, Stage-0 starts at `b0 ≈ 865` (`k = 20`) and `986` (`k = 21`). Even with `s0 = 1.0` (before `C_pw`), Stage-2 ignition stops at `659.87` (`k = 20`, `+13.63` above Stage-1 `646.24`) and `768.04` (`k = 21`, `+28.97` above Stage-1 `739.07`).
    - Scaling Stage-0 by `20/27` (`C_pw = 27/20`) adds another `+11.36` (`k = 20` → `671.22`, or `670.85` with `colcap`) and `+13.08` (`k = 21` → `781.12`, or `780.63` with `colcap`) nats (while `Q_max = 2` would blow up to `695.68 / 812.69`).
    - **Why external `B_prior` alone does not break this wall:** at `W = 2.85`, the per-cell Stage-0 `ll0` floor itself puts `0.5 * (lg + n * ll0) ≈ 838 > B_prior`, so the first Stage-2 transition from Stage-0 must contract from `~865` down to `B` without crossing the `dmax / pdd / rhoT3w / PddLadder` threshold. Breaking past `670.85 / 780.63` down toward the unshifted Stage-1 ceilings `644.46 / 736.82` requires a tighter Stage-0 floor (e.g., `W`-coupled or Euclidean Stage-0 where `C_pw = 1`).

### Fix 4: Full Stage-2 Closure Across ALL `W`-Intervals and ALL Intermediate Stages

- Every reported sound bound in Section 2 enforces **100% per-cell Stage-2 closure across ALL `W`-intervals** (and all `LagrangeTailCut2` branches on `k = 20, 21`, plus bonus `TC2` tests on `k = 16..19`) and **ALL intermediate stages** from Stage-0 `(20/27) * flagFdelta` through the full monotonic descending `B`-ladder down to the final `rppColoop` stage, matching `QuarticFlagDispatch.checkQuarticCellChain`.
- Using per-cell chains (`QuarticFlagDispatch` semantics) rather than a single global `lam_max[r]` array is also strictly stronger: it prevents the huge `(maxOddLe n)^r_hi` overflow cell at `r = r_hi` from inflating `lam_max` for lower ranks `r < r_hi` (which had artificially cost `+1.55` nats on `k = 12`).

### Fix 5: Explicit `R > r_hi` Overflow Cell `(r_hi, (maxOddLe n)^r_hi)`

| `k` (`n`) | Old `default_rhi` | Sound `log B` at `default_rhi` | Overflow Penalty at `default_rhi` | Raised `r_hi` (odd-Hadamard) | Sound `log B` at raised `r_hi` | Residual Overflow Penalty |
|---:|---:|---:|---:|---:|---:|---:|
| 12 (11) | 7 | `170.05` | `+0.00` | 8 | `170.05` | **`+0.00`** |
| 13 (12) | 8 | `210.03` | `+0.00` | 9 | `210.03` | **`+0.00`** |
| 14 (13) | 8 | `256.89` | `+0.00` | 9 | `256.89` | **`+0.00`** |
| 15 (14) | 9 | `306.97` | `+0.00` | 9 | `306.97` | **`+0.00`** |
| **16 (15)** | **9** | **`367.28`** | **`+5.88`** | **10** | **`361.40`** | **`+0.00`** |
| **17 (16)** | **9** | **`434.67`** | **`+13.94`** | **11** | **`420.96`** | **`+0.23`** |
| 18 (17) | 11 | `491.57` | `+0.00` | 12 | `491.57` | **`+0.00`** |
| 19 (18) | 11 | `571.10` | `+0.00` | 12 | `571.10` | **`+0.00`** |
| **20 (19)** | **8** | **`699.18`** | **`+27.96`** *(+52.94 S1)* | **12** | **`671.22`** | **`+0.00`** |
| **21 (20)** | **8** | **`793.54`** | **`+12.42`** *(+54.48 S1)* | **13** | **`781.12`** | **`+0.00`** |

*(Table compares `sound_vor2d_def_rhi` vs `sound_vor2d_raised_rhi` under `s < j`; exact same overflow elimination holds under `colcap` and `HKZ-3`.)*

- **Zero-effort win:** Raising `r_hi` uses ONLY the unconditional odd-Hadamard bound `D ≤ (maxOddLe n)^r` (already proved in `QuarticFlagDispatch.lean`), requiring **zero** new `SpecCone` tables, and completely eliminates the `+5.88 / +13.94 / +27.96 / +12.42` nat overflow spikes on `k = 16, 17, 20, 21`!

---

## 4. `k = 12..17` `proof_bundles` Coverage Check

Every `proof_bundles/k{12..17}` directory was audited directly from its `primes.csv` / `bundle_manifest.csv` and bundled `pp_gates` (`k17_pp_289`, `pp_gates_k{12..16}`). We compare against **`B_sound_target = best_sound_log_B + 0.05`** (conservative rational certificate rounding headroom).

| `k` (`n`) | `D_base` | Bundled Primes (`p_min..p_max`) | Base `ln(D · ∏ Q)` | Bundled `pp_gates` (+nats) | With-PP `ln(D · ∏ Q)` | **Exact Sound `B_target`** | **Base Margin** | **With-PP Margin** | Status | Reuse-Only Droppable Primes (Base) | Bonus `TC2` `B_target` (Margin) |
|---:|---:|---:|---:|---|---:|---:|---:|---:|:---:|---|---|
| **12 (11)** | `27,720` | `34` (`47..251`) | `177.8711` | `81, 121, 125, 243` (`+8.9126`) | `186.7837` | **`166.2481`** | **`+11.6230`** | **`+20.5357`** | **NO GAP** | `[251, 239]` (`-2p`) | — |
| **13 (12)** | `360,360` | `37` (`157..389`) | `217.2218` | `169, 243` (`+5.8608`) | `223.0826` | **`205.3650`** | **`+11.8568`** | **`+17.7176`** | **NO GAP** | `[389]` (`-1p`) | — |
| **14 (13)** | `360,360` | `46` (`131..401`) | `265.6865` | `169, 243` (`+5.8608`) | `271.5473` | **`251.5883`** | **`+14.0982`** | **`+19.9590`** | **NO GAP** | `[401, 389]` (`-2p`) | — |
| **15 (14)** | `360,360` | `52` (`191..509`) | `314.4123` | `243, 343` (`+7.1877`) | `321.6000` | **`301.6452`** | **`+12.7671`** | **`+19.9548`** | **NO GAP** | `[509, 491]` (`-2p`) | — |
| **16 (15)** | `720,720` | `62` (`191..571`) | `377.1505` | `125` (`+3.2189`) | `380.3694` | **`356.7755`** | **`+20.3750`** | **`+23.5939`** | **NO GAP** | `[571, 569, 557]` (`-3p`) | `353.0699` (`+24.08` base) |
| **17 (16)** | `12,252,240` | `71` (`31..661`) | `439.3217` | `289` (`+2.8332`) | `442.1549` | **`421.0076`** | **`+18.3141`** | **`+21.1474`** | **NO GAP** | `[661, 659]` (`-2p`) | `416.9545` (`+22.37` base / `+25.20` +pp289) |

**Fallback check — `QFD-native` (`dmax + pdd` only, zero `rhoT3w / PddLadder`):**
- Even if one emitted `k = 12..17` directly on `QuarticFlagDispatch.lean` (`ab94855`) *before* porting `rhoT3w + PddLadder`:
  - `k = 12` (`176.61` vs `177.87` base / `186.78` +PP): **`NO GAP` (`+1.26` base / `+10.17` +PP)**
  - `k = 16` (`370.96` vs `377.15` base / `380.37` +PP): **`NO GAP` (`+6.19` base / `+9.41` +PP)**
  - `k = 17` (`435.71` vs `439.32` base / `442.15` +PP): **`NO GAP` (`+3.61` base / `+6.44` +PP)**
  - `k = 13` (`218.55` vs `217.22` base / `223.08` +PP): **`NO GAP` with bundled `pp_gates` (`+4.53`)** (`-1.33` base)
  - `k = 14` (`269.42` vs `265.69` base / `271.55` +PP): **`NO GAP` with bundled `pp_gates` (`+2.13`)** (`-3.73` base)
  - `k = 15` (`320.56` vs `314.41` base / `321.60` +PP): **`NO GAP` with bundled `pp_gates` (`+1.04`)** (`-6.15` base)
- Thus **ALL 6 bundles (`k = 12..17`) have `NO GAP` even under `QFD-native + bundled pp_gates`**, and **ALL 6 have `NO GAP` by `+11.6` to `+20.4` base nats (without even needing `pp_gates`)** once `rhoT3w + PddLadder` is ported!

---

## 5. `k = 18..21` Track `G` Impact: `lr-wbounds pick-primes` & 3-PC `@ 95%` ETAs

All prime selections below were computed directly with `lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS` on 100% of queries), using `B_sound_target = best_sound_log_B + 0.03` (matching the `+0.02..+0.03` rounding buffer of published `W17` / `W15` targets).

### 5.1 Reference `baseLcm` (`D = lcm(1..n)`, no PP gates / cherries)

| `k` (`n`) | Regime | `W15Sharp` (`B_tgt`) | Old `W17` (`B_tgt`) | **Sound `W17` (`B_tgt`)** | Sound DP vs W15 (Δp / `p_max`) | Sound DP vs Old W17 (Δp / `p_max`) |
|---:|---|---|---|---|---|---|
| **18 (17)** | `p > 18` | `496.76`: `91p / 557` (con `92p/523`) | `475.44`: `88p / 521` (con `88p/499`) | **`483.33`: `89p / 521`** (con `89p/503`) | **`-2p`** (`521` vs `557`) | `+1p` (`521` vs `521`) |
| **18 (17)** | `p ≥ 211` | `496.76`: `80p / 719` (con `80p/701`) | `475.44`: `76p / 701` (con `77p/677`) | **`483.33`: `78p / 701`** (con `78p/683`) | **`-2p`** (`701` vs `719`) | `+2p` (`701` vs `701`) |
| **19 (18)** | `p > 19` | `572.51`: `102p / 607` (con `102p/601`) | `549.46`: `98p / 607` (con `99p/587`) | **`570.65`: `102p / 607`** (con `102p/601`) | `0p` (`607` vs `607`) | `+4p` (`607` vs `607`) |
| **19 (18)** | `p ≥ 211` | `572.51`: `91p / 797` (con `91p/773`) | `549.46`: `87p / 757` (con `87p/751`) | **`570.65`: `90p / 797`** (con `91p/773`) | **`-1p`** (`797` vs `797`) | `+3p` (`797` vs `757`) |
| **20 (19)** | `p > 20` | `658.43`: `115p / 719` (con `116p/683`) | `623.36`: `110p / 677` (con `110p/647`) | **`670.88`: `117p / 739`** (con `118p/701`) | `+2p` (`739` vs `719`) | `+7p` (`739` vs `677`) |
| **20 (19)** | `p ≥ 211` | `658.43`: `103p / 877` (con `104p/863`) | `623.36`: `98p / 859` (con `99p/829`) | **`670.88`: `105p / 919`** (con `106p/881`) | `+2p` (`919` vs `877`) | `+7p` (`919` vs `859`) |
| **21 (20)** | `p > 21` | `751.63`: `129p / 797` (con `130p/787`) | `712.62`: `123p / 773` (con `124p/743`) | **`780.66`: `134p / 839`** (con `134p/821`) | `+5p` (`839` vs `797`) | `+11p` (`839` vs `773`) |
| **21 (20)** | `p ≥ 211` | `751.63`: `117p / 983` (con `117p/967`) | `712.62`: `111p / 941` (con `112p/929`) | **`780.66`: `121p / 1049`** (con `122p/997`) | `+4p` (`1049` vs `983`) | `+10p` (`1049` vs `941`) |

### 5.2 Full Production Campaign (`+Wave 11 PP + Closed Cherries`) & Recalibrated 3-PC `@ 95%` ETAs

ETA scaling anchors directly to `BENCHMARK.md` (`ded5d4b` 3-PC fleet `@ 95%` utilization, Knapsack DP `lr-wbounds` model cost ratio):
- `k = 18`: `PP = [243, 289, 343, 512, 529, 625]`, `Cherries = [29, 31, 71]` (`3c`), `Hybrid p_min = 131` (old W17 anchor: `21.1h` Hyb / `2.6d` Safe).
- `k = 19`: `PP = [125, 243, 361, 512]`, `Cherries = [31, 37, 71, 73]` (`4c`), `Hybrid p_min = 127` (old W17 anchor: `9.0d` Hyb / `24.2d` Safe).
- `k = 20`: `PP = [243, 343, 361, 512, 529, 625]`, `Cherries = [37]` (`1c`), `Hybrid p_min = 127` (old W17 anchor: `0.40y = 4.8 mo` Hyb / `1.17y` Safe).
- `k = 21`: `PP = [343, 512, 529, 625, 729, 841]`, `Cherries = [37, 41]` (`2c`), `Hybrid p_min = 127` (old W17 anchor: `3.3y` Hyb / `8.7y` Safe).

*(Prime counts below show total selected primes `N` including cherries, with `(main+cherries)` in parentheses.)*

| `k` (`n`) | Track | Bound Regime (`B_target`) | DP Count (`main+c`) | DP `p_max` (Consec) | DP Model Cost | **3-PC `@ 95%` ETA** | Ratio vs Old W17 | Ratio vs W15Sharp |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| **18 (17)** | **Hybrid (`p ≥ 131`)** | W15Sharp (`496.76`) | `80p` (`77+3c`) | `647` (`599`) | `6.824e6` | `30.1h` (`1.26d`) | `1.43×` | `1.00×` |
| **18 (17)** | **Hybrid (`p ≥ 131`)** | Old W17 (`475.44`) | `77p` (`74+3c`) | `593` (`571`) | `4.778e6` | `21.1h` | `1.00×` | `0.70×` |
| **18 (17)** | **Hybrid (`p ≥ 131`)** | **Sound W17 (`483.33`)** | **`78p` (`75+3c`)** | **`593`** (`577`) | **`5.320e6`** | **`23.5h` (`0.98d`)** | **`1.11×`** | **`0.78×`** |
| **18 (17)** | **Safe (`p ≥ 211`)** | W15Sharp (`496.76`) | `77p` (`74+3c`) | `683` (`659`) | `2.009e7` | `79.2h` (`3.30d`) | `1.27×` | `1.00×` |
| **18 (17)** | **Safe (`p ≥ 211`)** | Old W17 (`475.44`) | `74p` (`71+3c`) | `661` (`643`) | `1.583e7` | `62.4h` (`2.60d`) | `1.00×` | `0.79×` |
| **18 (17)** | **Safe (`p ≥ 211`)** | **Sound W17 (`483.33`)** | **`75p` (`72+3c`)** | **`683`** (`647`) | **`1.722e7`** | **`67.9h` (`2.83d`)** | **`1.09×`** | **`0.86×`** |
| **19 (18)** | **Hybrid (`p ≥ 127`)** | W15Sharp (`572.51`) | `94p` (`90+4c`) | `683` (`659`) | `4.083e7` | `281.0h` (`11.7d`) | `1.30×` | `1.00×` |
| **19 (18)** | **Hybrid (`p ≥ 127`)** | Old W17 (`549.46`) | `90p` (`86+4c`) | `661` (`643`) | `3.139e7` | `216.0h` (`9.0d`) | `1.00×` | `0.77×` |
| **19 (18)** | **Hybrid (`p ≥ 127`)** | **Sound W17 (`570.65`)** | **`94p` (`90+4c`)** | **`683`** (`659`) | **`4.083e7`** | **`281.0h` (`11.7d`)** | **`1.30×`** | **`1.00×`** |
| **19 (18)** | **Safe (`p ≥ 211`)** | W15Sharp (`572.51`) | `90p` (`86+4c`) | `757` (`751`) | `1.285e8` | `834.9h` (`34.8d`) | `1.44×` | `1.00×` |
| **19 (18)** | **Safe (`p ≥ 211`)** | Old W17 (`549.46`) | `87p` (`83+4c`) | `739` (`727`) | `8.938e7` | `580.8h` (`24.2d`) | `1.00×` | `0.70×` |
| **19 (18)** | **Safe (`p ≥ 211`)** | **Sound W17 (`570.65`)** | **`90p` (`86+4c`)** | **`757`** (`743`) | **`1.175e8`** | **`763.2h` (`31.8d`)** | **`1.31×`** | **`0.91×`** |
| **20 (19)** | **Hybrid (`p ≥ 127`)** | W15Sharp (`658.43`) | `104p` (`103+1c`) | `757` (`751`) | `3.107e8` | `5,500h` (`7.53 mo`) | `1.57×` | `1.00×` |
| **20 (19)** | **Hybrid (`p ≥ 127`)** | Old W17 (`623.36`) | `99p` (`98+1c`) | `739` (`719`) | `1.981e8` | `3,506h` (`4.80 mo`) | `1.00×` | `0.64×` |
| **20 (19)** | **Hybrid (`p ≥ 127`)** | **Sound W17 (`670.88`)** | **`106p` (`105+1c`)** | **`797`** (`761`) | **`3.736e8`** | **`6,613h` (`9.05 mo`)** | **`1.89×`** | **`1.20×`** |
| **20 (19)** | **Safe (`p ≥ 211`)** | W15Sharp (`658.43`) | `100p` (`99+1c`) | `859` (`839`) | `9.007e8` | `15,551h` (`1.77y`) | `1.52×` | `1.00×` |
| **20 (19)** | **Safe (`p ≥ 211`)** | Old W17 (`623.36`) | `95p` (`94+1c`) | `839` (`809`) | `5.940e8` | `10,256h` (`1.17y`) | `1.00×` | `0.66×` |
| **20 (19)** | **Safe (`p ≥ 211`)** | **Sound W17 (`670.88`)** | **`102p` (`101+1c`)** | **`859`** (`853`) | **`1.054e9`** | **`18,195h` (`2.08y`)** | **`1.77×`** | **`1.17×`** |
| **21 (20)** | **Hybrid (`p ≥ 127`)** | W15Sharp (`751.63`) | `118p` (`116+2c`) | `859` (`839`) | `2.339e9` | `48,444h` (`5.53y`) | `1.67×` | `1.00×` |
| **21 (20)** | **Hybrid (`p ≥ 127`)** | Old W17 (`712.62`) | `112p` (`110+2c`) | `839` (`809`) | `1.397e9` | `28,928h` (`3.30y`) | `1.00×` | `0.60×` |
| **21 (20)** | **Hybrid (`p ≥ 127`)** | **Sound W17 (`780.66`)** | **`122p` (`120+2c`)** | **`881`** (`863`) | **`3.175e9`** | **`65,770h` (`7.50y`)** | **`2.27×`** | **`1.36×`** |
| **21 (20)** | **Safe (`p ≥ 211`)** | W15Sharp (`751.63`) | `114p` (`112+2c`) | `941` (`929`) | `6.502e9` | `131,354h` (`14.98y`) | `1.72×` | `1.00×` |
| **21 (20)** | **Safe (`p ≥ 211`)** | Old W17 (`712.62`) | `108p` (`106+2c`) | `919` (`881`) | `3.775e9` | `76,264h` (`8.70y`) | `1.00×` | `0.58×` |
| **21 (20)** | **Safe (`p ≥ 211`)** | **Sound W17 (`780.66`)** | **`118p` (`116+2c`)** | **`983`** (`953`) | **`9.123e9`** | **`184,310h` (`21.03y`)** | **`2.42×`** | **`1.40×`** |

*(On `k = 18`, applying bonus `LagrangeTailCut2` gives `483.11` vs `483.33`, yielding the identical prime sets and `23.5h` / `2.83d` ETAs with `+0.22` nats extra margin.)*

---

## 6. Actionable Blueprint for Regenerating 100%-Sound `W17Quartic` Certificates

1. **Extend `QuarticFlagDispatch.lean` (`ab94855`) with two already-kernel-proved ingredients:**
   - Port `rhoT3w` and `PddLadder` (from `StagedCellsW17Quartic{18,19}.lean`) into `QuarticCellChainCert` — recovers **`10.5` to `41.3` nats** across `k = 12..21`.
   - Add an optional `HKZ-3` un-pooled `∑ t_l` track (`etaSq = 1`, `hkz3CertC16`) alongside `Vor2D` (`etaVor2D`) — recovers an extra **`1.04` to `3.33` nats** on `k = 12, 13, 14, 15, 18`.
2. **Use `checkRppColoopQuarticLevelBoundedQ` (`s ≤ n - a_supp`, NEVER dropping `s = 0`) + raised odd-Hadamard `r_hi`:**
   - Set `r_hi = [8, 9, 9, 9, 10, 11, 12, 12, 12, 13]` for `k = 12..21` (zero new `SpecCone` tables).
   - Drop Tier-B `r = 4` (`q14/q29/ex_list`) on `k = 16, 17` (`0.00` nat cost, simplifies Lean proof!).
   - Keep `C_pw = 27/20` Stage-0 (`0.00` nat penalty on `k = 12..18`, `+0.87` on `k = 19`).
3. **Production Deployment Decision by `k`:**
   - **`k = 12..17`:** Regenerate sound `StagedCellsW17Quartic{12..17}` immediately (`166.25 / 205.37 / 251.59 / 301.65 / 356.78 / 421.01`). **All 6 existing `proof_bundles` remain 100% covered (`NO GAP`, `+11.6` to `+23.6` nat margins).**
   - **`k = 18, 19`:** Regenerate sound `StagedCellsW17Quartic{18,19}` (`483.33 / 570.65`) — strictly beats `W15Sharp` (`-13.44 / -1.88` nats; `k = 18` stays sub-1-day Hybrid `~23.5h`!).
   - **`k = 20, 21`:** Keep `W15Sharp` (`658.43 / 751.63`) active until a tighter Stage-0 (`W`-coupled or Euclidean Stage-0 where `C_pw = 1`) breaks the `W ~ 2.85–3.20` ignition wall and unlocks the `-14` nat sound Stage-1 floor (`644.46 / 736.82`).

---

## 7. Reproducibility & Verification

- **Reproduce full `k = 12..21` audit:**
  ```bash
  nice -n 10 python3 scripts/probe_sound_w17_bounds.py --k 12..21 --workers 2 --json-out audit_sound_w17.json
  ```
- **Single-`k` quick audit (e.g., `k = 18`, `<= 1` core):**
  ```bash
  nice -n 10 python3 scripts/probe_sound_w17_bounds.py --k 18 --workers 1
  ```
- **Calibration checks passed:**
  - `0` cap-table diffs across all `n = 12..20` against `emit_w17_quartic_{k12_17,k18_19,k20_21}.py`.
  - Exact `QuarticSharpCore` `H_W` calculus matching Lean `H_val` to `< 0.03%`.
  - `100%` of `lr-wbounds pick-primes` outputs returned `verify_log_bound_cert_sub: PASS`.
  - `python3 -m py_compile scripts/probe_sound_w17_bounds.py`: PASS (Python 3.9 clean).
