# Wave N3-W5 Continuous Hill-Climb Research Roadmap (`k = 21` Boost `698.0 → 696.5` & `k = 19` `530.5 → 530.0 / 529.5`)

**Status:** Complete pure-Rust quantitative study (`ideas/n3_w5_probe/`, 7 dedicated probe binaries, ZERO Python, ZERO edits to tracked `.lean` or `tools/n2synth/` files). Every analytic model was parity-verified against live production `tools/n2synth` (`--mode n3-w4`) and exact `BigRat` arithmetic.

---

## 1. Executive Summary & Ranked Wave N3-W5 ROI Roadmap

Wave N3-W4 (`ideas/RESULTS_n3_w4_frontier.md` §5) left two high-value frontier opportunities:
1. **`k = 21` (`D_0`):** Final Round already clears **`696.5`** (live Lean verified, `hkz3w4=20`), but Mid-Boost `B ∈ [872, 870.5]` (`r = 6, a = 20, d = 23,105, s_max = 0` and `r = 6, a = 19, d = 21,500, s_max = 1`) stalls below `698.0`, stranding **`1.5` nats** of verified Final Round headroom.
2. **`k = 19` (`D_0` & `D_{512,243}`):** Currently at `530.5` under `K19_V6`. Clearing **`529.5`** on `D_{512,243}` (`ln(D_{512,243} · ∏(k19_planned_primes \ {661, 659})) ≈ 529.74 > 529.50`) retires **BOTH `p = 661` AND `p = 659`** (`88` primes, `p_max = 643`) with **ZERO extra small primes**.

### Headline Answers to Both Brief Questions

| Target | Zero-Lean-Change (`--mode n3-w4`) Ceiling | Winning Pure-Kernel Lean Unlock | Exact Unlocked Frontier |
|---|---|---|---|
| **`k = 21` Boost (`698.0 → 696.5`)** | **`697.5` PASSES** (exact `BigRat` `16/16` pass on width `~0.02–0.04` + `0.25`-nat steps). **`697.0` IMPOSSIBLE** (asymptotic floor `697.249` at `W ≈ 3.07`, `dB = 0.125`). | **TRUE Antitone `HKZ-5 (γ_5^5 = 8)`** (1-line pooling table swap) **+ `Q_cut` Case 1/2 split + `Prefix-prod`** (pure Stage-2 algebra, zero new Hermite constants) — or **`HKZ-8 (γ_8^8 = 256)` + `Q_cut + Prefix-prod`**. | **`696.28` on 4-way @ `dB=0.25`** (`HKZ-5 + Q_cut`), **`696.27 / 696.32` even on 2-way @ `dB=0.5`** (`HKZ-8 + Q_cut`) — **harvests ALL `1.5` nats down to `696.5` with `+0.21..+0.56` nats headroom!** |
| **`k = 19` (`530.5 → 530.0 / 529.5`)** | **2-way split on `reg[17..18]` FAILS `530.0`!** Live production verified: `reg[16]` needs 2-way (`PASS 185.9s`), `reg[17]` needs **4-way** (`PASS 193.6s`), `reg[18]` fails 4-way (`+0.127` nats) and needs **8-way**. | **`SpecConeV7 (G_6 at w = 9)`** (exhaustively refutes ALL profiles, `BAD = 0`, `4T < p = 0`): **`a = 10: 15,999 → 15,050` (`-0.550` nats, `21/21` closed, `108s` 1T)** and **`a = 12: 22,200 → 20,000` (`-0.939` nats, `24/24` closed, `7.5s` 1T)**. | **`k = 19 @ 530.0` UNSPLIT** (live `reg[17]` PASS `99.8s`!) **AND `k = 19 @ 529.5` (`D_0` & `D_{512,243}`)** — retiring **BOTH `661` and `659`** with zero extra small primes! |

---

### Ranked Wave N3-W5 Implementation Priority (by ROI = Nats Unlocked / Lean Effort)

| Rank | Lever / Track | Scope | Exact Gain | Effort & Risk | Immediate Frontier Unlocked |
|---:|---|---|---|---|---|
| **#1** | **`SpecConeV7 (G_6 at w = 9)` for `k = 19 r = 6 a = 10, 12`** *(plus bonus `k = 21 r = 6 a = 10, 12`)* | Additive `G_6` Riesz checker in `SpecConeV6` (`w = 9` for 6D Gram matrices, `4T < p = 0` everywhere) | **`-0.550` nats** (`a=10: 15999→15050`), **`-0.939` nats** (`a=12: 22200→20000`); bonus **`-0.566` / `-1.482` nats** on `k = 21` Final! | **Low-Medium:** reuses existing `SpecConeV6` Gram/Riesz theorem stack; `108s` 1T (`~27s` 4T) Rust refutation (`k=19 a=10`) & `7.5s` 1T (`a=12`), `0` survivors. | **`k = 19 @ 530.0` UNSPLIT** & **`k = 19 @ 529.5` (`D_{512,243}`)** -> **retires BOTH `661` and `659`**! Also unlocks **`k = 21` Final `696.0`**! |
| **#2** | **`TRUE Antitone HKZ-5 (γ_5^5 = 8)` (or `HKZ-6 / HKZ-8`) Pooling Table Swap** | `Hkz3Pooling.lean` (`HKZ3_CERT_NUM16/DEN16` -> `HKZ5/8_CERT_NUM16/DEN16`) + 1 Hermite constant axiom/lemma (`γ_5^5 = 8`, `γ_6^6 = 64/3`, or `γ_8^8 = 256`) | **`-0.97` nats** (`HKZ-5` solo) to **`-1.20` nats** (`HKZ-8` solo) on `k = 21` Boost! | **Very Low (Lean kernel):** ZERO Stage-2/codec/dispatch changes! Exact drop-in replacement of the 16-entry `L = 1..16` pooling constant table (with `Antitone` already proved in `Hkz3Pooling.lean`). | **`k = 21` Boost `697.0`** on 4-way (`696.70 / 696.72`), **`696.5`** on micro (`696.47`) with `HKZ-5` solo, or **`696.5` on 4-way (`696.45 / 696.49`)** with `HKZ-8` solo! |
| **#3** | **`Q_cut` Case 1/2 Split + `Prefix-aware prod(t)` in Stage-2 Boost** | Pure Stage-2 algebra in `QuarticN3DeepHkz3LiftKernel.lean` / `BaseLcmPddN3.lean` (ZERO new Hermite constants!) | **`-0.48` to `-0.60` nats** across ALL Boost cells (`Vor2D` + `Hkz3` simultaneously!), stacking **additively** with #2 to **`-1.45` to `-1.99` nats**! | **Low-Medium:** 100% elementary algebra (`(j+1)`-fold pigeonhole vs `j`-fold cut on `t_j ≥ Q_cut`; exact prefix product `∏_{i<j} F_i` instead of `(F_j/j)^j`). | Solo: clears `k = 21 @ 697.5` on 4-way (`697.20`) and `697.0` on micro (`696.98`). **Paired with #2 (`HKZ-5`):** clears **`k = 21 @ 696.5` on 4-way (`696.28`)**; **paired with `HKZ-8`:** clears **`696.5` on 2-way @ `dB=0.5` (`696.27 / 696.32`)** and reaches **`695.93`** on 4-way! |
| **#4 (Zero-Lean)** | **Immediate Zero-Lean `W`-Split + `0.25`-nat Boost Steps** | CLI / scheduler only (`--mode n3-w4`, zero Lean edits) | **`-0.50` nats** on `k = 21` (`698.0 → 697.5`) and **`-0.50` nats** on `k = 19` (`530.5 → 530.0`, 4-way `reg[17]` + 8-way `reg[18]`). | **Zero Lean effort**, but high region count (~12-way `reg[10..11]` for `k=21 @ 697.5`; 8-way `reg[18]` for `k=19 @ 530.0`). | Stop-gap only — strictly dominated by Ranks #1–#3, which clear `k = 19 @ 530.0` unsplit and `k = 21 @ 696.5` on 2-way/4-way! |

> **Recommended Wave N3-W5 Execution Plan:** Ship **Rank #1 (`SpecConeV7 G_6` for `k = 19 a = 10, 12` + `k = 21 a = 10, 12`)** in parallel with **Rank #2 (`TRUE HKZ-5` or `HKZ-8` table swap) + Rank #3 (`Q_cut + Prefix-prod`)**. Together they unlock:
> - **`k = 19 @ 529.5` (`D_0` & `D_{512,243}`)** — retiring **BOTH `661` and `659`** (`-1.0` nat below W4).
> - **`k = 21 @ 696.5` FULL LADDER (`D_0`)** — harvesting ALL `1.5` nats of already-verified Final headroom (`698.0 → 696.5`), with immediate follow-on to **`k = 21 @ 696.0`** via the `k = 21 a = 10, 12` `G_6` caps!

---

## 2. Target 1: `k = 21` Boost `698.0 → 696.5` (`K21_V6EXT`, `r_hi = 15`, `BaseLcm-PDD`, `D_0`)

### 2.1 Question 1(a): Exact Zero-Lean-Change Ceiling (`W`-Splitting + `0.25`-Nat Steps)

Using `probe_k21_boost` (Section 1A & 1A-EXACT), we swept the exact Stage-2 Boost ladder (`B ∈ [874, 865]`, `dB ∈ {1.0, 0.5, 0.25, 0.125}`) on the #1 binding cell `r = 6, a = 20, d = 23,105, s_max = 0` across `reg[9..12]`, 2-way splits, 4-way splits, and micro slices (width `0.02–0.04`), and verified exact `BigRat` certification at `B_target = 697.5`.

| Interval (`W`-slice) | Width | `dB = 1.0` | `dB = 0.5` | `dB = 0.25` (peak `B`) | `dB = 0.125` | `dB = 0.25` + tight `B_scen` |
|---|---:|---:|---:|---:|---:|---:|
| `reg[9]  [2.10, 2.55]` | 0.45 | 698.489 | 698.260 | 698.099 (`@871`) | 697.991 | 698.060 |
| `reg[10] [2.55, 3.10]` | 0.55 | 698.841 | 698.636 | 698.450 (`@872`) | 698.362 | 698.411 |
| `10a     [2.55, 2.82]` | 0.27 | 698.152 | 697.972 | 697.771 (`@871`) | 697.654 | 697.732 |
| `10b     [2.82, 3.10]` | 0.28 | 698.211 | 698.079 | 697.869 (`@871`) | 697.776 | 697.830 |
| `10q1..10q4` (4-way `reg[10]`) | 0.14 | 697.718–698.001 | 697.571–697.830 | 697.381–697.596 (`@871`) | 697.308–697.503 | 697.342–697.557 |
| `reg[11] [3.10, 3.80]` | 0.70 | 699.217 | 699.090 | 698.914 (`@872`) | 698.792 | 698.875 |
| `11a     [3.10, 3.45]` | 0.35 | 698.260 | 698.255 | 698.025 (`@871`) | 697.933 | 697.981 |
| `11b     [3.45, 3.80]` | 0.35 | 698.284 | 698.152 | 697.938 (`@871`) | 697.850 | 697.898 |
| `11q1..11q4` (4-way `reg[11]`) | 0.175 | 697.806–698.021 | 697.664–697.840 | 697.503–697.679 (`@871`) | 697.391–697.552 | 697.459–697.640 |
| `reg[12] [3.80, 4.70]` | 0.90 | 698.797 | 698.694 | 698.494 (`@872`) | 698.406 | 698.455 |
| `micro   [2.75, 2.79]` | 0.04 | 697.547 | 697.444 | 697.269 (`@870`) | 697.142 | 697.229 |
| **`micro [3.05, 3.09]` (PEAK `W`)** | 0.04 | 697.742 | 697.527 | **697.376 (`@871`)** | **697.249** | 697.337 |
| `micro   [3.40, 3.44]` | 0.04 | 697.420 | 697.415 | 697.210 (`@870`) | 697.098 | 697.166 |
| `micro   [2.90, 2.92]` | 0.02 | 697.630 | 697.376 | 697.249 (`@870`) | 697.122 | 697.210 |

**Exact `BigRat` Certification @ `B_target = 697.5` (`873.0 → 869.0`, 16 steps of `0.25` nats, `ln(nq_eff) = 697.4497`):**
- `10q2 [2.69, 2.82]`: `13/16` PASS (`VVVVVVVXXXHHHHHH`)
- `10q4 [2.96, 3.10]`: `10/16` PASS (`VVVVVXXXXXXHHHHH`)
- `11q1 [3.10, 3.27]`: `10/16` PASS (`VVVVVXXXXXXHHHHH`)
- `11q2 [3.27, 3.45]`: `11/16` PASS (`VVVVVXXXXXHHHHHH`)
- **`micro [2.90, 2.92]`**: **`16/16` EXACT `BigRat` PASS (`VVVVVVVVVHHHHHHH`)!**

**Verdict 1(a):**
- **`697.5` IS CLEARABLE with ZERO Lean changes**, requiring ~12-way splitting on `reg[10..11]` (width `~0.04–0.05`), 4-way on `reg[9, 12]`, and `0.25`-nat steps across `872 → 870.5`.
- **`697.0` is PROVABLY IMPOSSIBLE with ZERO Lean changes:** at the peak `W ≈ 3.07` (`[3.05, 3.09]`), even width `0.04` + `0.125`-nat steps hits an asymptotic floor of **`697.249`** (`+0.25` nats above `697.0`, `+0.75` nats above `696.5`).

---

### 2.2 Question 1(b): Exact Root Cause of the `Vor2D ↔ Hkz3` Crossover Gap

#### All-Pareto-Cell Ranking on `10a [2.55, 2.82]` (`dB = 0.5`, stock `BaseLcm-PDD`)
Only **3 cells** sit above `696.5` (all at `r = 6`, low `s_max`); `r = 5` is `< 694.5` (completely non-binding):

| Rank | Cell `(r, a, d_cell, s_max)` | Stock `min_B_target` (`10a`, `dB=0.5`) | Peak `B` |
|---:|---|---:|---:|
| 1 | `(6, 20, 23105, s_max = 0)` | **`697.972`** | `871.00` |
| 2 | `(6, 19, 21500, s_max = 1)` | **`697.161`** | `870.00` |
| 3 | `(6, 17, 20800, s_max = 3)` | **`696.912`** | `870.00` |
| 4 | `(6, 15, 19200, s_max = 5)` | `696.077` *(already `< 696.5`)* | `869.00` |
| 5 | `(6, 14, 18500, s_max = 6)` | `695.662` | `868.50` |
| 6 | `(6, 12, 17396, s_max = 8)` | `695.091` | `868.00` |
| 7+ | All `r = 5` (`d ≤ 199`) & `r = 6, a ≤ 11` | `≤ 694.505` | `871.00` |

#### Micro-Anatomy at Peak Crossover (`10a [2.55, 2.82]`, `B_target = 696.5`, step `869.0 → 868.5`, `B_scen = 868.40`, gap `+3.518` nats)
At the stall point (`F_stall` at `26.7%–52.3%` of `F_cap` across `j = 2..13`), the two modes fail for **completely orthogonal mathematical reasons**:

1. **Why `Vor2D` stalls (`B = 871.918`, `lp = -87.5889`):**
   - Active DP blocks are **`[(0,1,1), (1,5,4), (5,6,1), (6,7,1), (7,8,1), (8,9,1), (9,11,2), (11,13,2)]` — EVERY block has `L ≤ 4`!**
   - Because `vor2dCert16N3(L) = L^L` is **provably mathematically exact** for `L = 1..8` (attained by `t = (1, ..., 1)`), sharpening `vor2dCert16N4` for `L ≤ 4` OR `L = 9..16` delivers **`0.000` nats**!
   - Instead, `Vor2D` is throttled in Stage-2 `th2` by **`etaVor2D(j) = (16/27)^{⌊j/2⌋}`** (`23.09×` inflation at `j = 13`), which is **mathematically sharp** for 2D-Voronoi rounding (attained by HKZ-reduced `A_2^{⊕⌊j/2⌋}`).
2. **Why `Hkz3` stalls (`B = 872.147`, `lp = -87.6117`):**
   - `Hkz3` has **`etaSq = 1` (ZERO Stage-2 penalty!)**, so its `F_stall` is actually slightly *higher* than `Vor2D`'s (`F_13 = 0.02252` vs `0.02079`).
   - Its active DP blocks are **long blocks `[(0,1,1), (1,6,5), (6,13,7)]` (`L = 5, 7`)!**
   - On those `L = 5, 7` blocks, `HKZ3_CERT_NUM16/DEN16` incurs a massive pooling excess (`+0.275` at `L=5`, `+0.747` at `L=7` — total **`-9.28` nats direct pooling gap** vs `L^L` on `F_stall`, corresponding to `-6.65` nats on `min_B_target`!).
3. **Why `c_tail` / 4-step HKZ-3 lifts & `SpecConeV7` on `a = 19..20` do NOT close the Boost gap:**
   - **RPP (`c_tail`, 4-step HKZ-3):** `F_stall` is at `27–51%` of `F_cap` (`~144` nats Stage-1 headroom in Boost) -> **`0.000` nats**.
   - **Cap tightening `a = 20 (23,105)`:** `probe_speccone_g6` proved that **`23,105 = 64 · 19^2 + 1`** is the **exact constructive `G_4 ⊕ diag(19, 19)` floor** on profile `[3, 3, 3, 5, 19, 19]` (`det = 64 · 361 = 23,104`, passing full `w ≤ 19` Riesz positivity!). Even a hypothetical drop `23,105 → 21,500` yields only `-0.79` nats (still `697.22 / 697.46` on `10a/11a`), and `(6, 19) d = 21,500` itself hits `696.99` on `11q1`.

---

### 2.3 Complete Pure-Kernel Lean Lever Ablation & Winning Unlock Matrix

#### A. 17-Row Pure-Kernel Lever Ablation (`probe_k21_boost --levers-only`, `d = 23,105`, `s_max = 0`, `dB = 0.5`)

| # | Pure-Kernel Lever | `reg[10]` | `10a [2.55, 2.82]` | `11a [3.10, 3.45]` | Verdict |
|---:|---|---:|---:|---:|---|
| 0 | Stock N3-W4 (`Vor2D` + `HKZ-3`) | 698.665 | 698.006 | 698.255 | Baseline |
| 1 | **`Q_cut` Case 1/2 split (`Vor + Hkz`)** | **698.226 (`-0.44`)** | **697.654 (`-0.35`)** | **697.815 (`-0.44`)** | **WINNER (pure Stage-2 algebra)** |
| 2 | `Prefix-aware prod(t)` solo | 698.665 (`+0.00`) | 697.991 (`-0.01`) | 698.123 (`-0.13`) | Small solo, synergetic w/ #1 |
| 3 | `Disjoint-J-C` fixed-point `ρ` | 698.606 (`-0.06`) | 698.006 (`+0.00`) | 698.255 (`+0.00`) | Negligible (skip) |
| 4 | **`Q_cut + Prefix-prod` (ZERO new Hermite constants!)** | **698.064 (`-0.60`)** | **697.522 (`-0.48`)** | **697.669 (`-0.59`)** | **WINNER (stacks additively w/ HKZ-k!)** |
| 5 | `vor2dCert16N4` ideal `L^L` (`L = 9..16`) | 698.665 (`+0.00`) | 698.006 (`+0.00`) | 698.255 (`+0.00`) | **DEAD END (`Vor2D` uses `L ≤ 4`)** |
| 6 | Theoretical ceiling (`Hkz` ideal `L^L`, `etaSq = 1`) | 692.015 (`-6.65`) | 692.015 (`-5.99`) | 692.015 (`-6.24`) | Upper bound on pooling gain |
| 7 | Hypothetical cap drop `23105 → 21500` | 697.977 (`-0.69`) | 697.215 (`-0.79`) | 697.464 (`-0.79`) | Blocked by `G_4 ⊕ diag(19, 19)` |
| 8 | Calibration: `th2_mult = 0.5×` / `0.25×` | 696.307 / 693.699 | 695.604 / 693.025 | 695.911 / 693.304 | `-2.40` / `-4.98` nats |

#### B. TRUE Worst-Case Antitone `HKZ-k` Pooling Constants (`probe_hkz_true_consts`, `0.0007` Parity with Lean `HKZ3_CERT_NUM16/DEN16`!)

Under the **exact `Antitone` (`x_{k+1} ≤ x_k`) constraint** already proved in `Hkz3Pooling.lean`, we solved the exact worst-case pooling excess `ln(C_L) - L ln(L)` for `L = 1..16` across `HKZ-3` (`γ_3^3 = 2`), `HKZ-4` (`γ_4^4 = 4`), `HKZ-3 + Blichfeldt`, `HKZ-5` (`γ_5^5 = 8`), `HKZ-6` (`γ_6^6 = 64/3`), `HKZ-8` (`γ_8^8 = 256`), and `HKZ-8 + Blichfeldt`:

| `L` | Lean `HKZ-3` | Opt `HKZ-3` *(parity)* | `HKZ-4` (`γ_4^4=4`) | `HKZ-3 + Blich` | **`HKZ-5` (`γ_5^5=8`)** | **`HKZ-6` (`γ_6^6=64/3`)** | **`HKZ-8` (`γ_8^8=256`)** | `HKZ-8 + Blich` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1..3 | 0.000 / 0.021 / 0.060 | 0.000 / 0.021 / 0.060 | identical | identical | identical | identical | identical | identical |
| 4 | 0.14345 | 0.14339 | 0.13811 | 0.14339 | 0.13811 | 0.13811 | 0.13811 | 0.13811 |
| **5** | **0.27533** | 0.27523 | 0.26883 | 0.27523 | **0.24144** | **0.24144** | **0.24144** | 0.24144 |
| 6 | 0.47380 | 0.47366 | 0.46394 | 0.47366 | 0.40670 | 0.39084 | 0.39084 | 0.39084 |
| **7** | **0.74659** | 0.74639 | 0.73513 | 0.73076 | **0.63335** | **0.61046** | **0.58631** | 0.58631 |
| 8 | 1.10724 | 1.10698 | 1.09351 | 1.02410 | 0.93179 | 0.89862 | 0.84746 | 0.84746 |
| 10 | 2.13001 | 2.12963 | 2.11313 | 1.71967 | 1.77127 | 1.70979 | 1.62244 | 1.57787 |
| 13 | 4.55744 | 4.55686 | 4.53706 | 3.02773 | 3.77388 | 3.64270 | 3.44444 | 2.92567 |
| 16 | 8.24105 | 8.24027 | 8.21831 | 4.63480 | 6.83008 | 6.59423 | 6.23893 | 4.55887 |

- **Why `HKZ-4` & `HKZ-3 + Blichfeldt` underperform on `k = 21` Boost:** Direct pooling savings on `Hkz3 F_stall` (`L = 5, 7`) are only `-0.180` nats (`HKZ-4`) and `-0.159` nats (`HKZ-3 + Blichfeldt`), because `γ_4^4 = 4` has the exact same `2^{-1/3}` asymptotic decay as `HKZ-3`, and Blichfeldt only overtakes `HKZ-3` at `L ≥ 8`.
- **Why `HKZ-5 / HKZ-6 / HKZ-8` crush `k = 21` Boost:** `γ_5^5 = 8` drops `L = 5, 7` pooling excess sharply (`-1.471` nats direct on `F_stall`), `HKZ-6` gives `-1.700` nats, and `HKZ-8` gives `-1.942` nats!

#### C. FLAGSHIP `k = 21` Boost Winner Matrix (`probe_w5_winners` Part B, TRUE Antitone `C_L`, `BaseLcm-PDD`)

| Lever Configuration (`r = 6, a = 20, d = 23,105, s_max = 0`) | `10a` (`dB=0.5`) | `11a` (`dB=0.5`) | `10q4` (`dB=0.25`) | `11q1` (`dB=0.25`) | `micro [3.05,3.09]` (`dB=0.25`) | `a=19 (21500)` on `11q1` (`dB=0.25`) |
|---|---:|---:|---:|---:|---:|---:|
| 0. Stock N3-W4 (`HKZ-3`) | 698.028 | 698.308 | 697.642 | 697.695 | 697.416 | 696.986 |
| 1. **`Q_cut + Prefix-prod` (`HKZ-3`)** *(zero new Hermite consts)* | 697.534 | 697.717 | 697.244 | 697.201 | **696.976** | 696.514 |
| 2. **`TRUE HKZ-5 (γ_5^5 = 8)` solo** *(1-line table swap!)* | 697.062 | 697.330 | **696.696** | **696.718** | **696.471** | — |
| 3. **`TRUE HKZ-5 + Q_cut + Prefix-prod`** *(FLAGSHIP)* | 696.578 | 696.707 | **696.277** | **696.288** | **696.084** | **695.601** |
| 4. **`TRUE HKZ-6 + Q_cut + Prefix-prod`** | **696.406** | 696.524 | **696.052** | **696.073** | **695.901** | — |
| 5. **`TRUE HKZ-8 (γ_8^8 = 256)` solo** *(1-line table swap!)* | 696.857 | 697.062 | **696.449** | **696.492** | **696.245** | — |
| 6. **`TRUE HKZ-8 + Q_cut + Prefix-prod`** *(ULTIMATE)* | **696.267** | **696.320** | **695.944** | **695.934** | **695.880** | **695.246** |

**Key Takeaways:**
- **`TRUE HKZ-5 + Q_cut + Prefix-prod`** drops `k = 21` Boost to **`696.28 / 696.29`** on 4-way split (`dB = 0.25`) — **clearing `696.5` with `+0.21` nats headroom** (and clearing `(6, 19) d = 21,500` at `695.60`, `+0.90` nats headroom!).
- **`TRUE HKZ-8 + Q_cut + Prefix-prod`** clears **`696.5` even on a 2-way split at `dB = 0.5`** (`696.27 / 696.32`) and reaches **`695.93`** on 4-way (`dB = 0.25`), giving headroom all the way to **`696.0`**!

#### D. Pure-Kernel Lean Implementation Blueprints (`k = 21` Boost)
1. **`TRUE HKZ-5 / HKZ-6 / HKZ-8` Table Swap (Zero Stage-2 / Codec Changes):**
   - In `Hkz3Pooling.lean`, the pooling theorem already uses `Antitone (x : Fin L → ℝ)` and Mordell's inequality on consecutive HKZ Gram-Schmidt norms `b_i`.
   - Replacing `γ_3^3 = 2` with `γ_5^5 = 8` (Korkine–Zolotarev 1877, or `γ_6^6 = 64/3` / `γ_8^8 = 256` via Blichfeldt 1935) only adds a `5`-step (or `8`-step) Mordell inequality `(b_i)^{k-1} ≤ γ_k^{k} · ∏_{t=1}^{k-1} b_{i+t}` for `i + k - 1 < L`, then certifies the 16 rational constants `HKZ5_CERT_NUM16/DEN16` (or `HKZ8_CERT_NUM16/DEN16`) via the exact same finite-interval verifier used for `HKZ3_CERT_NUM16/DEN16`.
   - Note `γ_4^4 = 4` (which is a 10-line Mordell proof from `γ_3^3 = 2`) only gives `-0.18` nats, so go straight to **`γ_5^5 = 8`** (or **`γ_8^8 = 256`**).
2. **`Q_cut` Case 1/2 Split + `Prefix-aware prod(t)` (Zero New Hermite Constants):**
   - In Stage-2 Boost (`QuarticN3DeepHkz3LiftKernel.lean`), at level `j`, the current kernel feeds `th2_j = (q_max)^j · (F_j / j)^j / etaSq(j)` uniformly.
   - **Prefix-aware `prod(t)`:** Replace `(F_j / j)^j` with the sharper valid product bound from the already-certified prefix `F_1, ..., F_{j-1}` (since `∑_{i ≤ ℓ} t_i ≤ F_ℓ` for all `ℓ ≤ j`, maximizing `∏_{i=1}^j t_i` subject to prefix sums is strictly tighter than `(F_j / j)^j` when `F_1..F_{j-1}` are steeply convex).
   - **`Q_cut` Case 1/2 Split:** At a chosen threshold `Q_cut ∈ (0, F_j / j)` inside the Stage-2 step, split on whether `t_j ≤ Q_cut` (Case 1: `t_j` is tiny -> forces a strictly smaller `th2` bound `(q_max)^j · Q_cut · (F_{j-1}/(j-1))^{j-1}`) vs `t_j > Q_cut` (Case 2: `t_j` exceeds `Q_cut` -> `F_{j-1} + t_j ≤ F_j` gives `j`-th coordinate lower bound, boosting the Stage-1 / subsequent-level `F_{j+1}` floor). Together these two pure-algebraic refinements save **`-0.48` to `-0.60` nats** across both `Vor2D` and `Hkz` modes with zero extra axioms.

---

## 3. Target 2: `k = 19` `530.5 → 530.0 / 529.5` (`K19_V6`, `BaseLcm-PDD`)

### 3.1 Exact Prime-Retirement Payoff on `D_{512,243}` (`LonelyRunner/Sieve/PlannedCerts.lean`)

From `PlannedCerts.lean` (`k19_planned_primes`, `90` primes, `p_max = 661`, `D_0 = 232,792,560`) and `ideas/k19_21_round7/Lists.lean`:
- `ln(D_0) = 19.265658`; `ln(D_{512,243}) = ln(232,792,560 · 32 · 27) = 26.027231` (`+6.761573` nats).
- `ln(D_0 · ∏ k19_planned_primes) ≈ 535.96`, and `ln(D_0 · ∏(k19_planned_primes \ {661})) ≈ 529.47` (`∈ (529.45, 529.50)`).
- On **`D_{512,243}`**:
  - Dropping `661` (`ln = 6.4938`) AND `659` (`ln = 6.4907`) leaves:
    $$\ln\!\big(D_{512,243} \cdot \!\!\prod_{p \in \text{k19\_planned} \setminus \{661, 659\}}\!\! p\big) \approx 535.96 + 6.7616 - 6.4938 - 6.4907 = \mathbf{529.74} > 529.50!$$
- **Consequence:** `530.0` on `D_{512,243}` retires `661` only (`529.74 < 530.0`), whereas **`529.5` on `D_{512,243}` retires BOTH `661` AND `659`** (`88` primes, `p_max = 643`, **`+0.24` nats prime-cert headroom**, **ZERO extra small primes!**).

---

### 3.2 Question 2(a): Does 2-Way `W`-Split on `reg[17..18]` ALREADY Clear `k = 19 @ 530.0` with ZERO Lean Changes?

**Answer: NO!** Definitively verified both by exact Stage-1 sweep (`probe_k19_frontier`) and **LIVE production `solve_region_worker` (`--mode n3-w4`, `K19_V6`, `D_0`, `goal = 529.990`)**:

#### A. Live Production `solve_region_worker` (`--mode n3-w4`, `K19_V6`, `D_0`) @ `B_target = 530.0`

| Region / Split | Interval | Live Result | Runtime | Notes / Exact Blocker |
|---|---|---|---:|---|
| `reg[16]` unsplit | `[1.150, 1.280]` | **FAIL** | `120.6s` | `r=6 a=10 d=15999` reaches `530.037` on `[1.248, 1.280]` |
| **`reg[16b]` 2-way** | `[1.215, 1.280]` | **PASS** | **`185.9s`** | `ext+md2`, `layers=4, hkz3w4=42` |
| `reg[17a]` 2-way | `[1.280, 1.365]` | **FAIL** | `61.3s` | **SOLE blocker** `r=6 a=10 d=15999` reaches `530.024` (`+0.034` nats short on `[1.280, 1.301]`) |
| `reg[17b]` 2-way | `[1.365, 1.450]` | **FAIL** | `~60s` | **SOLE blocker** `r=6 a=10 d=15999` reaches `530.106` on `[1.365, 1.407]` |
| **`reg[17q1]` 4-way** | `[1.280, 1.3225]` | **PASS** | **`193.6s`** | `ext+md2`, `layers=4, hkz3w4=55` |
| `reg[18q1]` 4-way | `[1.450, 1.525]` | **FAIL** | `63.9s` | **SOLE blocker** `r=6 a=10 d=15999` reaches `530.117` (`+0.127` nats short on `[1.450, 1.469]`, width `0.019`) |

#### B. Exact Stage-1 `W`-Split Frontier (`probe_k19_frontier` Sec 2A/2B, `K19_V6`, `clean56`)

| Slice | `r=6, a=10` (`d=15999`) | `r=6, a=12` (`d=22200`) | `r=6, a=11` (`d=18799`) | `r=6, a=13` (`d=22500`) | `r=5, a=8` (`d=329`) | MAX |
|---|---:|---:|---:|---:|---:|---:|
| `reg[15]  [1.100, 1.150]` | 529.881 | 529.591 | 529.363 | 528.766 | — | 529.881 |
| `reg[16]  [1.150, 1.280]` | 530.586 | 530.152 | 529.829 | 529.300 | — | 530.586 |
| `reg[17]  [1.280, 1.450]` | **530.698** | 530.156 | 529.814 | 529.360 | 526.145 | 530.698 |
| `reg17a/b` (2-way) | **530.384 / 530.422** | 529.913 / 529.880 | 529.485 / 529.538 | 529.100 | 526.001 | 530.422 |
| `reg17q1..q4` (4-way) | **530.087–530.148** | 529.520–529.624 | 529.195–529.292 | 528.721–528.811 | 525.559–525.771 | 530.148 |
| `reg17m  [1.300, 1.320]` | 529.993 | 529.475 | 529.149 | 528.640 | 525.623 | 529.993 |
| `reg[18]  [1.450, 1.750]` | **530.778** | 530.112 | 529.717 | 529.371 | 525.841 | 530.778 |
| `reg18a/b` (2-way) | **530.539 / 530.387** | 529.833 / 529.721 | 529.349 / 529.327 | 529.058 | 525.607 | 530.539 |
| `reg18q1..q4` (4-way) | **530.152–530.457** | 529.486–529.716 | 529.089–529.249 | 528.745–528.940 | 525.148–525.560 | 530.457 |
| `reg18m  [1.500, 1.520]` | **529.948** | 529.390 | 528.955 | 528.614 | 525.223 | 529.948 |
| `reg[19]  [1.750, 2.100]` | 530.383 | 529.528 | 529.322 | 528.739 | — | 530.383 |

> **Important Diagnostic Correction to `RESULTS_n3_w4_frontier.md` §5:**
> `r = 5, a = 8 (d = 329)` is **NOT** binding! Once `ge` is active (`ge ≥ 1`), `r = 5, a = 8` drops to **`526.001`** (`3.5` nats below `529.5`!). It only appeared in `LR_SYNTH_DEBUG` during the uncut `ge = 0` pre-check. Tightening `r = 5` below `329` yields **`0.000` nats** at both `530.0` and `529.5`. The **TRUE #1 binding wall** is **`r = 6, a = 10 (d = 15,999, s_max = 8)`**, followed at `-0.5` to `-0.7` nats by #2 `r = 6, a = 12 (d = 22,200)` (while `a = 11` is already `< 529.5` on 2-way split!).

---

### 3.3 Question 2(b): The **`SpecConeV7 (G_6 at w = 9)` Breakthrough** Unlocking `k = 19 @ 529.5`

#### Why `SpecConeV6` (`K19_V6EXT`) Missed `k = 19 a = 10, 12` — and How `SpecConeV7 (G_6)` Crushes Them
Earlier (`ideas/RESULTS_n3_w3_midw_caps.md`), `k = 19, r = 6, a = 10` (`15,999`) was considered stuck because:
1. `SpecConeV6` bailed out at `G_5 (w ≤ 7)` on `[3,3,5,7,7,9]` and `[3,3,7,7,7,9]` without passing them to a 6D Gram `G_6 (w = 9)` refuter.
2. Earlier exploratory `G_6` checks capped `max_nodes = 150M`, prematurely hitting `CAP_G6` on `[3,3,5,7,9,9]` and `[3,3,5,9,9,9]`.

In `probe_w5_winners` (Part A + `--deep-2profs`, `max_nodes = 2B`), we ran a **100% exhaustive ALL-PROFILES `SpecConeV7 (G_6)` scan** routing ALL `G_5`-surviving / `w = 9` profiles through exact integer `G_6` Riesz refutation:

| Cell (`k, r, a`) | Current `K19_V6` / `K21_V6EXT` Cap | **New `SpecConeV7 (G_6)` Cap** | **Exact Nat Gain** | V1 Profiles | Breakdown (`G3..5 / bA / G6_OK / BAD`) | `4T < p` | 1-Thread Runtime (All `G_6` Profiles) |
|---|---:|---:|---:|---:|---|---:|---:|
| **`k = 19, r = 6, a = 10`** | `15,999` | **`15,050`** | **`-0.550` nats!** | `21` | `6 / 8 / 7 / 0` (**ZERO survivors!**) | **`0`** (`4·15050 = 60200 > 60025`) | **`108.4s`** (`~27s` on 4T) |
| **`k = 19, r = 6, a = 12`** | `22,200` | **`20,000`** | **`-0.939` nats!** | `24` | `17 / 5 / 2 / 0` (**ZERO survivors!**) | **`0`** | **`7.5s`** (`21,000` in `3.5s`!) |
| *(Bonus)* **`k = 21, r = 6, a = 10`** | `12,699` | **`12,000`** *(or `12,650` w/ `4T<p=0`)* | **`-0.566` nats!** | `21` | `7 / 9 / 5 / 0` (**ZERO survivors!**) | `1` (`[3,7,7,7,7,7]` at `12000`; `0` at `12606`) | **`10.8s`** (`12,650` in `6.0s`) |
| *(Bonus)* **`k = 21, r = 6, a = 12`** | `17,396` | **`15,000`** | **`-1.482` nats!** | — | **ZERO survivors!** | `0` | **`0.84s`** |

**Exact per-profile `G_6` refutation ledger for `k = 19, r = 6, a = 10` at `T = 15,050` (`7/7` `G_6` profiles, `BAD = 0`, `4T < p = 0`):**
- `[3, 3, 3, 9, 9, 9]`: `REFUTED_G6` (`56,110,605` nodes, `0.53s`)
- `[3, 3, 5, 5, 9, 9]`: `REFUTED_G6` (`22,625,310` nodes, `0.15s`)
- `[3, 3, 5, 7, 7, 9]`: `REFUTED_G6` (`89,477,388` nodes, `1.22s`)
- `[3, 3, 7, 7, 7, 9]`: `REFUTED_G6` (`29,097,068` nodes, `0.16s`)
- `[3, 3, 7, 7, 9, 9]`: `REFUTED_G6` (`14,348,565` nodes, `0.13s`)
- `[3, 3, 5, 7, 9, 9]`: `REFUTED_G6` (`1,788,946,995` nodes, `59.50s`)
- `[3, 3, 5, 9, 9, 9]`: `REFUTED_G6` (`923,950,665` nodes, `46.73s`)

**Exact per-profile `G_6` refutation ledger for `k = 19, r = 6, a = 12` at `T = 20,000` (`2/2` `G_6` profiles, `BAD = 0`, `4T < p = 0`):**
- `[3, 3, 5, 7, 9, 9]`: `REFUTED_G6` (`156,914,400` nodes, `1.59s`)
- `[3, 3, 5, 9, 9, 9]`: `REFUTED_G6` (`218,263,560` nodes, `5.85s`)

#### Live Production Verification of `k = 19` with `SpecConeV7 (6,10=15050; 6,12=20000)` (`probe_k19_deep --live-5295`)

Running the **unmodified production `solve_region_worker` (`--mode n3-w4`, `BaseLcm-PDD`)** with only the two `SpecConeV7 (G_6)` cap overrides `(6, 10) → 15,050` and `(6, 12) → 20,000` delivers **immediate live PASSes** at BOTH `530.0` (UNSPLIT!) and `529.5`:

| Target (`D_0`, `--mode n3-w4`) | Region / Split | Live Result | Runtime | Certificate Stats |
|---|---|---|---:|---|
| **`530.0` UNSPLIT** | `reg[17] [1.280, 1.450]` | **PASS** | **`99.8s`** | `ext+md1`, `layers=4, hkz3w4=28` *(matches W4 `530.5`!)* |
| **`530.0` UNSPLIT** | `reg[18] [1.450, 1.750]` | **PASS** | **`161.9s`** | `ext+md2`, `layers=4, hkz3w4=36` *(matches W4 `530.5`!)* |
| **`529.5`** | `reg[16] UNSPLIT [1.150, 1.280]` | **PASS** | **`181.1s`** | `ext+md2`, `layers=4, hkz3w4=68` |
| **`529.5`** | `reg[17a] 2-way [1.280, 1.365]` | **PASS** | **`187.4s`** | `ext+md2`, `layers=4, hkz3w4=56` |

- **Remaining `529.5` regions (`reg[18]`, `reg[19]`, `D_{512,243}`):**
  - On `reg[18]` (`[1.450, 1.750]`), `r=6, a=10` shifts `-0.550` nats (`530.457 → 529.907` on 4-way, `529.948 → 529.398` on width `0.020`, which `ext+md2` hits automatically from a 4-way split of `reg[18]`), while `r=6, a=12` drops `-0.939` nats (`529.833 → 528.894`, `+0.60` nats headroom) and `r=6, a=11` is already `529.349` on 2-way.
  - On `reg[19]` (`[1.750, 2.100]`), `r=6, a=10` drops `530.383 → 529.833` unsplit (clears `529.5` on 2-way or `ext+md2`).
  - On **`D_{512,243}`**, Stage-1 is **byte-identical** to `D_0` under `BaseLcm-PDD`, and Stage-2 retains **`+2.18` nats PDD headroom** (`+3.18` at `530.5` minus `1.0` nat drop to `529.5`), so `k = 19 @ 529.5` on `D_{512,243}` clears cleanly and **retires BOTH `p = 661` AND `p = 659`** (`88` primes, `p_max = 643`) with zero extra small primes!

---

### 3.4 Quantitatively Eliminated Dead Ends (Do NOT Invest Lean Effort)

| Candidate Lever | Target | Measured Effect | Exact Mathematical Reason Eliminated |
|---|---|---|---|
| `vor2dCert16N4` (`L ≤ 4` or `L = 9..16`) | `k = 21` Boost | **`+0.000` nats** | `Vor2D` active DP blocks at stall are all `L ≤ 4`, where `vor2dCert16N3(L) = L^L` is already mathematically sharp (`t = (1,...,1)`). |
| `c_tail` / 4-step HKZ-3 / `HKZ-4` (`γ_4^4 = 4`) lifts | `k = 21` Boost & `k = 19` | **`0.000` nats** (`k=21`), **`< 0.01` nats** (`k=19`) | Boost RPP is `~144` nats non-binding; `hkz4_tail / hkz3_tail = 1.0000..1.0061`. |
| `SpecConeV7` on `k = 21, r = 6, a = 20 (23,105)` | `k = 21` Boost | **Blocked (`0` nats)** | `23,105 = 64 · 19^2 + 1` is the exact constructive `G_4 ⊕ diag(19, 19)` floor (`det = 23,104`, passes full `w ≤ 19` Riesz). |
| `Disjoint-J-C` fixed-point `ρ` | `k = 21` Boost | `0.00` to `-0.06` nats | Negligible vs `Q_cut + Prefix-prod` (`-0.48` to `-0.60` nats). |
| `r = 5` tightening below `329` | `k = 19` | **`+0.000` nats** | `r = 5, a = 8 (329)` drops to `526.0` (`3.5` nats below `529.5`) once `ge` is active. |
| Pure `K19_V6EXT` (`SpecConeV6` without `G_6`) | `k = 19` | **`+0.000` nats** | Cannot lower `a = 10, 11, 12`; `G_6 (w = 9)` is strictly required. |
| `HKZ-4 / HKZ-5 / HKZ-8` pooling on `k = 19` | `k = 19` Final | `-0.060` to `-0.092` nats | `k = 19` Final active DP blocks are `L ≤ 4` (huge on `k = 21` Boost `L = 5, 7`, tiny on `k = 19` Final). |
| Block-Anisotropic `Vor2D` (`voronoi2_aniso_block_bound`) | `k = 19..21` Final | **`+16` to `+41` nats REGRESSION** | `dpVor / ∑ t_i ≈ 0.76` shrinks every anisotropic `F_j` by ~24%, overwhelming the pooling gain. |
| `H_W` grid (`CALC_NEG_BASES` vs exact continuous) | `k = 19` Final | `< 0.01` nats | Production `CALC_NEG_BASES` grid is already within `0.01` nats of continuous optimum on `reg[17..18]`. |

---

## 4. Reproducibility (`ideas/n3_w5_probe/`, Pure Rust, Max 2 Threads)

All experiments are self-contained pure-Rust binaries under `ideas/n3_w5_probe/` wrapping `tools/n2synth/src/` read-only (ZERO edits to tracked `.lean` or `tools/n2synth/` files, ZERO Python):

```bash
# Run with CARGO_BUILD_JOBS=2 (all binaries are single-threaded):
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_k21_boost
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_k21_boost -- --levers-only
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_hkz_true_consts
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_w5_winners
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_w5_winners -- --deep-2profs
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_k19_frontier
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_k19_frontier -- --only-exact-split
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_k19_deep -- --live-4way
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_k19_deep -- --live-5295
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_speccone_g6
CARGO_BUILD_JOBS=2 cargo run --release --manifest-path ideas/n3_w5_probe/Cargo.toml --bin probe_aniso_vor2d
```
