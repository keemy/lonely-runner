# Track #1: Optimal `D` Prime-Power Matrix & Zero-Regression Safeguard (`k = 19..21`)

## 1. Executive Summary & Governing Law

We implemented an additive `--d-pp <csv>` CLI flag in `tools/n2synth/src/main.rs` (accepting any subset of `{512, 361, 529, 243, 625, 343, 729, 841}`, 100% backwards-compatible with `--d512` and default `D_0`) and ran an **81-job parallel Rust binary-search sweep** (`ideas/n3_dopt/sweep.rs`) across Boost, finer Boost, early-N2, and final choke rounds for `k = 19` (`K19_529`), `k = 20` (`K20_611`), and `k = 21` (`K21_702`).

### Governing Algebraic Law (`Δln(D)` vs `Δpdd_loss`)
In Stage-2 PDD (`compute_nq_floor` + `pdd_bonus_list`), `ln(N_Q) + ln(pdd_bonus(D, s)) ≈ B_target - pdd_loss_log(D, s)`. For any prime power `p^e` added to `D_0` (which already has `p^{e_0}`):
- `Δln(D) = (e - e_0) ln(p)`.
- For high-multiplicity Stage-2 constraints (`s ≥ e`, which dominate **Boost** and **early-N2**), `pdd_exp_nat(e, s) = 1`, so `Δpdd_loss_log(D, s) = ((e - 1) - max(e_0 - 1, 0)) ln(p)`.
- Therefore, the net high-`s` Stage-2 gain is:
  $$\Delta\big(\ln D - \text{pdd\_loss}_\infty(D)\big) = \begin{cases} 0 & \text{if } p \mid D_0 \text{ (already in }\operatorname{rad}(D_0)\text{, i.e. } 512, 243, 729, 625, 343, 361\text{)}, \\ +\ln p & \text{if } p \nmid D_0 \text{ (new prime, i.e. } 529 = 23^2,\; 841 = 29^2\text{)}. \end{cases}$$
- Conversely, on the **final** round (`b_round = B_target`), Stage-1 and low-`s` constraints dominate, so `min_B(final)` rises by only `0..3` nats even when `ln(D)` increases by `+11.6..+12.7` nats!

### Two Immediate Consequences
1. **Prime powers of `{2, 3, 5, 7, 19}` (`512, 243, 729, 625, 343, 361`) collapse `final` net `B - ln(D)` by `-8.6` to `-12.2` nats**, but **saturate on Boost / early-N2** once Boost/early-N2 overtakes `final` (`min_B - ln(D)` stays flat within `±0.25` nats across all `{2,3,5,7}` subsets). Thus, **unclogging Boost** (finer Boost steps, Track #2 Voronoi, Track #4 Boost-N2 fusion) is the exact multiplier that unlocks `D_512_243_625` / `D_512_729_625`.
2. **`529 = 23^2` vs `23 ∈ pc.primes` splits sharply by `p_min`**:
   - **On `p_min = 23` (`p_gt_k`, where `23` is in `pc.primes`):** Keeping `23` in `pc.primes` **strictly beats** putting `529` in `D` on every round. Putting `529` in `D` removes `p = 23` from `pc.primes` (`gcd(23, D) ≠ 1`), losing `ln(23) = 3.1355` in `pc.primes` while adding `ln(23)` to `pdd_loss_log(s)` for all `s ≥ 2`. The effective prime budget `B - ln(D) + ln(23)` is `+0.1` to `+3.1` nats **worse** than `{2, 3, 5}` subsets.
   - **On fleet `p_min > 23` (`p_ge_211`, `p_ge_331`, `p_ge_347`, `p_ge_401`):** `p = 23` is already excluded from `pc.primes` (`23 < p_min`), so `529 = 23^2` delivers a **genuine `+3.1355` nat reduction** in `B - ln(D)` on **every** round (Boost, early-N2, and final) — beating every `{2, 3, 5, 7}` subset on Boost and early-N2 by `~3.0` nats!

---

## 2. CLI Implementation & Zero-Regression Verification

- **Edited file:** `tools/n2synth/src/main.rs` (additive `--d-pp <csv>` flag, `parse_d_pp`, `d_pp_to_factor`, `apply_d_pp`, plus unit test `parse_and_apply_d_pp_updates_d_base_and_facs_cleanly`).
  - Accepts any comma-separated subset of `{512, 361, 529, 243, 625, 343, 729, 841}`.
  - Upgrades existing prime exponents via `max` (e.g. `243,729` cleanly merges to `(3, 6)`), inserts new primes (`23`, `29`) in sorted order, and recomputes `cfg.d_base` with `checked_mul` (returning a clean `Err` on `u64` overflow).
  - Preserves `--d512` and default `D_0` unchanged.
- **Unit tests:** `cargo test --release --manifest-path tools/n2synth/Cargo.toml` -> **15 passed, 0 failed, 0 warnings**.
- **Zero-regression & byte-parity checks** (`--single-region`, output isolated in `ideas/n3_dopt/zero_reg/`):
  - `k = 19 D_0` default vs `--d-pp ""` (`587.8->587.6 @ 532.90`): `cert_bytes = 315,275`, **byte-for-byte identical** (`test_region.cert` & `TestRegion.lean`).
  - `k = 19 --d512` vs `--d-pp 512` (`587.8->587.6 @ 532.90`): `cert_bytes = 592,367`, **byte-for-byte identical** (`test_region.cert` & `TestRegion.lean`).
  - `k = 20 D_0 @ 611.50` (`boost 745->710`, reg 4) and `k = 21 D_0 @ 705.25` (`boost 920->860`, reg 4): both **PASS**.
  - Zero edits to `QuarticN2Kernel.lean`, `QuarticStage0Boost.lean`, `Hkz3Pooling.lean`, `SpecConeV5*.lean`, `tools/n2synth/src/caps.rs`, or any `StagedCellsN2Delta*.lean`.

---

## 3. Empirical Optimal-`D` Prime-Power Matrix (`k = 19..21`)

Resolution: `0.25` nat on Boost & early-N2 choke rounds (`reg[4]` coarse `[1.00, 1.12]`, `reg[12]` fine `[1.00, 1.025]`); `0.50` nat on `final_target` (`(B+0.5)->B`, fine `reg[12]`).
Notation:
- `Net = B - ln(D)` (exact prime-product log budget for `p_min > 23`).
- `Eff23 = B - ln(D) + 1_{23|D} · ln(23)` (effective budget for `p_min = 23` where `529 | D` removes `p = 23` from `pc.primes`).
- `p_fleet (Δp, max_p)`: prime count in `build_prime_cert_for_pmin` at the fleet threshold (`p ≥ 331` for `k=19`, `p ≥ 347` for `k=20`, `p ≥ 401` for `k=21`) and primes dropped vs verified `D_0` baseline.

### Verified Baselines
| `k` | Config | `B_target` | `ln(D)` | `B - ln(D)` | `p ≥ 23` (`max_p`) | Fleet `p_min` (`cnt`, `max_p`) |
|---:|---|---:|---:|---:|---:|---:|
| 19 | `D_0` (`K19_532`) | 532.90 | 19.265658 | 513.63 | 96 (`569`) | `p ≥ 331`: 82 (`857`) |
| 19 | `D_512` (`K19_532`) | 532.90 | 22.731394 | 510.17 | 96 (`569`) | `p ≥ 331`: 81 (`853`) |
| 20 | `D_0` (`K20_611`) | 611.50 | 19.265658 | 592.23 | 109 (`643`) | `p ≥ 347`: 93 (`947`) |
| 21 | `D_0` (`K21_705`) | 705.25 | 19.265658 | 685.98 | 123 (`739`) | `p ≥ 401`: 105 (`1093`) |

---

### Table A: `k = 19` (`K19_529`, `ideas/n3_dopt/results_k19.csv`)
Fleet status on `k = 19`: `361, 512, 529` **CLOSED**; `243` running; `625` unobstructed.

| `D` subset | `ln(D)` | `boost_c` (`655→618`) | `earlyN2` (`587.8→587.6`) | `final` (`B+.5→B`) | **Overall `B_min`** | **Net `B-ln(D)`** | **Eff23** | **Fleet `p≥331`** (`Δp`, `max_p`) | **Unclogged Boost `max(eN2,fin)` Net / Eff23** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `D_0` | 19.265658 | 527.25 | 524.50 | **531.00** | 531.00 | 511.73 | 511.73 | 81 (`-1`, 853) | 511.73 / 511.73 |
| `D_512` | 22.731394 | 530.25 | 527.75 | **531.00** | 531.00 | 508.27 | 508.27 | 81 (`-1`, 853) | 508.27 / 508.27 |
| `D_512_243` | 26.027231 | **533.50** | 531.00 | 533.00 | 533.50 | 507.47 | 507.47 | 81 (`-1`, 853) | 506.97 / 506.97 |
| `D_512_625` | 27.559708 | **535.00** | 532.75 | 531.50 | 535.00 | 507.44 | 507.44 | 81 (`-1`, 853) | **505.19 / 505.19** (`80, -2, 839`) |
| `D_512_243_625` | 30.855545 | **538.50** | 536.00 | 534.00 | 538.50 | 507.64 | 507.64 | 81 (`-1`, 853) | **505.14 / 505.14** (`80, -2, 839`) |
| `D_512_529` | 29.002383 | **533.50** | 531.00 | 533.00 | 533.50 | **504.50** | 507.63 | **80 (`-2`, 839)** | 504.00 / 507.13 (`80, -2, 839`) |
| `D_512_361_529` | 31.946822 | **536.50** | 534.00 | 533.00 | 536.50 | 504.55 | 507.69 | **80 (`-2`, 839)** | **502.05** / 505.19 (`80, -2, 839`) |

**Key `k = 19` takeaways:**
- On `K19_529` with `D_512` (already closed), `final = 531.00` gives `net = 508.27` (`-1.90` nats vs verified `532.90`).
- **Immediate fleet-ready winner (all 3 PPs ALREADY CLOSED!)**: **`D_512_529`** (or **`D_512_361_529`** once Boost is split finer) drops fleet `p ≥ 331` net `B - ln(D)` to **`504.50`** (`-5.67` nats vs verified `D_512@532.90`, retiring `p = 853` -> `max_p = 839`, and with finer Boost `D_512_361_529` reaches **`502.05`**, `-8.12` nats!).
- **Best `p ≥ 23` (`p_gt_19`) winner**: **`D_512_243_625`** (with finer Boost: `505.14`, beating `D_512_529`'s `Eff23 = 507.13` by `2.0` nats). Note `D_512_625` alone already achieves `505.19` (`-0.05` nats from `D_512_243_625`) with 1 fewer PP!

---

### Table B: `k = 20` (`K20_611`, `ideas/n3_dopt/results_k20.csv`)
Fleet status on `k = 20`: `{243, 343, 361, 512, 529, 625}` all Lean-proved unobstructed (not run on fleet yet).

| `D` subset | `ln(D)` | `boost_c` (`745→710`) | `boost_f` (`745→727.5`) | `earlyN2` (`689.3→687.5`) | `final` (`B+.5→B`) | **Overall (finer Boost) `B_min`** | **Net `B-ln(D)`** | **Eff23** | **Fleet `p≥347`** (`Δp`, `max_p`) | **Unclogged Boost `max(eN2,fin)` Net / Eff23** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `D_0` | 19.265658 | 608.75 | 608.25 | 604.50 | **611.50** | 611.50 | 592.23 | 592.23 | 93 (`0`, 947) | 592.23 / 592.23 |
| `D_512` | 22.731394 | 611.50 | 611.00 | 606.75 | **612.50** | 612.50 | 589.77 | 589.77 | 93 (`0`, 947) | 589.77 / 589.77 |
| `D_512_243` | 26.027231 | 614.75 | **614.25** | 608.75 | 614.00 | 614.25 | 588.22 | 588.22 | 92 (`-1`, 941) | 587.97 / 587.97 |
| `D_512_343` | 26.623215 | 615.50 | **615.00** | 610.50 | 614.00 | 615.00 | 588.38 | 588.38 | 92 (`-1`, 941) | 587.38 / 587.38 |
| `D_512_625` | 27.559708 | 616.50 | **615.75** | 611.50 | 614.00 | 615.75 | 588.19 | 588.19 | 92 (`-1`, 941) | 586.44 / 586.44 |
| `D_512_243_625` | 30.855545 | 619.75 | **619.25** | 613.50 | 613.00 | 619.25 | 588.39 | 588.39 | 92 (`-1`, 941) | **582.64 / 582.64** (`91, -2, 937`) |
| `D_512_361_529` | 31.946822 | 617.75 | **617.00** | 612.75 | 614.00 | 617.00 | **585.05** | 588.19 | 92 (`-1`, 941) | **582.05** / 585.19 (`91, -2, 937`) |

**Key `k = 20` takeaways:**
- Splitting `745→710` in half (`745→727.5`) only relieves Boost by `0.50–0.75` nats; Boost remains `~5.75` nats above `earlyN2`/`final` on `D_512_243_625`! This directly confirms why **Track #2 (Voronoi `L=9..16`) + Track #4 (Boost-N2 fusion)** are essential on `k = 20`.
- **Pre-Boost-fusion**: `D_512_243` (`588.22`, `-4.01` nats vs `D_0`) or `D_512_361_529` (`585.05` fleet net, `-7.18` nats vs `D_0`) already retires `p = 947`.
- **Post-Boost-fusion**: **`D_512_243_625`** collapses `max(earlyN2, final)` net `B - ln(D)` to **`582.64`** (**`-9.59` nats** vs `D_0@611.50`, retiring `947, 941` -> `max_p = 937`) with zero `p = 23` penalty!

---

### Table C: `k = 21` (`K21_702`, `ideas/n3_dopt/results_k21.csv`)
Fleet status on `k = 21`: `{343, 512, 529, 625, 729, 841}` unobstructed.

| `D` subset | `ln(D)` | `boost_c` (`920→860`) | `boost_f` (`920→890`) | `earlyN2` (`780→778.1`) | `final` (`B+.5→B`) | **Overall (finer Boost) `B_min`** | **Net `B-ln(D)`** | **Eff23** | **Fleet `p≥401`** (`Δp`, `max_p`) | **`final` Net / Eff23** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `D_0` | 19.265658 | 702.00 | 690.25 | 698.75 | **702.50** | 702.50 | 683.23 | 683.23 | 105 (`0`, 1093) | 683.23 / 683.23 |
| `D_512` | 22.731394 | 705.00 | 693.50 | 702.00 | **704.00** | 704.00 | 681.27 | 681.27 | 104 (`-1`, 1091) | 681.27 / 681.27 |
| `D_512_243` | 26.027231 | 708.25 | 696.75 | **705.50** | 705.00 | 705.50 | 679.47 | 679.47 | 104 (`-1`, 1091) | 678.97 / 678.97 |
| `D_512_729` | 27.125843 | 709.50 | 698.00 | **706.50** | 705.00 | 706.50 | 679.37 | 679.37 | 104 (`-1`, 1091) | 677.87 / 677.87 |
| `D_512_625` | 27.559708 | 710.00 | 698.50 | **707.00** | 705.00 | 707.00 | 679.44 | 679.44 | 104 (`-1`, 1091) | 677.44 / 677.44 |
| `D_512_243_625` | 30.855545 | 713.25 | 701.50 | **710.25** | 703.00 | 710.25 | 679.39 | 679.39 | 104 (`-1`, 1091) | 672.14 / 672.14 |
| `D_512_729_625` | 31.954157 | 714.25 | 702.75 | **711.25** | 703.00 | 711.25 | 679.30 | 679.30 | 104 (`-1`, 1091) | **671.05 / 671.05** (`103, -2, 1087`) |
| `D_512_361_529` | 31.946822 | 711.00 | 699.50 | **708.25** | 703.00 | 708.25 | **676.30** | 679.44 | 104 (`-1`, 1091) | 671.05 / 674.19 |

**Key `k = 21` takeaways:**
- **Massive Boost relief from splitting `920→860` into `920→890`**: drops Boost by **`-11.75` nats** across ALL `D` configs (`702.00 → 690.25` on `D_0`, `714.25 → 702.75` on `D_512_729_625`), completely removing `920→860` as a bottleneck!
- Once `920→860` is split, **`earlyN2` (`780→778.1`) becomes the choke** at `net ≈ 679.30` across all `{2, 3, 5}` subsets (`-6.68` nats vs verified `D_0@705.25`), while `final` plunges to **`671.05`** (`-14.93` nats vs `D_0@705.25`!) on `D_512_729_625`.
- On fleet `p ≥ 401`, adding `529 = 23^2` (`D_512_361_529`, or better `D_512_729_625_529` if `u64`-safe — note `232792560 * 32 * 81 * 125 * 529 = 3.99e16 < 2^64`!) breaks through the `679.30` early-N2 wall by another **`-3.00` nats** to **`676.30`** (`-9.68` nats vs verified `D_0@705.25`)!

---

## 4. Exact Recommendations per `k`

1. **`k = 19` (`K19_529`):**
   - **Immediate (zero new fleet runs needed!):** Use **`--d-pp 512,529`** (both `512` and `529` are already CLOSED on `k = 19`!) for fleet `p ≥ 331` (`net = 504.50`, `-5.67` nats vs `D_512@532.90`, drops `853`). Pair with finer Boost / Track #2/#4 and `--d-pp 512,361,529` (all 3 CLOSED!) to reach **`502.05`** (`-8.12` nats).
   - **For `p_gt_19` (`p ≥ 23`) / post-`243` & `625` closure:** Use **`--d-pp 512,625`** (or **`--d-pp 512,243,625`** once `243` finishes), reaching `505.14` without losing `p = 23`.
2. **`k = 20` (`K20_611`):**
   - **Highest-ROI fleet PP queue order:** `512` -> `243` -> `625` (and `529` if targeting `p ≥ 347` high-`p` certs). Skip `343` and `361` until after `{512, 243, 625}`.
   - **Target `D` after Track #2/#4 unclogs Boost:** **`--d-pp 512,243,625`** (`net = 582.64`, **`-9.59` nats** vs `D_0@611.50`, retiring `947, 941`).
3. **`k = 21` (`K21_702`):**
   - **Immediate schedule fix (zero Lean changes!):** Split coarse Boost `920→860` via `890` (`-11.75` nats on Boost!).
   - **Highest-ROI fleet PP queue order:** `512` -> `729` (or `243`) -> `625` -> `529` (for `p ≥ 401`, where `529` gives `-3.00` nats past the early-N2 wall).
   - **Target `D`:** **`--d-pp 512,729,625`** (`earlyN2 net = 679.30`, `final net = 671.05`, ready for Track #3/#4 early-N2 relief to unlock the full `-14.9` nats vs `D_0@705.25`).
