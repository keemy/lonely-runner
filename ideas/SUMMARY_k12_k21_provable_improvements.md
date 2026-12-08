# Provable Mathematical & Pruning Improvements for `k = 12..21`

Consolidated results from the five-workstream research & formalization campaign targeting the Lonely Runner Conjecture (`k` total runners = `n + 1` moving speeds, gap `≥ 1/k`), validated under strict Go/No-Go gates and pure-kernel Lean 4 hygiene (`0` errors, `0` warnings, `0` `sorry`, `0` new `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero edits to frozen Lean files).

Detailed per-workstream reports:
- **Workstream 1 (`pp-gates`, GO):** [`RESULTS_pp_gates_k20_k21.md`](RESULTS_pp_gates_k20_k21.md), [`RESULTS_pp_gates_k12_k21.md`](RESULTS_pp_gates_k12_k21.md)
- **Workstream 2a (`overlap-bound`, NO-GO):** [`RESULTS_second_order_direct.md`](RESULTS_second_order_direct.md)
- **Workstream 2b (`fast-lp-dual`, NO-GO):** [`RESULTS_fast_lp_dual.md`](RESULTS_fast_lp_dual.md)
- **Workstream 3a (`wbounds-genum`, GO):** [`RESULTS_wbounds_k20_k21.md`](RESULTS_wbounds_k20_k21.md), [`RESULTS_wbounds_k12_k21.md`](RESULTS_wbounds_k12_k21.md)
- **Workstream 3b (`lean-tight-lift`, GO):** [`RESULTS_tight_lift_lean.md`](RESULTS_tight_lift_lean.md), [`RESULTS_tight_lift_lean_k12_k21.md`](RESULTS_tight_lift_lean_k12_k21.md)

---

## 1. Executive Summary

| Workstream | Verdict | Scope | Key Provable Outcome |
|---|---|---|---|
| **1. Prime-Power Gates (`pp-gates`)** | **GO** | `k = 12..21` | Product-Nondivisible Prime-Power Rosenfeld Lemma 6 + `ln D` glue in `PrimePowerGate.lean` (`135/135` theorems strictly standard axioms). Cube upgrades `5³=125` (`k=12..19`) and `7³=343` (`k=12..21`) + `q²` (`q ∈ {11,13,17,19}`) add **`+6.29..+17.85` nats** over `baseLcm`, cutting floor cost **`14.5%–49.9%`**. |
| **3a. Tighter `W`-Sliced Bounds (`wbounds-genum`)** | **GO** | `k = 12..21` | GF(2) `hyperplaneOddWtCap` + `checkSeq333_dedup_20` (`522/565` `scCap13..20` cells tightened), `lr-genum-v2.0.0` deep `adm=0` caps, and Stage-2 optimizer. Shaves **`-2.32 / -3.95 / -4.12 / -6.78 / -8.20` nats** on `k = 17..21` Track `G/baseLcm`; every `k = 12..20` Track `G` now sits within **`+0.005..+0.030` nats** of its `R++` (`M=512`) floor. |
| **3b. Composite Tight-Lift Closure (`lean-tight-lift`)** | **GO** | All composite `k = 12..21` | Formalized `×d` & `×(d-1)` symmetries, Prime-Power Interval-Model Collapse (`diagLift_pow_of_intervalModel_prime`), and pure-kernel `Trie8` RUP (`CompositeTightRUP.lean`). Closed **all 8** composite targets (`k=12, 14, 15, 16, 18, 20, u19Base, 21`; `7/8` exact minimal `Q₀`) + Rust bridges for all 7 composite `k`. |
| **2a. Direct Second-Order Bound (`overlap-bound`)** | **NO-GO** | `k = 13..21` | Proved exact-integer Lemmas 1–5 + two impossibility theorems (DNN SDP packing dual `≤ z_LP`; Sinkhorn scaling on zero-overlap graph `G₀` kills RLT-1/Turan/path-HW/spectral). Reverted `tools/solver/` cleanly (`0.28–0.39×` vs `WG4`, `0.18–0.38×` vs `GPU12`). |
| **2b. Fast Near-Exact LP Dual (`fast-lp-dual`)** | **NO-GO** | `k = 13..21` | Built `< 0.5 ms` AMX+NEON `f32` IPM dual (`183–485 μs`, `4.7–12.2×` over `lp_active`, `1.56–2.15×` over `O4+DI10`) with exact 64-bit integer soundness proof and `di_gap` predictor (`0.954–0.995` AUC). Reverted `tools/solver/` cleanly (`0.21–0.27×` vs `WG4`, `0.06–0.97×` vs `GPU12`). |

---

## 2. Combined `W`-Sliced Bounds (3a) + Prime-Power Gates (1) Across `k = 12..21`

All bounds below are strictly on **`baseLcm`** (`Q = 128`, `M = 512`, sound `∀ s < j`, zero reliance on `D_forced` or `W*`). Search-cost reductions are evaluated under $\sum p^\alpha$ for $\alpha \in [8.5, 10.0]$ against the S6 (`c3236b2`) `baseLcm` Track `G` baseline.

### 2.1 `W`-Sliced Geometry Bound Improvements (`S6 → 3a`, `baseLcm`)

| `k` (`n`) | Track `P` (S6 → **New**) | Track `G` (S6 → **New**) | Δ Track `G` vs S6 | `R++` floor (`rppW`) | Gap (`G − rppW`) |
|---:|---:|---:|---:|---:|---:|
| **12** (`11`) | `177.4459` → **`177.3959`** | `173.7268` → **`173.7118`** | `-0.0150` | `173.7018` | `+0.0100` |
| **13** (`12`) | `222.9366` → **`222.9016`** | `214.5499` → **`214.5499`** | `0.0000` | `214.5249` | `+0.0250` |
| **14** (`13`) | `274.5328` → **`274.5307`** | `265.3835` → **`265.3735`** | `-0.0100` | `265.3584` | `+0.0151` |
| **15** (`14`) | `333.0665` → **`333.0436`** | `314.3662` → **`314.3562`** | `-0.0100` | `314.3411` | `+0.0151` |
| **16** (`15`) | `386.2714` → **`386.2614`** | `375.3193` → **`375.3093`** | `-0.0100` | `375.2893` | `+0.0200` |
| **17** (`16`) | `447.9002` → **`447.0382`** | `443.6721` → **`441.3507`** | **`-2.3214`** | `441.3206` | `+0.0301` |
| **18** (`17`) | `524.6737` → **`523.0505`** | `516.6089` → **`512.6635`** | **`-3.9454`** | `512.6385` | `+0.0250` |
| **19** (`18`) | `610.9581` → **`607.9078`** | `597.3011` → **`593.1826`** *(Set II)* | **`-4.1185`** | `593.1525` | `+0.0301` |
| **20** (`19`) | `706.2780` → **`706.2535`** | `687.8362` → **`681.0533`** | **`-6.7829`** | `681.0483` | `+0.0050` |
| **21** (`20`) | `815.3423` → **`815.3228`** | `789.9294` → **`781.7276`** | **`-8.2018`** | `781.1781` | `+0.5495` |

*Notable milestones:* At `k = 19`, pure-kernel Track `P` (`607.91`, zero `genum`) matches Silver's `genum`-assisted Set I (`607.81`), while Track `G` Set II (`593.18`) sits **`-13.02` nats below Silver's `606.20`** (`Silver_Q18` margin `+22.11` nats). Against S5 (`PLAN_k20_k21.md`), `k = 20` and `k = 21` Track `G` drop **`-12.15` and `-12.34` nats**, respectively.

### 2.2 Combined `3a + Prime-Power Gates` Floor Prime Drops (`baseLcm` Track `G`)

Unobstructed prime-power bundles in `LonelyRunner/Sieve/PrimePowerGate.lean`:
- **`q2_7c`** (`[343, 121, …]` up to `q ≤ k`): adds `+6.29` (`k=12`), `+8.85` (`k=13..16`), `+11.69` (`k=17..18`), `+14.63` nats (`k=19..21`).
- **`5c_7c`** (`[125, 343, 121, …]`, `k = 12..19`): adds `+9.51` (`k=12`), `+12.07` (`k=13..16`), `+14.91` (`k=17..18`), `+17.85` nats (`k=19`).
- **Dropped as obstructed** (44 independently verified explicit obstruction witnesses): `q ∈ {2, 3}` (`2⁴, 2⁵, 3³, 3⁴`) and standalone `5² = 25`, `7² = 49` at small/medium coprime levels `ℓ`.

| `k` | Floor Pool | S6 Baseline (`#p`, `p_max`) | `3a` Only (`#p`, `p_max`) | `3a + q2_7c` (`#p`, `p_max`, dropped) | `3a + q2_7c` Cost Cut (`α=8.5..10`) | `3a + 5c_7c` (`#p`, `p_max`, dropped) | `3a + 5c_7c` Cost Cut (`α=8.5..10`) |
|---:|---|---|---|---|---|---|---|
| **12** | `p > 12` | `38p` (`191`) | `38p` (`191`) | `37p` (`181`, `[191]`) | **25.6%–29.4%** | `36p` (`179`, `[181,191]`) | **41.8%–46.6%** |
| **13** | `p > 13` | `45p` (`233`) | `45p` (`233`) | `43p` (`227`, `[229,233]`) | **35.8%–39.7%** | `43p` (`227`, `[229,233]`) | **35.8%–39.7%** |
| **14** | `p > 14` | `54p` (`281`) | `54p` (`281`) | `52p` (`271`, `[277,281]`) | **29.9%–33.4%** | `52p` (`271`, `[277,281]`) | **29.9%–33.4%** |
| **15** | `p > 15` | `63p` (`347`) | `63p` (`347`) | `61p` (`331`, `[337,347]`) | **32.1%–36.8%** | `60p` (`317`, `[331,337,347]`) | **44.2%–49.9%** |
| **16** | `p > 16` | `73p` (`401`) | `73p` (`401`) | `71p` (`389`, `[397,401]`) | **25.1%–28.3%** | `71p` (`389`, `[397,401]`) | **25.1%–28.3%** |
| **17** | `p > 17` | `83p` (`463`) | `83p` (`463`) | `81p` (`457`, `[461,463]`) | **20.6%–23.2%** | `80p` (`449`, `[457,461,463]`) | **30.0%–33.6%** |
| **18** | `p > 18` | `95p` (`557`) | `94p` (`547`) | `92p` (`523`, `[541,547,557]`) | **32.1%–36.9%** | `92p` (`523`, `[541,547,557]`) | **32.1%–36.9%** |
| **19** | `p > 19` | `106p` (`619`) | `106p` (`619`) | `103p` (`607`, `[613,617,619]`) | **24.2%–27.1%** | `103p` (`607`, `[613,617,619]`) | **24.2%–27.1%** |
| **19** | `p ≥ 211` | `95p` (`811`) | `94p` (`809`) | `92p` (`787`, `[797,809,811]`) | **22.8%–26.3%** | `91p` (`773`, `[787,797,809,811]`) | **29.1%–33.2%** |
| **20** | `p≥29\{41,43,61}` | `119p` (`739`) | `117p` (`727`) | **`115p` (`709`, `[719,727,733,739]`)** | **30.2%–34.4%** | — | — |
| **21** | `p≥29\{43}` | `135p` (`829`) | `133p` (`823`) | **`131p` (`811`, `[821,823,827,829]`)** | **27.1%–30.7%** | — | — |

*(On `k = 20` vs S5 `693.20`, `3a + q2_7c` drops **5 top primes**; gate overhead `∑ (q^e)^α / ∑ p^α` is `≤ 0.035%` at `k = 20, 21` and `≤ 0.5%` for all `k ≥ 16`.)*

---

## 3. Pure-Kernel Composite Tight-Lift Closures (3b, All Composite `k = 12..21`)

All **8** composite tight-lift targets for `k ∈ {12, 14, 15, 16, 18, 20, u19Base, 21}` are unconditionally closed in pure-kernel Lean 4 (`decide +kernel`, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), with **7 of 8** proved at their mathematically exact minimal `Q₀` (verified SAT at `Q₀ - 1`, UNSAT at `Q₀`):

| Composite `k` (`K, N`) | Previous | New Exact `Q₀` | Pure-Kernel Mechanism | Module(s) | Rust Bridge (`CompositeTightBridge`) |
|---|---|---|---|---|---|
| **`k = 12`** (`11, 12`) | `Q₀ = 505` | **`505`** *(exact min)* | `2→4` step + `d=3` mask tree | `CompositeTightLow.lean` | `dvd_speedProd_twelve_of_rustTightLift` |
| **`k = 14`** (`13, 14`) | **OPEN** | **`771`** *(exact min)* | `d=2` + `42×`-sym `Trie8` RUP (8 chunks) | `CompositeTightK14.lean` + `K14/` | `dvd_speedProd_fourteen_of_rustTightLift` |
| **`k = 15`** (`14, 15`) | **OPEN** | **`901`** *(exact min)* | `d=3` + `20×`-sym `Trie8` RUP (`116 KB`) | `CompositeTightK15.lean` | `dvd_speedProd_fifteen_of_rustTightLift` |
| **`k = 16`** (`15, 16`) | `Q₀ = 881` | **`881`** *(exact min)* | `2→4→8→16` step trees | `CompositeTightLow.lean` | `dvd_speedProd_sixteen_of_rustTightLift` |
| **`k = 18`** (`17, 18`) | `Q₀ = 5000` | **`1621`** *(exact min, `3.08×`)* | Prime-Power Collapse + `321`-node `×3` tree | `CompositeTightK18.lean` | `dvd_speedProd_eighteen_ge1621_of_rustTightLift` |
| **`k = 20` std** (`19, 20`) | **OPEN** | **`1901`** *(exact min)* | `d=4` + `20×`-sym `Trie8` RUP (`357` boxes) | `CompositeTightK20.lean` | `dvd_speedProd_twenty_of_rustTightLift` |
| **`k = 20` `u19Base`** | **OPEN** | **`2081`** *(exact min)* | `73`-node `×4` tree + `20×`-sym RUP (`150` boxes) | `CompositeTightK20.lean` | (`hasLR_u19Lift_ge2081`) |
| **`k = 21`** (`20, 21`) | **OPEN** | **`7141`** | `d=3` + `42×`-sym `Trie8` RUP (16 chunks) | `CompositeTightK21.lean` + `K21/` | `dvd_speedProd_twentyOne_of_rustTightLift` |

Key structural lemmas formalized in `CompositeTightOrbit.lean`, `CompositeTightBase.lean`, `CompositeTightRUP.lean`, and `CompositeTightK18.lean`:
- `witnessFreeLift_diag_shift` (`×d`) and `witnessFreeLift_unit_smul` (`×(d-1)`) on `IntervalModelBad` (documenting fixed-`Q` counterexamples `K=5, Q=3, d=2` and `K=5, Q=1, d=3`).
- `diagLift_pow_of_intervalModel_prime`: collapses any prime-power step-tree tower `p → p² → … → p^e` to a single prime-level `d = p` refutation.

---

## 4. Second-Order / Overlap Pruning Diagnostics (2a & 2b — Strict NO-GO)

Both pruning routes met exact mathematical soundness and 100% survivor parity (`k = 13..14` full primes + `k = 18..21` shards), but failed the strict `≥ 1.4×` net wall-clock speedup gate against production NEON `O4+WG4_r8` and `Metal GPU12`, so `tools/solver/` was cleanly reverted:

- **Workstream 2a (Direct second-order bounds, no full LP):**
  - Proved **Theorem 1** (every doubly-nonnegative SDP packing dual is bounded above by `z_LP`) and **Theorem 2** (constructive Sinkhorn scaling on the dense zero-overlap graph `G₀` drives RLT-1, Turán, path-Hunter–Worsley, and spectral bounds below `z_LP`).
  - Interior-point `y > 0` + 2-Star/Depth-3 Star-Tree beats exact LP on `k = 21 p = 1193` (`18/20` kills vs `0/20` for LP), but paired net wall speedups were `0.79–1.08×` vs `O4+DI10`, `0.28–0.39×` vs `O4+WG4_r8`, and `0.18–0.38×` vs `Metal GPU12`.
- **Workstream 2b (Fast near-exact LP dual + overlap-clique):**
  - Achieved the `< 0.5 ms` LP kernel target (`183–485 μs/node`, `4.7–12.2×` faster than `lp_active`) via Sparse+AMX `f32` IPM + NEON trsolve, with an exact 64-bit integer + safe `f64`-rounding soundness proof and `di_gap` heaviness predictor (`0.954–0.995` AUC).
  - Delivered `1.56–2.15×` net wall speedup vs `O4+DI10`, but only `0.21–0.27×` vs `O4+WG4_r8` and `0.06–0.97×` vs `Metal GPU12` (because `Metal GPU12` already clears a full `rem = 9` subtree in `39–53 μs`).
