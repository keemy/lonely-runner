# Bounds, prime sets, verification benchmarks

Living table for the sieve. Update this file when a bound, prime list, or timing changes.
Handoff / claims: [`HANDOFF.md`](HANDOFF.md). Target is **k = 18 / 19**. Solver run plan: [`ideas/PLAN_k18_k19.md`](../../ideas/PLAN_k18_k19.md).

**Indexing:** Lean `LonelyRunnerConjecture k` = `k` total runners = `n + 1` moving. Papers' `k` = Lean `n`.
**Threshold:** `D = baseLcm n * ∏ p` must satisfy `ln D ≥ log B(n)`, where
`log B(n) = −(n/2) ln(H₀ · flagK n)` from the speed-adapted ellipsoid + `C1` bound.
**Machine (timings below):** Apple M5 Max, 18 cores, Lean `v4.37.0-rc1`, `lr-solver` `-C target-cpu=native`.

Re-run Lean proofs with module targets, not `lake build LonelyRunner` (that rechecks CoverChecker `native_decide` in `EightRunners`):

```
lake build FastSieve +FastSieve:dynlib LonelyRunner.ThirteenRunners
./tools/solver/target/release/lr-solver bench all
```

---

## Bounds (`H₀`, `log B`)

- **Euclidean (`flagK`):** `log B = −(n/2) ln(H₀ · flagK n)` (`ProductBound`, `ProductBoundExt`, `ProductBoundExtHigh`).
- **`DualCap + 2D-Voronoi` (`flagKDual`):** `log B = −(n/2) ln(H₀ · flagKDual n)` (`ZonotopeL4` + `ZonotopeAssembly`, same `H₀`, zero `H₀` recertification, pure kernel `decide`).
- **Unconditional `L₄` (5-bucket `S`-split):** `log B = −(1/2) ln(effPow_n)` combining `L₄ + 2D-Voronoi + DualCap` (`ZonotopeAssembly`, pure kernel `decide`, zero `native_decide`).
- **Unconditional Relation-Rank Tier A (`RelationRank`):** `log B = −(n/2) ln(cRR_n)` via discrete-sum Riesz product + `𝔽₂` saturated odd-coset lattice + even-elimination + Schur parity + `[3,3,3]` rigidity + Cauchy–Binet dual-sublattice splitting (`RelationRank.lean`, pure kernel `decide`, zero `native_decide`; modular Sections 1–3 ready for Tier B Gram-determinant classifications).
- `baseLcm n = lcm(2,…,n+1)`. `flagC_ratio_le_21` and `checkDualV2Hyps_six_to_twentyone` hold through `n ≤ 21` (`k ≤ 22`).

| Lean `k` | `n` | `H₀` | Euc `log B` | `DualCap+V2` | `L₄` uncond. | `RelRank` Tier A | `baseLcm n` | Lean bound theorem (Euc / Zonotope / RelRank) | Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| ≤ 6 | — | — | — | — | — | — | — | `SmallCases` / `SixRunners` | **proved**, no sieve |
| 7 | 6 | 101 | 38.21 | 37.65 (−0.56) | `= DualCap` | — | 420 | `ellipsoid_speed_product_bound_six` / `_dual_v2_six` | **proved** |
| 8 | 7 | 157 | 60.57 | 59.69 (−0.88) | `= DualCap` | — | 840 | `ellipsoid_speed_product_bound_seven` / `_dual_v2_seven` | **proved** |
| 9 | 8 | 228 | 89.23 | 88.11 (−1.12) | `= DualCap` | — | 2520 | `ellipsoid_speed_product_bound_eight` / `_dual_v2_eight` | **proved** |
| 10 | 9 | 316 | 124.58 | 123.26 (−1.31) | `= DualCap` | — | 2520 | `ellipsoid_speed_product_bound_nine` / `_dual_v2_nine` | **proved** |
| 11 | 10 | 416 | 167.03 | 165.55 (−1.49) | `= DualCap` | — | 27720 | `ellipsoid_speed_product_bound_ten` / `_dual_v2_ten` | **proved** (`ElevenRunners`, hybrid `primesTenB`) |
| 12 | 11 | 530 | 216.88 | 215.23 (−1.65) | `= DualCap` | — | 27720 | `ellipsoid_speed_product_bound_eleven` / `_dual_v2_eleven` | **proved** (`TwelveRunners`, rust-trust `primesElevenTrust`) |
| 13 | 12 | 659 | 274.37 | **272.57** (−1.80) | `= DualCap` | — | 360360 | `ellipsoid_speed_product_bound_twelve` / `_dual_v2_twelve` | **proved** (`ThirteenRunners`, rust-trust `primesTwelveTrust`, DualCap) |
| 14 | 13 | 802 | 339.79 | 337.84 (−1.95) | `= DualCap` | — | 360360 | `ellipsoid_speed_product_bound_thirteen` / `_dual_v2_thirteen` | bound + Lean threshold; emptiness open |
| 15 | 14 | 961 | 413.35 | 411.26 (−2.10) | **411.05** (−2.30) | — | 360360 | `_fourteen` / `_dual_v2_fourteen` / `_fourteen_l4` | bound + `L₄` threshold (`primesFourteen`, +4.48); emptiness open |
| 16 | 15 | 1133 | 495.30 | 493.07 (−2.24) | **492.50** (−2.81) | — | 720720 | `_fifteen` / `_dual_v2_fifteen` / `_fifteen_l4` | bound + `L₄` threshold (`primesFifteen`, +3.94); emptiness open |
| 17 | 16 | 1320 | 585.83 | 583.45 (−2.38) | 582.44 (−3.38) | **574.44** (−11.39) | 12252240 | `_sixteen` / `_sixteen_l4` / `relation_rank_speed_product_bound_sixteen` | bound + Tier A RR threshold (`p ≤ 607`, drops `617, 613`, +4.53); emptiness open |
| **18** | **17** | **1522** | 685.12 | 682.61 (−2.51) | 681.12 (−4.00) | **673.30** (−11.82) | 12252240 | `_seventeen` / `_seventeen_l4` / `relation_rank_speed_product_bound_seventeen` | bound + Tier A RR threshold (`p ≤ 701`, drops `719, 709`, +2.90); emptiness open |
| **19** | **18** | **1739** | 793.36 | 790.71 (−2.65) | 788.84 (−4.52) | **781.12** (−12.24) | 232792560 | `_eighteen` / `_eighteen_l4` / `relation_rank_speed_product_bound_eighteen` | bound + Tier A RR threshold (`p ≤ 821`, drops `827, 823`, +1.26); emptiness open |

`H₀` through `k = 19` are Lean-certified integers in `ProductBoundExt` (`k ≤ 14`) and `ProductBoundExtHigh` (`k = 15..19`). Bernstein `Cm`/`Cp` boxes can sit 0–3 below the real inf; `k = 17..19` are one below the numeric `⌊H₀⌋` (1321 / 1523 / 1740). For `k = 7..14`, the `L₄` prefix booster adds `+0.00` nats over `DualCap + 2D-Voronoi` on the `shapeQ` ellipsoid (`r ≥ 6` dimension threshold + `M₄` penalty). All zonotope bounds (`_dual_v2_*` for `k = 7..19`, `_l4` for `k = 15..19`) and tightened thresholds live in `LonelyRunner/Sieve/ZonotopeAssembly.lean` (7,123 lines, pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`; build with `lake build LonelyRunner.Sieve.ZonotopeAssembly`). All Tier A relation-rank bounds, tightened prime lists, and assemblers (`k = 17..19`) live in `LonelyRunner/Sieve/RelationRank.lean` (11,273 lines, pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`; build with `lake build LonelyRunner.Sieve.RelationRank`).

---

## Prime sets

**Live** = used by a `LonelyRunnerConjecture k` theorem. `k ≤ 11` is kernel-checked (`native_decide` of CoverChecker / FastSieve). `k = 12` is live via rust-trust emptiness (`rustEmptyLog_sound`). `k = 13` is live via rust-trust tight-only (`rustTightLog_sound`, idea B). Glue is proved; rust searches are not kernel-checked.
**Certified leftover** = Lean threshold theorem exists, not the proof path.
**Rust-only** = solver-empty, no Lean shards (and not yet on a rust-trust log).

| `k` | Name | Role | `#` | max `p` | `ln D` | margin | Chain | `ell` | Engine |
|---:|---|---|---:|---:|---:|---:|---|---:|---|
| 7 | `primesSix` | **live** (`SevenRunners`) | 8 | 73 | 38.52 | +0.32 | `[2,2,2,7]` `fix0` on the 2's | 56 | CoverChecker |
| 8 | `primesSeven` | **live** (`EightRunners`) | 12 | 149 | 62.29 | +1.72 | `[2,2,2]` `fix0` | 8 | CoverChecker |
| 9 | `primesEightUniform` | **live** (`NineRunners`) | 18 | 181 | 94.70 | +5.46 | `[3,3]` `fix0` | 9 | FastSieve shards |
| 9 | `primesEight` | leftover (`p=17` wants `ell=36`) | 18 | 179 | 92.34 | +3.10 | mixed | 9 / 36 | — |
| 10 | `primesNineFast` | **live** (`TenRunners`) | 23 | 257 | 126.64 | +2.06 | `[5,2]` `fix0` on 5 | 10 | FastSieve shards |
| 10 | `primesNineFast22` | leftover (fewer lifts) | 22 | 269 | 124.85 | +0.27 | `[5,2]` `fix0` on 5 | 10 | — |
| 10 | `primesNine` | leftover (greedy ≥53) | 26 | 179 | 129.15 | +4.57 | not uniformly empty | — | — |
| 11 | `primesTenB` | **live** (`ElevenRunners`) | 32 | 263 | 170.59 | +3.56 | hybrid: `[2,2,2,2,11]` (`p ≤ 109`); idea B `[2,2,2,2]` (`p > 110`) | 176 / 16 | FastSieve shards |
| 11 | `primesTenFast` | leftover (`p = 19` has `half < n`) | 32 | 251 | 167.96 | +0.93 | orbit-CRT `[2,2,2,2]×11` | 176 / 88 | — |
| 12 | `primesElevenTrust` | **live** (`TwelveRunners`, rust-trust) | 42 | 281 | 221.85 | +4.97 | `[2,2,3]` | 12 | `lr-solver` EMPTY + `rustEmptyLog_sound` |
| 12 | `primesEleven` | leftover greedy (small `p` are survivors at `ell = 12`) | 46 | 233 | 218.12 | +1.24 | greedy `p > n+1` | — | — |
| 13 | `primesTwelveTrust` | **live** (`ThirteenRunners`, rust-trust DualCap) | 46 | 439 | 273.87 | **+1.30** DualCap | `[2,2,2,2]` idea B | 16 | `lr-solver` tight-only + `rustTightLog_sound` |
| 13 | `primesTwelve` | leftover greedy (Euc); small `p` nontight at `ell = 16` | 56 | 293 | 279.51 | +5.14 | greedy `p > n+1` | — | — |
| 13 | `primesTwelveDual` | leftover greedy (**DualCap+V2**, drops `293`) | **55** | **283** | 273.83 | +1.26 | greedy `p > n+1` (`ZonotopeAssembly`) | — | — |
| 14 | `primesThirteen` | Lean threshold; emptiness open | 67 | 367 | 343.46 | +3.67 | greedy `p > n+1` | — | — |
| 15 | `primesFourteen` | Lean threshold (Euc / **L₄**); emptiness open | 79 | 439 | 415.53 | +2.17 / **+4.48** | greedy `p > n+1` (`ExtAssemblyHigh` / `ZonotopeAssembly`) | — | — |
| 16 | `primesFifteen` | Lean threshold (Euc / **L₄**); emptiness open | 92 | 521 | 496.44 | +1.14 / **+3.94** | greedy `p > n+1` (`ExtAssemblyHigh` / `ZonotopeAssembly`) | — | — |
| 17 | `primesSixteen` | Lean threshold (Euc); emptiness open | 106 | 617 | 591.81 | +5.98 | greedy `p > n+1` | — | — |
| 17 | `primesSixteenDual` | Lean threshold (`DualCap+V2 / L₄`, drops `617`) | 105 | 613 | 585.38 | +1.93 / +2.94 | greedy `p > n+1` (`ZonotopeAssembly`) | — | — |
| 17 | `primesSixteenRR` | Lean threshold (**RelRank Tier A**, drops `617, 613`) | **104** | **607** | 578.97 | **+4.53** | greedy `p > n+1` (`RelationRank`) | — | — |
| 18 | `primesSeventeen` | Lean threshold (Euc); emptiness open | 121 | 719 | 689.34 | +4.22 | greedy `p > n+1` | — | — |
| 18 | `primesSeventeenDual` | Lean threshold (`DualCap+V2 / L₄`, drops `719`) | 120 | 709 | 682.76 | +0.16 / +1.64 | greedy `p > n+1` (`ZonotopeAssembly`) | — | — |
| 18 | `primesSeventeenRR` | Lean threshold (**RelRank Tier A**, drops `719, 709`) | **119** | **701** | 676.20 | **+2.90** | greedy `p > n+1` (`RelationRank`) | — | — |
| 19 | `primesEighteen` | Lean threshold (Euc); emptiness open | 136 | 827 | 795.81 | +2.45 | greedy `p > n+1` | — | — |
| 19 | `primesEighteenL4` | Lean threshold (`L₄` uncond., drops `827`) | 135 | 823 | 789.09 | +0.25 | greedy `p > n+1` (`ZonotopeAssembly`) | — | — |
| 19 | `primesEighteenRR` | Lean threshold (**RelRank Tier A**, drops `827, 823`) | **134** | **821** | 782.38 | **+1.26** | greedy `p > n+1` (`RelationRank`) | — | — |

### Live lists

```
k=7  primesSix           [41, 47, 53, 59, 61, 67, 71, 73]
k=8  primesSeven         [47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149]
k=9  primesEightUniform  [53, 71, 89, 97, 101, 107, 113, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]
k=10 primesNineFast      [19, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
                          211, 223, 227, 229, 233, 239, 241, 251, 257]
k=11 primesTenB          [31, 43, 53, 97, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163,
                          167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
                          241, 251, 263]
k=11 primesTenFast       [19, 31, …, 251]          (32; leftover; `p = 19` dropped)
k=12 primesElevenTrust   [47, 53, 67, 71, 79, 83, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
                          149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
                          229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]
k=12 primesEleven        [13, 17, …, 233]          (46; leftover greedy; `ExtAssemblyHigh`)
k=13 primesTwelveTrust   [167, 179, …, 439]        (46; live rust-trust DualCap; idea B)
k=13 primesTwelve        [17, 19, …, 293]          (56; leftover greedy; Euclidean `ExtAssemblyHigh`)
k=13 primesTwelveDual    [17, 19, …, 283]          (55; leftover greedy; drops 293; DualCap+V2 `ZonotopeAssembly`)
k=14 primesThirteen      [17, 19, …, 367]          (67)
k=15 primesFourteen      [17, 19, …, 439]          (79)
k=16 primesFifteen       [17, 19, …, 521]          (92)
k=17 primesSixteen       [19, 23, …, 617]          (106; Euclidean `ExtAssemblyHigh`)
k=17 primesSixteenDual   [19, 23, …, 613]          (105; drops 617; DualCap+V2 `ZonotopeAssembly`)
k=17 primesSixteenRR     [19, 23, …, 607]          (104; drops 617, 613; Tier A `RelationRank`)
k=18 primesSeventeen     [19, 23, …, 719]          (121; Euclidean `ExtAssemblyHigh`)
k=18 primesSeventeenDual [19, 23, …, 709]          (120; drops 719; DualCap+V2 & L₄ `ZonotopeAssembly`)
k=18 primesSeventeenRR   [19, 23, …, 701]          (119; drops 719, 709; Tier A `RelationRank`)
k=19 primesEighteen      [23, 29, …, 827]          (136; Euclidean `ExtAssemblyHigh`)
k=19 primesEighteenL4    [23, 29, …, 823]          (135; drops 827; unconditional L₄ `ZonotopeAssembly`)
k=19 primesEighteenRR    [23, 29, …, 821]          (134; drops 827, 823; Tier A `RelationRank`)
```

Full Euclidean greedy lists are `primesEleven`…`primesEighteen` in `ExtAssemblyHigh.lean`; tightened zonotope lists (`primesTwelveDual`, `primesSixteenDual`, `primesSeventeenDual`, `primesEighteenL4`) and their ready-to-use `posInt_*_of_primeDivs` assemblers are in `ZonotopeAssembly.lean`; tightened Tier A relation-rank lists (`primesSixteenRR`, `primesSeventeenRR`, `primesEighteenRR`) and their `posInt_*_rr_of_primeDivs` assemblers are in `RelationRank.lean`. Live `k = 11` is `primesTenB` in `ExtAssemblyEleven.lean` (kernel-checked). Live `k = 12` emptiness is rust-trust (`primesElevenTrust` in `ExtAssemblyTwelve.lean`). Live `k = 13` is rust-trust tight-only DualCap (`primesTwelveTrust` in `ExtAssemblyThirteen.lean`). `k = 14..19` lists are threshold-only.

`k = 11` notes: live list is `primesTenB` (`primesTenFast` minus `19` plus `263`). `p = 19` has `half < n`, so injective FastSieve is unsound. Tight tuple `(1..10)` survives every `ell` with `11 ∤ ell`. Small primes `31..109` use `fastCoverChainSearch` on `[2,2,2,2,11]` (`ell = 176`); `p > 110` use idea-B `fastTightOrbitChainSearch` (`ell = 16`, skip `×11`). Threshold `flag_ellipsoid_threshold_ten_b` is certified. Kernel-checked; **not** on the k=18/19 path.

`k = 12` notes: greedy `primesEleven` is **not** live. At `[2,2,3]` (`ell = 12`), `13..43`, `59`, `61`, `73`, `89` are survivors. Replacements go through `281`. Emptiness is `rustEmptyLog_sound` (log from `emit_rust_trust.py` after `lr-solver` printed `EMPTY`). Glue (`H₀ = 530`, lcm, assembler) is ordinary Lean.

`k = 13` notes: greedy `primesTwelve` / `primesTwelveDual` are **not** live. `K = 13` is prime, so idea B applies for `p > 156`. Stage-1 `[2,2,2,2]` (`ell = 16`, coprime to 13) with `LR_ORDERLY=4`. Small primes `17..163` and `173` are nontight or survivors; `443` timed out at 300s. Live list is 46 primes `167..439` (skip those). DualCap threshold (`ln D ≈ 273.87`, cap `272.57`, margin `+1.30`); Euclidean `274.37` is **not** met. Tight-only is `rustTightLog_sound` (`emit_rust_trust.py --mode tight`). Glue (`H₀ = 659`, DualCap `flagKDual 12`, lcm, assembler) is ordinary Lean.

### Extra first powers (`PrimePowerGate`)

`q^{e+1}` with `e = max { k | q^k ≤ n+1 }`. These are legal `posInt_of_primeDivs` moduli; `lcm(extras, baseLcm n)` contributes an extra factor `∏_{q ≤ n+1} q` (certified `lcm_extraPrimePowers*_base`). Not folded into the greedy `D` above; using them would shrink the prime lists.

| `n` | extras | extra factor | `ln` boost |
|---:|---|---:|---:|
| 10, 11 | `16, 25, 27, 49, 121` | 2310 | 7.75 |
| 12, 13, 14 | `+ 169` | 30030 | 10.31 |
| 15 | `25, 27, 32, 49, 121, 169` | 30030 | 10.31 |
| 16, 17 | `+ 289` | 510510 | 13.14 |
| 18 | `+ 361` | 9699690 | 16.09 |

---

## End-to-end verification times

Wall-clock to certify the **live** prime set (empty `I` / `I_ext` on every `p`, plus Lean glue where it exists).

| `k` | Rust `lr-solver` | Lean `native_decide` | Lean module | Notes |
|---:|---|---|---|---|
| 7 | `bench k7` **0.10s** | CoverChecker ~**5s** | `SevenRunners` | 8 primes, one file |
| 8 | `bench k8` **0.016s** | CoverChecker ~**25–35s** | `EightRunners` | 12 primes, one file |
| 9 | `bench k9` **0.13s** | FastSieve shards **1.4s** wall (slowest `p=181`) | `NineRunners` | 18 shards; old CoverChecker one-file was 2276s |
| 10 | survey `[5,2]` ~**11s** (192 core-s) | FastSieve shards **53s** wall / **~7 min** core | `TenRunners` | bound by `p = 251`; glue 1.2s |
| 11 | orbit-CRT **57.6s** (max `p=251` 6.5s) | hybrid FastSieve: emptiness `31..109` **~10 min** wall; idea-B `127..263` bound by `p=263` **4.0h** | `ElevenRunners` | kernel-checked; assembler **1.3s**; `p=19` dropped |
| 12 | `[2,2,3]` **~55s** emit (42 primes, 8 threads) | threshold **0.7s**; assembler **1.8s** | `TwelveRunners` | rust-trust; no FastSieve shards |
| 13 | `[2,2,2,2]` orderly **~52 min** emit (46 primes, 8 threads; bound by `p=431`) | DualCap threshold **1.1s**; assembler **0.6s** | `ThirteenRunners` | rust-trust tight-only + idea B; no FastSieve shards |
| 14–19 | — | thresholds **0.8s** (`ExtAssemblyHigh`) | — | greedy lists + `H₀`; emptiness open |

`ProductBoundExtHigh` (`H₀` for `k = 15..19`) lake-built in **4.5s**; `PrimePowerGate` in **0.6s**; `ZonotopeL4` (~55s) and `ZonotopeAssembly` (~80s, all `DualCap+V2` bounds `k = 7..19` + unconditional `S`-split `L₄` bounds/thresholds `k = 15..19`, pure kernel `decide`, zero `native_decide`); `RelationRank` (~99s, Tier A unconditional bounds + tightened thresholds/assemblers `k = 17..19`, pure kernel `decide`, zero `native_decide`).

`lake build LonelyRunner.TenRunners` (2026-11-26, after FastSieve dylib): shards in parallel, slowest `P251` 53s, assembler 1.2s. `NineRunners` FastSieve rewrite (2026-11-26): 18 shards, slowest `P181` 1.4s, assembler 0.7s.

---

## `k = 10` FastSieve shard times (live `lake`, 2026-11-26)

`fastCoverChainSearch 9 p stepsNine`, `public meta import FastSieve`. Times are lake “Built … (Ns)” (compile + `native_decide`).

| `p` | lake | `p` | lake | `p` | lake |
|---:|---:|---:|---:|---:|---:|
| 19 | 0.14s | 173 | 17s | 223 | 36s |
| 137 | 20s | 179 | 5.5s | 227 | 28s |
| 139 | 12s | 181 | 19s | 229 | 24s |
| 149 | 11s | 191 | 20s | 233 | 41s |
| 157 | 13s | 193 | 14s | 239 | 31s |
| 163 | 25s | 197 | 10s | 241 | 44s |
| 167 | 8.4s | 199 | 10s | 251 | **53s** |
| | | 211 | 26s | 257 | 48s |

Scratch (pure native, 18-core): wall 51s, 432 core-s; slowest `p=251` 51.0s. Rust same list: max `p=257` 1.03s, ~2.25× core-for-core vs FastSieve.

---

## `k = 11` FastSieve shard times (live `lake`, 2026-11-27)

Hybrid `primesTenB`. Emptiness shards: `fastCoverChainSearch 10 p [(2,true)×4, (11,false)]` (`ell = 176`). Idea-B shards: `fastTightOrbitChainSearch 10 p stepsTen` (`ell = 16`). Times are lake “Built … (Ns)”.

**Emptiness (`p ≤ 109`), wall ~10 min (6-way parallel after `p=31`):**

| `p` | lake | `p` | lake | `p` | lake |
|---:|---:|---:|---:|---:|---:|
| 31 | 318s | 53 | 629s | 107 | 630s |
| 43 | 623s | 97 | 620s | 109 | 628s |
| | | 103 | **633s** | | |

**Idea B (`p > 110`), bound by `p=263`:**

| `p` | lake | `p` | lake | `p` | lake |
|---:|---:|---:|---:|---:|---:|
| 131 | 73s | 173 | 767s | 223 | 7851s |
| 137 | 145s | 179 | 1695s | 227 | 7605s |
| 139 | 147s | 181 | 1703s | 229 | 7274s |
| 149 | 264s | 191 | 3091s | 233 | 9641s |
| 151 | 254s | 193 | 3107s | 239 | 9862s |
| 157 | 456s | 197 | 3263s | 241 | 9297s |
| 163 | 453s | 199 | 4290s | 251 | 12204s |
| 167 | 750s | 211 | 5785s | 263 | **14455s (4.0h)** |

`p = 127` was already cached when the B batch started (no lake “Built … (Ns)” in that log). Assembler `ElevenRunners` **1.3s**. Same searches in rust (`orbit-crt` / `solve`) are seconds, not hours — that gap is why `k ≥ 12` uses rust-trust instead of `native_decide`.

---

## Engine microbenchmarks

| Check | CoverChecker (interp) | FastSieve native | `LRC1` replay |
|---|---:|---:|---:|
| `k=9` `n=8` `p=53` `[3,3]` | 12.69s | 30ms (423×) | 24ms (`(8,53)`) |
| `(3,7)` | — | — | 0ms |
| `(6,41)` | — | — | 4ms |
| `(7,47)` | — | — | 3ms |
| `(9,19)` | — | — | 6ms |

FastCertChecker still in the IR interpreter is ~8.8× CoverChecker (1.44s on `p=53`); the dylib is the real jump. Precompile: `lake build FastSieve +FastSieve:dynlib`.

---

## How to add a row

1. Certify `H₀` / threshold in `ProductBoundExt`, `ProductBoundExtHigh`, `ExtAssembly`, `ExtAssemblyHigh`, or a dedicated `ExtAssembly*` file (`flag_ellipsoid_threshold_*`).
2. Paste the prime list and `ln D` / margin here (Python: `log(baseLcm * prod(ps))`). **Only primes `lr-solver` printed `EMPTY` (or completed tight-only, for prime `K`).** Greedy threshold lists are not live.
3. Record Rust `lr-solver survey n` (or `solve` / `orbit-crt`) wall / slowest `p`.
4. For **new `k` (default `k ≥ 14`):** emit `RustTrustLog.lean` / `RustTightLog.lean` with `tools/emit_rust_trust.py` (`--mode empty` or `--mode tight`), assemble via `RustTrust.lean`. Record emit wall + Lean glue. Do **not** start FastSieve `native_decide` shards.
5. Mark the set **live** only once `LonelyRunnerConjecture k` imports it. Say rust-trust in the Engine column if emptiness is `rustEmptyLog_sound` or tight-only is `rustTightLog_sound`.

Template:

```
| k | name | live/leftover/rust | # | max p | ln D | margin | chain | ell | engine |
| rust emit: …s; Lean glue: …s; (or lake shard times: p=… Ns; wall=…; glue=…) |
```
