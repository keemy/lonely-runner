# IDEAS.md — strategies to shrink the sieve workload (target: `k = 18, 19`)

Living strategy & benchmark digest. Lean claims and active tasks: [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md). Published bounds & prime sets: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md). Solver run plan: [`ideas/PLAN_k18_k19.md`](ideas/PLAN_k18_k19.md). Zonotope proofs: [`LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md`](LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md).

**Indexing:** Lean `k` = total runners, `n = k - 1` moving (papers' `k` = Lean `n`). `k = 18 ⇔ n = 17`, `k = 19 ⇔ n = 18`. `k = 16 / 17` are claimed externally (Allikvere Zenodo 23304361, Toner Zenodo 23552885) — do not replay those searches.

_Last cleaned: 2026-12-01. Pruned all disproved conjectures, withdrawn composite moduli, and dead-end `p²` / flatness / Fourier / LP proof routes into a concise **Disproved / Dead Ends** table at the bottom so nobody retries them. Updated to reflect landed `ALL_k18_k19.patch` (`O8 + sharding + knuth + klift`), landed `ZonotopeL4.lean` + `ZonotopeAssembly.lean` (`DualCap+V2` `k = 7..19` + unconditional `L₄` `k = 15..19`), landed `RelationRank.lean` + `RelationRankLow.lean` (Idea N Tier A across `k = 6..19`), landed **`RelationRankSchur.lean`** (Idea N Tier A+ for `k = 15..19`: Allikvere/Toner Schur shape factor + support-prefix PAV `γ(r,a)` + `gFull` + `(4,5)/(4,6)/(4,7)` exact bounds, dropping `1 / 3 / 4 / 4 / 4` top primes), and `ElevenRunners`–`ThirteenRunners` (`k ≤ 13` proved)._

---

## 0. Current Active Roadmap (`k = 18 / 19`)

| # | Idea | Status | Measured effect / next step for `k = 18 / 19` |
|---|---|---|---|
| **A** | **Capacity pruning + look-ahead** (`ideas/A_*`) | **LANDED** in `tools/solver` (`LR_CAP=2`) & Lean (`FastSieve.capOK` / `CapPrune`) | 7–8× wall speedup (`10–150×` fewer nodes). |
| **L** | **Lift-subtree pruning** (`ideas/L_*`) | **LANDED** in `tools/solver` (`LR_LIFT_PRUNE=1`) & Lean (`LiftPrune`) | 12–32× faster lifts. At `k = 18`, direct `[2,3,3]` (`ell = 18`) with L kills the tight orbit at `p ≥ 307` (`p = 307, 467` verified 0 survivors). |
| **M** | **Composite moduli `q^e` gcd fix** (`ideas/M_*`) | **LANDED** in `tools/solver` (`prime_divisors(ell * p)`) | No-op on primes. No `q^e` moduli in `k = 18/19` default lists without a survivor audit. |
| **O** | **Orderly root rule O4 + LEAF + sharding + `knuth`/`klift`** (`ideas/O_*`, `ideas/ALL_k18_k19.patch`) | **LANDED** in `tools/solver` (`LR_ORDERLY=4 LR_ORDERLY_LEAF=1`, forces `fix0` off). **Lean O open.** | 5.5–6.5× wall speedup at `n = 11..13`, ~7× (~10–11× nodes) at `n = 17/18`. **Next Lean step:** `exists_orderly_canonical_improper` + DFS soundness + `OP_ORDERLY_CUT` (~450–750 lines). Never set `LR_ORDERLY` when emitting Lean certs. |
| **B** | **Tight orbit kill at `Kp` + Prop C.2 binary lift** (S–T Prop 4.1 / Lemma 4.3 + App. C Prop C.2, `TightOrbit*.lean`, `TightOrbitLrc1.lean`, `WeightedShiftC2.lean`) | **LANDED** (`p ≥ 331` `linPatterns`, `BitSet8` LRC1 replay `p ≤ 1025`, and **Prop C.2 glue** `dvd_speedProd_nineteen_of_c2_stage` in `WeightedShiftC2.lean`). | **Mandatory for `k = 19`** (`K = 19` prime). Direct `linPatterns` works for `p ≥ 331`; Prop C.2 (`c2Cert`) closes the tight orbit for `p ∈ 163..317` with `j ≤ 2` (`163, 191` with `useW = true`; `277, 317` without `W`). At `k = 18`, direct `[2,3,3]` + L replaces B at `p ≥ 307`. |
| **W** | **Weighted shift for composite `d ∣ ell * p`** (Toner Lemma C.3, `WeightedShiftC2.lean`, `tools/solver` `LR_WSHIFT=1`) | **LANDED** in Lean (`WeightedShiftC2.lean`, `[propext, Classical.choice, Quot.sound]`) & `tools/solver` (`LR_WSHIFT=1`, off in `cert`). | Unlocks `c2Cert` down to `p = 163, 191` at `j = 2`; kills non-tight `ell = 16/32` shards at `p = 211, 233`; boosts `few_ext` 4.2× (`155 → 646` in 2.5 s) on `k = 19 p = 343`. |
| **LP** | **R24 Packing-Dual LP Cut + Warm Start + LP-RCF** (`tools/solver`: `lp.rs`, `lpw.rs`, `LR_LPCUT`, `LR_LPWARM`, `LR_LPRCF`) | **LANDED** in `tools/solver` (safe `std::time::Instant`, default OFF, ignored in `cert`, 11/11 tests). | ~2× wall speedup at top primes (`rem = 8..10`, 100–350× fewer nodes) stacking with A+L+O4; `11 199 2,2` probe cuts `cover_nodes` 13.9× (`7.92M → 572k`). Recommended: `LR_LPCUT=6/7 LR_LPCUT_MAX=8/9 LR_LPWARM=1 LR_LPRCF=1`. |
| **Z** | **Zonotope / Non-Euclidean Flag (`DualCap + 2D-Voronoi` + Unconditional `L₄`)** (`ZonotopeL4.lean`, `ZonotopeAssembly.lean`) | **LANDED** (pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). | **`k = 18`: `log B = 681.12` (`−4.00` nats, drops `p = 719`, `p_max = 709`)**; **`k = 19`: `log B = 788.84` (`−4.52` nats, drops `p = 827`, `p_max = 823`)**; also drops `p = 293` (`k = 13`) and `p = 617` (`k = 17`), and lowers `k = 15..17` to `411.05 / 492.50 / 582.44`. |
| **N** | **Relation-rank product bound (Tier A `k = 6..19`, Tier A+ `k = 15..19`, Tier B `k = 16..19` ALL LANDED)** (`RelationRank.lean`, `RelationRankLow.lean`, `RelationRankSchur.lean`, `RelationRankTierB.lean`) | **Tier A + Tier A+ + Tier B LANDED** (`k = 6..19`, pure kernel `by decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). | **Tier B (`RelationRankTierB.lean`, 36,309 lines):** **`k = 16`: `log B = 465.32` (`−29.98` nats vs Euc, 87 primes `p_max = 487`, drops 5 top primes)**; **`k = 17`: `log B = 553.38` (`−32.45` nats, 100 primes `p_max = 587`, drops 6 top primes; beats Toner's `557.80` / `p_max = 593`)**; **`k = 18`: `log B = 650.06` (`−35.06` nats, 115 primes `p_max = 673`, drops 6 top primes)**; **`k = 19`: `log B = 755.59` (`−37.77` nats, 130 primes `p_max = 787`, drops 6 top primes)**. (`k = 15`: Tier A+ `409.29`, `p_max = 433`; `k = 6..14`: Tier A in `RelationRankLow.lean`.) |
| **GPU** | **Cover DFS port (Metal / CUDA)** | **SPECULATIVE** (not built yet) | Main remaining multiplier (~10²–10³× per hardware-hour vs CPU, cf. Toner's 2,000 H100-h for `k = 17`). MRV + capacity + ratio tables are bit-parallel. |

### Current Cost Outlook (`k = 18 / 19`, A + L + M + O4 + LEAF landed, no `p²`)
- **M5 Max §3.8 pilot recalibration** (3.6–3.9× faster per core than the bot-box model; `n = 17 p = 719`: `1.43 µs/node/core`, `n = 18 p = 827`: `1.81 µs/node/core`):
  - **`k = 18` (`log B = 681.12`, `p_max = 709` greedy / adjusted for small-prime B-drops):** **~1.85e6 M5-core-h** (bot-box model: ~4.6–6.9e6 core-h).
  - **`k = 19` (`log B = 788.84`, `p_max = 823` greedy):** **~3.7e7 M5-core-h** (bot-box model: ~1.36e8 core-h).
- Top primes (`p ≥ 450`) have ~0% lift share; cost is almost entirely level-1 cover search (proving no cover exists).
- **Making `k = 18 / 19` practical** requires a **GPU port** of the cover DFS (plus Lean O for certifying O-pruned runs, and LRC1 orbit-leaf replay for `k = 19, p ≥ 513`).

---

## 1. Certified Prime Budgets (Rigorous `ZonotopeAssembly.lean`, `RelationRankSchur.lean` & `RelationRankTierB.lean` Bounds)

Threshold: `∑ ln p ≥ log B − ln baseLcm(n)`. All bounds below are proved unconditionally in [`LonelyRunner/Sieve/ZonotopeAssembly.lean`](LonelyRunner/Sieve/ZonotopeAssembly.lean) (`k = 13..14`), [`LonelyRunner/Sieve/RelationRankSchur.lean`](LonelyRunner/Sieve/RelationRankSchur.lean) (Tier A+, `k = 15`), and [`LonelyRunner/Sieve/RelationRankTierB.lean`](LonelyRunner/Sieve/RelationRankTierB.lean) (Tier B, `k = 16..19`), using strictly `[propext, Classical.choice, Quot.sound]` and pure kernel `by decide` (zero `native_decide`).

| `k` (`n`) | `log B` (Euc → Best Certified) | `baseLcm(n)` (`ln`) | Needed `∑ ln p` | Best Certified Greedy List (`#` / `p_max`) | Margin |
|---:|---|---:|---:|---|---:|
| 13 (12) | 274.37 → **272.57** *(DualCap+V2)* | 360360 (12.80) | 259.77 | `primesTwelveDual`: 55 / **283** *(drops 293)* | +1.26 |
| 15 (14) | 413.35 → **409.29** *(RelRank+Schur Tier A+)* | 360360 (12.80) | 396.49 | `primesFourteenRR2`: 78 / **433** *(drops 439)* | **+0.15** |
| 16 (15) | 495.30 → **465.32** *(RelRank Tier B)* | 720720 (13.49) | 451.84 | `primesFifteenTierB`: 87 / **487** *(drops 521, 509, 503, 499, 491)* | **+0.00** |
| 17 (16) | 585.83 → **553.38** *(RelRank Tier B)* | 12252240 (16.32) | 537.06 | `primesSixteenTierB`: 100 / **587** *(drops 617, 613, 607, 601, 599, 593)* | **+0.00** |
| **18 (17)** | 685.12 → **650.06** *(RelRank Tier B)* | 12252240 (16.32) | 633.74 | `primesSeventeenTierB`: 115 / **673** *(drops 719, 709, 701, 691, 683, 677)* | **+0.00** |
| **19 (18)** | 793.36 → **755.59** *(RelRank Tier B)* | 232792560 (19.27) | 736.33 | `primesEighteenTierB`: 130 / **787** *(drops 827, 823, 821, 811, 809, 797)* | **+0.00** |

*(Screened prime powers + B1/B2 note: most small `q^e` have infeasible `q`-block survivors, but screening found **`289 = 17²`** at `k = 18` (`+2.83 nats`, EMPTY at `2,3,3`, `1.32e13` nodes; `+5.97` with `529`) and **`361 = 19²`** (full EMPTY at `2,2`, `5.96e13` nodes) + **`289 = 17²`** (tight-only at `2,3,3`) at `k = 19` (`+5.78 nats`; `+7.72` with borderline `343 = 7³`, which drops `p = 787` to `p_max = 773`). With B1/B2 (`TightOrbitLrc1.lean` `BitSet8` covering `p ≤ 1025`), a pure `k = 19` Idea B list (`p ≥ 331`, dropping all 58 small primes) + `361 + 289` needs 113 primes up to `p_max = 1063`.)*

---

## 2. Validated & Landed Ideas (Summary)

### A. Capacity Pruning + Look-Ahead — **LANDED** (`ideas/A_capacity_pruning.md`)
- At each DFS node with `rem` runners left and uncovered time set `U`, prune if the sum of the `rem` largest `c_v = |mask_v ∩ U|` is `< |U|` (`LR_CAP=1`), plus `1/max-coverer` weighted bound (`LR_CAP=2`, default) and O(1) parent-count look-ahead on children.
- Verified identical `l1_covers` and survivors across 850+ configs (`n = 6..12`). Wall speedup: **7.4–7.9×** (`n = 10, 11 p = 251`), nodes cut **10–150×**.
- Lean soundness: `FastSieve.capOK` / `CapPrune.capOK_of_cover`.

### L. Lift-Subtree Pruning — **LANDED** (`ideas/L_lift_prune.md`)
- Precompute suffix intersections `S_j = ⋂_{j' ≥ j} (⋂_a good(v_{j'} + a·q_old))`; skip the entire remaining lift subtree whenever `m ∩ S_coord ≠ ∅`.
- Verified identical survivors across 24+ configs (`n = 6..13`). Speedup grows with `n`: **12×** (`n = 11`), **19×** (`n = 12`), **32×** (`n = 14`).
- Lean soundness: `LiftPrune.hasTimeWitness_of_lift_suffix` / `not_isImproper_of_lift_suffix`.
- **Key `k = 18` pilot finding:** direct `steps = [2,3,3]` (`ell = 18`) with Idea L kills the tight orbit at `p = 307` (`23.7M` nodes/s, 235k covers, 0 survivors) and `p = 467` (72 covers, 361k lifts, 0 survivors), eliminating composite-`K` Idea B at `p ≥ 307`.

### O. Orderly Root Rule (O4 + LEAF) + Sharding + `knuth`/`klift` — **LANDED in `tools/solver`** (`ideas/O_orderly_root_rule.md`, `ideas/ALL_k18_k19.patch`)
- Canonical key `(ρ(U), σ(U), sorted U)` under unit-orbit copies `U_s = fold(s⁻¹ T)`: O1 prefix ratio cut, O3 forbid propagation (`F_s = s·R<ρ ∪ s·R<ρ⁻¹`), O4 second-level tie-break at `τ₁(ρ)` (requires `split_depth ≥ 2`), LEAF exact orbit dedupe (`1` leaf per orbit), plus `(half+1)²` u16 ratio table.
- **Critical soundness invariant:** orderly **forces `fix0` off** (`ell_fix = 1`). Verified **201/201** configs identical survivor orbits vs `fix0` reference (0 mismatches); sharding **16/16** exact; `knuth` calibrated within 1–5% of exact.
- Wall speedup on top of A+L+M: **5.5–6.5×** at `n = 11..13`, **10–11× nodes / ~7× wall** at `n = 17, 18` (`18/827`: `6.41e16 → 5.77e15` nodes).
- **Lean status (open):** needs `exists_orderly_canonical_improper` (`ell_fix = 1`), DFS soundness in `FastSieve`, and `OP_ORDERLY_CUT` in LRC1 (~450–750 lines). `generate_cert` ignores `LR_ORDERLY` so Lean certs stay sound with `fix0`.

### B. Tight Orbit Kill at `Kp` — **LANDED (Lean stage-1)** (`ideas/B_tight_orbit_kill.md`)
- For odd prime `K = n + 1` (`k = 19`, `K = 19`), S–T Prop 4.1 / Lemma 4.3 (`TightOrbit.lean`, `LinPatterns*.lean`, `TightOrbitAssembly.lean`, `FastSieve.fastTightOrbitChainSearch`) kills every lift of `(1..n)` at level `Kp` without the infeasible `K^{n-1}` lift.
- `k = 19` status: `linPatterns_nineteen` covers all `p ≥ 331` (`p > 342` proved uniformly + `331, 337` shards). Remaining work: generalize drop-ins from `steps = []` to real `steps` (`[2,2]` already leaves `tight_only=true` at `p = 571`); LRC1 orbit-leaf replay for `p ≥ 513` (BitSet4 caps at `p ≤ 509`); handle/drop `p ≤ 317` where `linPatterns` fails.
- `k = 11` rehearsal (`ElevenRunners`): **proved** using `primesTenB` (`[2,2,2,2,11]` for `p ≤ 109`, Idea B `ell = 16` for `p > 110`).

### M. Composite Moduli `q^e` — **LANDED (fix only)** (`ideas/M_composite_moduli.md`)
- Fixed `LevelTables.ell_primes = prime_divisors(ell * p)` so `d = q` gcd/few-exception rules fire (31/31 configs match Lean `isExtImproper` brute force).
- Most small odd prime powers (`81, 125, 243, 289, 343` at `k = 16`) have genuine `q`-block survivors requiring infeasible `×q` lifts; only `361` passed audit at `k = 16`. Do not add `q^e` to `k = 18/19` without a `klift` survivor audit.

### Z. Zonotope / Non-Euclidean Flag Bounds (`DualCap + 2D-Voronoi` + Unconditional `L₄`) — **LANDED** (`LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md`)
- Replaced the disproved freeze-6 `ρ = 4/5` approach with two uniform HKZ breakthroughs in [`ZonotopeL4.lean`](LonelyRunner/Sieve/ZonotopeL4.lean) (6,734 lines) and [`ZonotopeAssembly.lean`](LonelyRunner/Sieve/ZonotopeAssembly.lean) (7,123 lines):
  1. **`DualCap + 2D HKZ Voronoi` (`flagKDual n`, `6 ≤ n ≤ 21`, zero `H₀` recertification):** cuts `log B` by `−0.56..−3.05` nats; immediately drops `p = 293` (`k = 13`), `p = 617` (`k = 17`), and `p = 719` (`k = 18`).
  2. **Martingale `L₄` randomized Babai + `Q`-weighted Hölder + `v_S^⊥` Bessel + water-filling/Abel + multi-bucket 1D `S`-split:** cuts `k = 15..19` unconditionally to `411.05 / 492.50 / 582.44 / 681.12 / 788.84` (dropping **`p = 827`** at `k = 19`!). At `k = 7..14`, `L₄` adds `+0.00` over `DualCap+V2` (`r ≥ 6` dimension threshold + `M₄` penalty).

### N (Tier A + Tier A+). Relation-Rank & Schur-Complement Speed-Product Bounds — **LANDED (`k = 6..19`)** (`RelationRank.lean`, `RelationRankLow.lean`, `RelationRankSchur.lean`)
- **Tier A (`RelationRank.lean` 11,273 lines / ~99s + `RelationRankLow.lean` 3,451 lines / ~38s):** discrete-sum Riesz product (`riesz_odd_sub_even_gt_delta`, zero `MeasureTheory`), Cauchy–Binet dual-sublattice splitting (`weighted_flag_bound_of_dual_sublattice`), `𝔽₂` saturated odd-coset lattice, `[3,3,3]` & `[3,3,5]` rigidity, complete `k = 6..16` classification (`k = 6..9` `δ < 0`; `k = 10..13` rank-1/2 survival; `k = 14 → 341.51`), and Tier A bounds `k = 15..19` (`411.30 / 487.46 / 574.44 / 673.30 / 781.12`).
- **Tier A+ (`RelationRankSchur.lean`, 12,616 lines / ~142s; pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):** incorporates all 5 kernel-formalizable Allikvere/Toner geometric & arithmetic methods:
  1. **Schur-complement shape factor `H_{0,r}`** (`det_gram_schur_bound` + weighted AM-GM + 1D calculus `schur_amgm_cert`, `r ∈ 3..8`, `k = 15..19`).
  2. **Parity & full-support lemmas** (`exists_full_row_index_basis` giving `gFull(r, a)`, `greedy_at_most_one_full_odd`).
  3. **Support-prefix PAV clearance `γ(r, a)`** (`affine_density_bound`, `support_clearance`, `weighted_flag_bound_of_dual_sublattice_{custom,pav,pavQP,center}` via Barthe log-det + Edmonds greedy + equal-margin center points).
  4. **Exact small-support classifications:** `(4, 5)` (`rank4_supp5_impossible_of_delta_ge` for `k = 18, 19`, `rank4_supp5_bound_of_delta_ge` `D ≤ 60` for `k = 16, 17`), `(4, 6)` (`rank4_supp6_det_le_{225,133,81}` + `rank4_supp6_bound_fifteen` with center-point rescue), and `mod-4` two-triple lemma (`f2_odd_weight_sum_mod4`, `rank4_supp7_has_two_wt3_eighteen` for `k = 19`).
  5. **Support-aware pure-kernel `QPair` `by decide` DP** (`checkDlimTableQP`, `checkOddSupport`, `relation_rank_schur_bound_of_cert`).
- **Certified Tier A+ results (`k = 15..19`):**
  - **`k = 15` (`n = 14`):** `log B = 409.29` (`−4.06` vs Euc / `−2.01` vs Tier A), `primesFourteenRR2` (78 primes, **`p ≤ 433`**, drops `439`, `+0.15` margin).
  - **`k = 16` (`n = 15`):** `log B = 475.29` (`−20.01` vs Euc / `−12.17` vs Tier A), `primesFifteenRR2` (89 primes, **`p ≤ 499`**, drops `521, 509, 503`, `+2.45` margin).
  - **`k = 17` (`n = 16`):** `log B = 564.72` (`−21.11` vs Euc / `−9.72` vs Tier A), `primesSixteenRR2` (102 primes, **`p ≤ 599`**, drops `617, 613, 607, 601`, `+1.44` margin).
  - **`k = 18` (`n = 17`):** `log B = 662.90` (`−22.22` vs Euc / `−10.40` vs Tier A), `primesSeventeenRR2` (117 primes, **`p ≤ 683`**, drops `719, 709, 701, 691`, `+0.20` margin).
  - **`k = 19` (`n = 18`):** `log B = 767.96` (`−25.40` vs Euc / `−13.16` vs Tier A), `primesEighteenRR2` (132 primes, **`p ≤ 809`**, drops `827, 823, 821, 811`, `+1.01` margin).

- **Tier B (`RelationRankTierB.lean`, 36,309 lines; pure kernel `by decide`, zero `native_decide`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):**
  1. **B3 (Rank-6 global & support bounds):** exact support bounds for `a = 7..10` plus eigenvalue/Abel lattice pruning (`checkRank6Global_{15..18}`) for `a ≥ 11`.
  2. **B1 + B4 (Rank-4 `(4, 5)`–`(4, 8)` + piecewise shape subdivision):** closes every rank-4 support cardinality `a ≥ 5` (`rank4_tierB_bound_{15..18}`).
  3. **B2 (Rank-5 rescue):** TU basis-change + `det(I + Cᵀ C) · det(H Hᵀ) ≤ (tr / d)^d` + parity/normalized AM-GM for `a = 7` (`rank5_a7_rescue`) and disjoint-even coset + eigenvalue lattice rescue (`rank5_non7_rescue_aux`).
  4. **Certified Tier B results (`k = 16..19`):**
     - **`k = 16` (`n = 15`):** `log B = 465.32` (`−29.98` vs Euc / `−9.97` vs Tier A+), `primesFifteenTierB` (87 primes, **`p ≤ 487`**, drops `521, 509, 503, 499, 491`).
     - **`k = 17` (`n = 16`):** `log B = 553.38` (`−32.45` vs Euc / `−11.34` vs Tier A+; beats Toner's `557.80` / `p ≤ 593`), `primesSixteenTierB` (100 primes, **`p ≤ 587`**, drops `617, 613, 607, 601, 599, 593`).
     - **`k = 18` (`n = 17`):** `log B = 650.06` (`−35.06` vs Euc / `−12.84` vs Tier A+), `primesSeventeenTierB` (115 primes, **`p ≤ 673`**, drops `719, 709, 701, 691, 683, 677`).
     - **`k = 19` (`n = 18`):** `log B = 755.59` (`−37.77` vs Euc / `−12.37` vs Tier A+), `primesEighteenTierB` (130 primes, **`p ≤ 787`**, drops `827, 823, 821, 811, 809, 797`).

### Remaining Speculative Levers (`k = 18 / 19`)
1. **GPU port of the cover DFS (highest priority):** Toner's 2,000 H100-h for `k = 17` vs ~7.7e5 CPU core-h in our model indicates ~10²–10³× per hardware-hour. MRV + `capOK` + ratio tables are bit-parallel.

---

## 3. Disproved Ideas & Dead Ends (DO NOT RETRY)

| Idea / Claim | Verdict | Exact Reason / Counterexample |
|---|---|---|
| **Freeze-6 18-point `ρ = 4/5` zonotope splice** (`ProductBoundRho.lean` / `KannanCover.lean`) | **DISPROVED** | Explicit orthogonal-basis counterexamples at `n = 12, s = 7..11` (pair `(0, 1)` orthogonal to first-2 and last-2 planes) give `18pt_D / (0.5√E) = 0.8275..0.9173 > 0.80`; even full CVP fails `0.80` at `s = 7` (`0.8090`). Superseded by `ZonotopeL4.lean`. |
| **Orderly + `fix0`** (Round 7) | **DISPROVED (unsound)** | Drops valid survivor orbits whenever the min-root-rank copy's scaled coordinate is not a unit mod `ℓ_fix` (e.g. `7/23/[2,2,2]` falsely returns `EMPTY`). Fixed by forcing `fix0` off (`ell_fix = 1`). |
| **`p²` multiplicity (`C`) — all sub-lemmas & proof routes** (Rounds 3–16) | **Sub-lemmas DISPROVED; all proof/compute routes DEAD** | *(The full mod-`p²` conjecture `S(K, p)` for `p ≥ 3.3K` has no counterexample at `K = 19`, so it remains an open research problem, NOT a usable tool for `k = 18/19`.)* **Disproved sub-statements:** (1) `C-prime` at level `Kp` fails at `K = 7` (`p = 11, 17`), `K = 11` (`p = 13, 17, 19, 23, 37`), `K = 13` (`p = 17, 19`), `K = 17` (`p = 19`); (2) `p`-free `P*(2)` fails at `K = 7` (240 tuples), `K = 11, 17`; (3) composite-`K` `K`-adic tower fails (survivors grow with `p`); (4) bounded Barajas–Serra multiplier families fail even at `K = 7`; (5) fiberwise shifted discrete LR mod `p` fails for every `p`; (6) lattice inverse theorem `IT` fails in the coarse regime `p ≲ 1.6K` (verified misses at `K = 13 p = 17`, `K = 16 p = 19` with `λ₁·p = 6–7`). **Proved barriers:** general flatness/Kannan–Lovász/Banaszczyk/Bohr inverse theorems are vacuous at `p ≤ 512` (`2^{18} > p²`); covering/ladder proofs are blocked for `3 ≤ d ≤ 16`; Fourier overshoots by `~10⁷×`; `d = 1` heights `p/n..3.4p` require classifying near-tight/tight 17-tuples (LRC-hard); direct mod-`p²` certification costs `~p^{16}` (`> 10^6` core-h already at `p = 29`). |
| **Composite moduli `81, 125, 243, 289, 343` at `k = 16`** | **WITHDRAWN / INFEASIBLE** | Genuine Lean-`isExtImproper` `q`-block survivors (`10^{11}..5\cdot 10^{14}`) at `ℓ = 16` require infeasible `×q` lifts (`q^{14}` per survivor). |
| **Composite-`K` Idea B at small `k = 18` primes & `steps=[5]`** | **DISPROVED / UNVIABLE** | `C(17, p)` fails at `p ∈ {19, 23, 29, 37, 41, 43, 47, 59, 61}` (and one extra lift does not reliably kill small composite-`K` primes). `steps=[5]` with `fix0` off takes ~3.2 s/cover; superseded at `p ≥ 307` by direct `[2,3,3]` + Idea L. |
| **LP / fractional per-prime certificate** | **DEAD** | Fractional cover number `τ* ≈ (p-1)/(2p/K) ≈ K/2 < n`, so LP duality can never certify emptiness. |
| **Large-`p` flatness / rigidity (`R`)** | **DEAD** | Flatness threshold `P₀ ~ H^n ≫ p_max`; non-algorithmic (`H ~ 50` at `n = 15`). |
| **Beck–Everett short relations (`‖m‖₁ ≤ 2k+3`) as a mod-`p` sieve** | **DEAD** | Vastly more short relations in `ℤ^n` than residues mod `p ≈ 500–800`. |
| **Fourier / zero-sum global product bound** | **DEAD** | Scale-free (produces relations, not size); a single rank-1 Fourier relation *worsens* the flag bound (`W·τ₁ ≈ 41 > 1`). |
| **Search micro-heuristics (`PRIV`, `IRR`, `TAU`, incremental `c_v`, `O2`, non-MRV roots)** | **DEAD (no/negative gain)** | `PRIV`/`IRR` cut `< 0.05%`; incremental `c_v` is slower at `p ≤ 512`; `O2` cuts `< 1%`; max/median-degree roots are 3–35% slower than MRV. |
| **`L₄` prefix booster at `k = 7..14`** | **ZERO GAIN** | Adds `+0.00` nats over `DualCap + 2D-Voronoi` on the `shapeQ` ellipsoid (`r ≥ 6` dimension threshold + `M₄` penalty). |

---

## Round 17 (2026-12-01): k = 19 small primes, tight orbit and budget reality check

**Main finding:** k = 19 cannot close with primes ≥ 331 alone.
- At the RR bound, need = 761.85. Primes 331..821 give 479.2 nats, and every prime up to 1021 gives 683.9.
- Small primes are mandatory, and at small primes there are **two** obstructions:
  1. the tight orbit, now solved by Toner's binary-lift trick (idea T);
  2. non-tight "cover + free speed" survivors, which still block p ≲ 200.

| Idea | Verdict | Evidence |
|---|---|---|
| **T. Binary lift, then Lemma 4.3 at modulus `2^j p`** (Toner, Zenodo 23552885, App. C, Prop C.2) — `ideas/T_binary_lift_tight_orbit.md`, `ideas/T_c2check.c` | **VALIDATED, ready.** The tight orbit closes at **all 29 primes 163..317** at K = 19 with j ≤ 2. | Seconds per prime. Reproduces Toner's k = 17 data exactly (149: j=2, 191: j=1, 197: j=2). Replaces C(18,p): about 1e5 core-h and no Lean theorem. Lean already has `tight_lifts_extProper` (no primality) and `linPatterns_of_mul_lt` (no primality), so it only needs CRT glue plus a Bool check. p = 157 fails at j = 2; p < 157 needs j ≥ 3, which this DFS can't finish. |
| **W. Weighted shift (Toner Lemma C.3) for composite d \| ℓ** — `ideas/W_weighted_shift.{md,patch}` (`math.rs` only, `git apply --check` OK, behind `LR_WSHIFT=1`) | **USEFUL at p ≥ 211, not enough below.** | Sampled shards with ℓ = 16/32: **0 non-tight survivors at p = 211, 233** (ℓ = 8 still leaves about 3e3). At p ≤ 199, non-tight survivors flood at ℓ = 8/16 (61..199 tested). |
| **Small-prime floor for k = 19** | **About 211 in practice** (Toner's floor at K = 17 was 149). | With p ≥ 211: 590.6 nats, **171 short**. With p ≥ 163: 637.5, 125 short. Closing that gap needs one of: Tier B / Allikvere–Toner-style rank-4/5 classification (Toner's k = 17 bound is 557.80 vs our RR 574.44, i.e. **−16.6 nats**, and the gap should be larger at n = 18); C.3 at d = 32/64 for 163..199; or raising the solver cap past 1025 (about 1e7 core-h per prime). |
| Partial-slope Lemma 4.3 (use only the linear slopes present at p < 331) | **DEAD** | An explicit v at K = 19 has exactly one good pair (s,a) = (3,6) (`v = 16 8 3 5 13 12 6 6 15 6 8 3 10 4 5 8 0 12`). Relabelling moves that slope anywhere, so any missing slope breaks it. Nonlinear patterns rescue it (more than 600 witnesses at p = 307..317), but that is just C(n,p) again. |
| Two-prime tight pairing (no counterexample is tight at two small primes) | **DEAD as computed** | Knuth estimate 8e16 nodes per pair at n = 18. Genuine non-tight improper pairs exist at p ≈ 1.2K (n = 10, 13·17). |
| C(n,p) speedups / random failure probes | **No gain** | Probes find 0 failures even where C(17,p) is known to fail, so they're uninformative. Linear-only DFS is 3e16 nodes. |

**B scan (`tightgen3`, 300 s per prime, FIRSTFAIL):**
- k = 19 (n = 18): 25 primes, 23..317, all "no failure within 300 s". Inconclusive, and now mostly superseded by T for p ≥ 163.
- k = 18 (n = 17): **new failures at p = 73, 79, 109** (in addition to 19..61). No failure in 300 s at 71, 83..107, 113..719.

**Recommended next steps:**
1. Land T's glue lemma.
2. Port `T_c2check` into `lr-solver`.
3. Screen 163..330 at ℓ = 16/32 with `LR_WSHIFT=1` on the full tree (not samples).
4. Treat the remaining 125–171 nat k = 19 gap as the real blocker. Bound work (Tier B) is the most likely lever.

## Round 18 (2026-12-01): W sound, tight orbit closed down to p = 61, budget is a cost problem
Details: [`ideas/R18_tight_orbit_and_floor.md`](ideas/R18_tight_orbit_and_floor.md).
- **W (C.3 weighted shift) is SOUND.**
  - Mechanism brute force: 1.07e8 t0 tested, 0 failures. The relaxed condition gives 106,773 failures, so the test is sharp.
  - In the solver, W only ever lowers survivor counts (e.g. 129,137 → 38,849).
  - W is required at p ≈ 211: without it ℓ = 16 floods; with it ℓ = 16 leaves 0.
- **T (C.2): the tight orbit is closed for every prime 61..317 at k = 19.**
  - j ≤ 2 at 107..317, except 139 and 157 need j = 3.
  - j = 3 at 71, 73, 89, 101, 103. j = 4 at 67, 83, 97. j = 5 at 61, 79.
  - p = 59 is dead (643,532 non-unit lifts at j = 2).
  - New checker: `ideas/T_c2inc.py` (incremental, so it's fast). The tight orbit no longer sets the floor.
- **Non-tight survivors set the floor.** Head-of-tree samples with W:
  - ℓ = 32 leaves 0 at 131..199, except 157, which needs ℓ = 48/64.
  - At 127, ℓ = 32 floods but ℓ = 64 leaves 0. At 113, ℓ = 64 leaves 0.
  - Heuristic floor is about 113–139, pending full-tree screens.
- **Budget correction:** with the 1025 cap, the "125–171 nat gap" in Round 17 is gone. What's left is cost (box-core-h, level 1):
  - k = 19: floor 211 costs 1.05e9; floor 139 costs 4.6e8; floor 113 costs 3.5e8.
  - k = 18: floor 211 costs 2.3e7; floor 113 costs 1.1e7.
  - Lowering the floor is worth about 3× what Tier B −30 nats is worth.
- **Tier B (rank-4/5) is deferred.** Rough estimate: −25 to −30 nats at k = 19, worth about 2.5–3.5e8 core-h.
- **Next:**
  1. Full-tree ℓ = 32/64 W screens at 101..199.
  2. Land C.2 glue for j ≤ 5, and land W.
  3. Do k = 18 first.

## Round 19 (2026-12-01): floor screens with W at ℓ = 32/64, and lift cost — see [`ideas/R19_floor_screens.md`](ideas/R19_floor_screens.md)
- **Correction:** the round-18/19 sample tables reported "0 non-tight" because the parser was broken. With `LR_SKIP_TIGHT=1`, every SURVIVOR is non-tight. Re-runs found real non-tight survivors:
  - k = 19: p = 149 at ℓ = 32 (full tree), p = 127 at ℓ = 32, and p = 199 at ℓ = 16.
  - k = 18: p = 113 at ℓ = 64 (≥ 1000 in one item).
  - The survivors are 2-adic families, with most coordinates ≡ 0 mod 2⁵–2⁸.
- **Fixes:** at 127, ℓ = 64 or ℓ = 96 (2⁵·3) clears the failing item (0 in 1e5 covers). At k = 18 p = 113, ℓ = 192 (2⁶·3) clears the failing covers (0 in 583 covers, about 2.6 s per cover). A full tree for p = 149 at ℓ = 96 was still running when this was written.
- **Floor verdict:** no prime in 101..199 is proven usable yet. The heuristic floor stays at 113 for k = 19, using ℓ = 64 at 113..157 and ℓ = 32 at ≥ 163. k = 18: floor 113, with p = 113 at ℓ = 192. The full trees should run on the M5 or cluster; the commands are in the doc.
- **Lift cost, measured:** ℓ = 32 slows covers/s by 9.3× at 163, 5.4× at 181, 2.0× at 211 and 1.0× at ≥ 307. The cost sits at p ≈ 600–1000, so **the cost table is unchanged when lifting is included**:
  - k = 19: 3.5e8 box-core-h at floor 113 (1.05e9 at 211).
  - k = 18: 1.07e7 at floor 113, plus about 1.9e5 for B checks (k = 18 has no C.2 because K = 18 is composite; p = 109 fails B).
- **Idea:** an adaptive ×3 retry on survivor covers only, instead of a globally longer chain. A ×3 lift is about 8× slower per cover.

## Round 20 (2026-12-01): full-tree / sharded floor screens at 113/127, and an adaptive ×2/×3 lift — see [`ideas/R20_floor_full_trees.md`](ideas/R20_floor_full_trees.md)
- **k = 19, p = 113, ℓ = 64 (full tree, 223 split-4 items):** 205/223 items EMPTY, **0 non-tight survivors** in about 1.2e7 level-1 covers. Items 0–17 (the heavy head) were still running at write time. Likely usable; not yet proven.
- **k = 19, p = 127, ℓ = 64 (sample, 20 of 413 items):** 0 survivors in 426k covers. Likely usable.
- **k = 18, p = 113, ℓ = 64 (sample, 20 of 407 items):** 1 item fails (≥ 1000 non-tight). That's the second failing item after R19's #45, so ℓ = 64 fails here. Re-running that item at 2⁵·3 or 2⁶·3 gives 0 survivors in the same 1768 covers; 2⁵·3 needs half the lifts.
- **p = 149 (ℓ = 96) full tree:** still running (cap about 15:35 UTC+8). The output goes to `r19/full_18_149_2,2,2,2,2,3.out` on the box.
- **Adaptive lift:** the survivors are 2-adic ladders, with about 2/3 of the coordinates ≡ 0 mod ℓ. Proposed rule: take ×3 when at least n/2 coordinates are saturated, otherwise ×2. Emulated per item with `adaptive.sh` (2⁶ → 2⁵·3 → 2⁶·3), it costs about 1.8× at k = 18, p = 113, versus 8–16× for a global ×3.
- **Cost table: unchanged** (k = 19: 3.5e8; k = 18: 1.07e7 + 1.9e5 B, floor 113). Small primes are ≤ 1e4 core-h of the total.
- **Knuth estimator warning:** it overestimates W+orderly trees by about 700×. Size trees from item timings instead.

## Round 21 (2026-12-01): p = 149 at ℓ = 96, full trees at 113/127, adaptive k = 18 — see [`ideas/R21_runs.md`](ideas/R21_runs.md)
- **p = 149, ℓ = 96 (k = 19), full tree:** TIMEOUT at 5400 s (2 threads) with **0 non-tight survivors in 26,762,752 level-1 covers**. At ℓ = 32 the same tree failed within 1.48e7 covers. Upgraded to "likely usable at ℓ = 96" (not complete).
- **k = 19, p = 113, ℓ = 64, 18:10 (UTC+8) check:** 209/223 items EMPTY, 0 survivors in ≈4.14e7 covers over all attempts. Items 0–3 finished EMPTY on the 2 h relaunch (21,938,632 covers, including item 1 in 46.8 min / 7.17e6 covers). Left: items 4–17 (4, 5, 6 were running at the check).
- **k = 19, p = 127, ℓ = 64:** 248/413 EMPTY, 0 survivors, 521,552 covers. Remaining: 165 head items (0–163 and 167).
- **k = 18, p = 113 adaptive** (2⁶ → 2⁵·3 → 2⁶·3 → 2⁶·3²): 209/407 EMPTY at 2⁶, 45,866 covers; the remaining 198 items (197 down to 0) are still running, and nothing has been escalated to 2⁵·3 yet. Item 9 (known 2⁶ survivor) is last.
- **Probes below 113:** k = 19 p = 101 and 107 at ℓ = 64, head items 0–29, 300 s each. 11 items each finished, all TIMEOUT (inconclusive), 0 survivors, 0 EMPTY. Floor 101 is still open.
- **The box was replaced mid-round** and its jobs were lost. Long heads should go to the M5 or a cluster; the commands are in the doc (remaining 113 items are 4–17).
- **Cost table unchanged:** k = 19 3.5e8, k = 18 1.07e7 + 1.9e5 B (floor 113). A 101 floor would bring k = 19 to 2.73e8, but the probes have not cleared any head item.

## Round 22 (2026-12-01): connections to other areas — see [`ideas/R22_connections_survey.md`](ideas/R22_connections_survey.md)
- **Cost sensitivity (why a big win must be p-uniform):** the top 10 primes carry 50–60% of the cost.
  - Tier B (−30 nats) is worth 1.39×.
  - Floor 61 is worth 1.95×.
  - Floor 61 plus 100 nats is worth 7.5× (k=19 goes from 3.5e8 to 4.7e7).
- **1. Reduced-cost fixing from ILP branch-and-bound (`ideas/R22_reduced_cost_fixing.md`, `R22_rcf.patch`, `LR_RCF=1`): VALIDATED, incremental.**
  - The cap2 weights are an LP dual. Any class with 1 − y(A_v∩U) > rem − y(U) is in no completion, so it is skipped and
    forbidden in the subtree.
  - Covers were identical in every test.
  - In Rust with orderly, nodes fell 1.4–1.75× but wall time only 1.0–1.1× (n=10 p=307: 63.9 → 58.6 s). Without orderly,
    wall fell 1.5–2.8×. In Python, full RCF cut nodes 1.7× at n=10 and 2.1× at n=11, so the gain grows with n.
  - Benchmark at n=17/18 before landing.
- **2. SAT/CP-SAT (OR-tools) on the level-1 cover problem: DEAD.** It found 2 of 117 covers in 600 s at n=9 p=251, where
  the DFS takes 7.3 s.
- **3. Bohr / Diophantine "covers are small-height integer vectors": DEAD.** Non-tight cover orbits reach height 0.35p
  (n=10, p=251/307).
- **4. Coupling k=18 into k=19 via the LRC(n−1) slack ("strong private time"): DEAD** (1.00× nodes).
- **5. Mixed-radix C.2 (×3 lifts) for the tight orbit at p ≤ 61: LOW.** Non-unit lifts blow up (91k at p=59 L=3).
- **Dead by argument:**
  - Kneser / Cauchy–Davenport (they bound sumsets, not unions).
  - Character sums (Pólya–Vinogradov is vacuous at p < 1000).
  - Large sieve (loses ln N per prime).
  - Multi-relation mod-p filters (counting).
- **Literature:** nothing new for k ≥ 18. Trakulthongchai's spectra paper (2611.38398) is the nearest structural tool for a
  p-uniform L3, but it needs an effective version.
- **Priorities unchanged:**
  1. L3 uniform proof (about 450×).
  2. Floor screens (r21).
  3. Tier B.
  4. Hardware.

---

## Round 23 — going deeper: LP bound at real size, uniform-p barrier, caching (2026-12-01)

Ranked:
1. **The LP bound is much stronger than cap2 at real size** (promising, not yet a wall-time win).
   The fractional cover LP prunes 100% of sampled nodes at rem<=7 (k=18, p=701) and rem<=8 (k=19, p=821).
   LP medians are 7.62 / 8.29 vs cap2 ~6.3 / ~6.7. Subtrees shrink 266–293x in node count, with no covers lost.
   Blocker: HiGHS takes ~86 ms per LP vs a ~32 ms Rust subtree (k=19 rem 8). A custom early-exit warm dual
   ascent at ~5 ms would give ~6x on the dominant rem-8 layer. Full plan: ideas/R23_lp_bound_top_primes.md.
   The earlier "LP too slow" verdict came from n=10, where subtrees are tiny. It does not hold at the top primes.
2. Root-only LP + reduced-cost knapsack: 3.33x fewer nodes at rem-8 roots (break-even in time), 1.01x at
   rem 9. Dead as a cheap substitute.
3. Full RCF (LR_RCF=2): k=18 p=701 ~1.12x faster node rate. Small n: up to 2.4x fewer nodes but often slower
   in wall time (n=10 p=307 orderly: 75.0 s / 60.1 s / 94.7 s for rcf0/1/2). Keep rcf1. rcf2 is not worth it.
4. Memo / nogood caching: dead. Residual-state repeats are 1.8% (8.9% unit-canonical) at n=8 p=101 and
   0.11% at p=151.
5. Inclusion–exclusion / transfer matrix: dead (2^half, no locality in t).
6. Track A, uniform in p: no. The only ineffective step in the structure theorem is compactness. The needed
   inverse theorem ("large-p covers have bounded height") is the barrier. Level-1 non-tight survivors
   persist to p=887 for n=5 and n=7 (n=6: 757). Explained by H/(2δ) for near-tight real vectors.
   See ideas/R23_uniform_lemma_track_A.md.

---

## Round 24: fast LP cut, go/no-go (2026-12-01)

**Verdict: GO, ~2x at the top primes. Real, but not the hoped-for 6x.**
- **What:** a custom Rust f32 simplex on the packing dual, with early exit, a verified and rescaled y (sound
  regardless of float error), LP reduced-cost fixing, and a warm start from the parent node's tableau.
- **Soundness:** checked against HiGHS on 6060 dumped k=19 p=821 nodes. The bound was never above HiGHS,
  with 0 unproven prunes. Cover sets were identical in every small-n test (n=7..10, orderly on/off, LP at almost every node).
- **End to end (CPU, same native binary, cut off vs on):**
  - k=19 p=821 rem-10 subtrees: 12.15 → 5.69 s (2.13x)
  - k=19 p=821 rem-9: 3.005 → 1.233 s (2.44x)
  - k=18 p=701 rem-9: 3.70 → 1.58 s (2.34x); rem-8: 1.79 → 0.95 s (1.88x)
  - p=503/661: ~1.7x
  - Nodes drop 100–350x everywhere.
- **Correction to R23:** the "32 ms per rem-8 subtree" was wall time under box load. In CPU time it's ~1–6 ms.
  That's why the gain is ~2x and not 6x.
- **Overall:** k=19 ~1.5–1.8x, stacking with the other levers. LP time is now ~95% of what's left, so a faster
  LP (sparse revised simplex) is the next lever.
- **Settings:**
  - k=19: `LR_LPCUT=7 LR_LPCUT_MAX=9 LR_LPRCF=1 LR_LPWARM=1`
  - k=18: `LR_LPCUT=6 LR_LPCUT_MAX=8 LR_LPRCF=1 LR_LPWARM=1`
- **Lean:** each prune comes with a short certificate (a rational y).
- Details and patch: ideas/R24_fast_lp_cut.md, R24_lpcut.patch, R24_lpw.rs, R24_lp_cold.rs.

---

## Round 25: Active-set LP (`#1`), multi-`k` `W` floor screen (`#2`), and CG cuts / branching (`#3`) (2026-12-03)

All three tracks implemented cleanly across all `k` (`16/16` `cargo test` + `3` ignored sweeps, `0` warnings; exact cover/survivor equivalence verified; disabled in `generate_cert`; off by default):

1. **Track #1 (`LR_LPACTIVE=1`, [`tools/solver/src/lp_active.rs`](tools/solver/src/lp_active.rs)) — VALIDATED WIN (~2.6× faster LP):**
   - Active-set / lazy-row packing-dual LP (`DualIncr`) reusing only `Vec<u16>` parent binding rows per depth (`max_diff <= 2.74e-4` across 80 `k=10..19` nodes).
   - Microbenchmarks vs dense `lp::lp_bound` (`early=true`): `k=10 p=199` **1.14×** (`45.9→40.2 µs`), `k=13 p=307` **1.65×** (`133.5→81.0 µs`), `k=18 p=701 rem=7..9` **2.55×** (`948.0→371.3 µs`, `m_act=132` vs `335`), `k=19 p=821 rem=8..9` **2.64×** (`1955.7→740.3 µs`, `m_act=170` vs `396`).
   - Full-tree `k=13 p=251 [2,2]` (`O4+LEAF`): `8.58s` vs `9.91s` for `LR_LPWARM=1` (faster even than `250×140` warm dense tableaux).
   - *Key observation:* at `rem=4..9`, optimal packing duals spread across `23..161` nonzero times, so active rows stabilize at `~49..170` (`~2.3–2.7×` smaller than `m_full`, not `6–16`). Note that greedy packing crash did not beat `DualIncr` on `k=13..19`.
2. **Track #2 (`scripts/screen_floor.py`, [`ideas/R25_floor_screen.md`](ideas/R25_floor_screen.md)) — VALIDATED `W` CLEARANCE IN HEAD PROBES:**
   - `k=18 p=113` shard `9/407` (`[2,2,2,2,2,3]`, `W=1`): scanned all `1,768` covers with **`0` survivors** (eliminating the `2^6` R21 survivor). Head probes for `k=18` `71..113` (`[2,3,3]..[2,2,2,2,2,3]`) and `k=19` `101..149` (`ℓ=64, 96`) all showed `non_tight=0`; `k=19 p=343` `[2,2,2]` dropped `104 → 0` non-tight with `W=1`. (Full-tree sharded completion still required to lower the proven floor.)
3. **Track #3 (`LR_LPCUTS=0|1|2`, `LR_BRANCH=0|1|2|3`, [`tools/solver/src/lp_cuts.rs`](tools/solver/src/lp_cuts.rs)) — MIXED / NODE REDUCTION WITHOUT CPU WALL WIN:**
   - **0-½ CG odd-set cuts (`cg_strengthen`, `LR_LPCUTS=1`):** 100% sound (`0` violations vs brute-force integer opt; exact `1.5→2.0` on triangle, `2.5→3.0` on 5-cycle), prunes `34%` of near-threshold nodes at `k=13 p=251` (`202k / 590k`), **but** at `k=18 p=701 / k=19 p=821` (`rem=8..9`) the LP relaxation is tight enough that average cut lift is only `+0.015..+0.023` (max `+0.047`) at `~3.5–4.6 ms/call` — net CPU slowdown (`8.58s → 34.75s` on `k=13 p=251`). Leave `LR_LPCUTS=0` for CPU runs.
   - **Branching (`LR_BRANCH=1|2|3`, applied at `depth >= 3 || !orderly`):** Cuts `cover_nodes` **`25–36%`** (`k=9 p=101`: `Mode 1 DualMrv` `-24.6%` nodes & `74.7→67.4 ms`; `k=13 p=251`: `Mode 3 LpDualStrong` `52.9M → 33.6M` nodes and `LR_BRANCH=2` LP-free `125.2M → 83.5M` nodes), though strong-branching overhead cost wall time at `k=12..13` (`7.49s → 10.91s` for `Mode 2`; `8.58s → 10.77s` for `Mode 3`; `9.49s` for `Mode 1`). Relevant mainly if GPU-porting deep trees where fewer branches beat cheap look-ahead.

---

## Round 26: Wave 1 — Silver-Inspired Extensions (`S0`, `S5`, `S7`) (2026-12-04)

1. **`S0` — Certified `k = 20, 21` Baseline Bounds ([`Bounds20_21.lean`](LonelyRunner/Sieve/Bounds20_21.lean), `scripts/compute_h0_20_21.py`):**
   - Pure kernel `by decide` (zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
   - **`k = 20` (`n = 19`):** sharp `H₀ = 1971`, `baseLcm 19 = 232792560`, Euclidean `910.72` / DualCap+V2 `907.94`, 153 primes `p ≤ 947` (numeric `L₄ ≈ 905.66`, `Tier B ≈ 870.12`).
   - **`k = 21` (`n = 20`):** sharp `H₀ = 2217`, `baseLcm 20 = 232792560`, Euclidean `1037.36` / DualCap+V2 `1034.45`, 171 primes `p ≤ 1063` dropping `1069` (numeric `L₄ ≈ 1031.75`, `Tier B ≈ 993.81`).
2. **`S5` — Forced Prime Powers ([`ForcedPrimePowers.lean`](LonelyRunner/Sieve/ForcedPrimePowers.lean), `scripts/find_forced_divisors.py`):**
   - Ported Silver's MIT-licensed `ForcedDivisors.lean` + `CertCheckers.lean` `LiftTree` framework (`D16..D20` reductions `+4.28..+8.37` nats over `baseLcm`), strictly `[propext, Classical.choice, Quot.sound]`, zero `native_decide`.
   - Certified `2^2` (`n = 16..20`), `2^3` (`n = 3`), and `3^4` (`n = 2`), **and found an exact obstruction (`find_adversary`):** pure `q`-adic trees (`2^5, 3^3, 5^2`) cannot close at `n = 16..20` through `M = 256, 81, 125` because `(q^{e-1}, r_1..r_{n-1})` blocks `100%` of grid `T`.
3. **`S7` — `sbdd4` Weighted-Gain `(B)/(E)` Pruning ([`WeightedGain.lean`](LonelyRunner/Sieve/WeightedGain.lean), [`wgain.rs`](tools/solver/src/wgain.rs), `LR_WGAIN=0|1|2|3`):**
   - Ported Silver's MIT-licensed `Search.lean` §(b) + `TopSum.lean` (`topSum_delete_sound` justifying `O(1)` `(E)` deletions), strictly `[propext, Classical.choice, Quot.sound]`.
   - Exact cover/survivor equivalence verified (`19/19` `cargo test --release`, `0` warnings). On tight `k = 19 p = 821` residual nodes, `LR_WGAIN=2..3` achieves **`46–53%` `(B)` prunes + `58–77` `(E)` deletions/node** at **`3.2–15.2 µs/node`** (`~50×` cheaper than LP); on `k = 12 p = 199 [2,2]` (`O4+LEAF`), `LR_WGAIN=3` cuts `cover_nodes` **`7.92M → 2.56M`** (`3.1×`), and `LR_WGAIN=2 + LR_LPACTIVE=1` cuts nodes **`7.92M → 841k` (`9.4×`)**.

---

## Round 27: Wave 2 — Silver Weighted Product-Bound Stack (`S1`, `S2`, `S3`) + Composite Tight Orbit (`S6`) (2026-12-04)

All four standalone Lean modules compiled cleanly with **0 `sorry`, 0 warnings, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`** (adapting David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner` onto our `HasLR` / `LonelyRunnerPosInt` / `speedProd` interface without touching frozen files):

1. **[`WeightedRounding.lean`](LonelyRunner/Sieve/WeightedRounding.lean) (`S1A`, 2,034 lines):** `Rounding`, `ProductBound` (`wInner`, `wNormSq`, `leverageScore`, `coord_rounding_bound`, `log_prod_le_of_rounding`), `Budget.AllOK_iff` (`WithinBudget` / `withinQ`), `FlagBound` (`speedWeight`, `theorem_G_T1`, `theorem_G_T3w`, `lemma_X2_log_prod_le`), and Babai `nearest_plane_weighted` (`theorem_G_T1_tSum_gt_of_gs`).
2. **[`StagedClosure.lean`](LonelyRunner/Sieve/StagedClosure.lean) (`S3`/`S2A`):** `Waste` (`waste_log`), `Staged` (`staged_closure`), KZ prefix pooling (`kz_prod_ge_of_pooled`, `section_bound_R2`), `Lemma X1/X3` (`heavy_class_closed_PD`), `checkPool`, Taylor log certs (`half_mul_log_lt_of_rat_cert`), `staged_cells_log_prod_lt`, and pure-kernel `checkCellFinal_16_4_7` (`decide +kernel`).
3. **[`TorusRppClosure.lean`](LonelyRunner/Sieve/TorusRppClosure.lean) (`S1B`/`S2B`):** `Lemma W+` + Edmonds polytope `indep_polytope_le_convex_bases`, `Lemma L3+` (`contractSubspace`, `theorem_G_T3w_of_L3_plus`, `hasLR_of_L3_plus`), `Lemma R++` (`projDiff`, `rppQOfW_strictConcaveOn`, `phiUpQ`/`withinRppQ`), `T7` (`FinMatroidRank`, `subspace_proper_flat_card_le`), non-circular `PB → PD` `staged_cells_pb_pd_closure`, and `Budget.AllOK ↔ flagFdelta` Wave-3 bridges.
4. **[`CompositeTightOrbit.lean`](LonelyRunner/Sieve/CompositeTightOrbit.lean) (`S6`, 5,661 lines) & `scripts/build_tight_tree.py`:** Composite-`K` `interval_model` (no `gcd(Q, K+1) = 1` needed) + `TightCertTree`, `TightStepTree`, and `TightMaskTree`. Unconditional kernel certificates via `by decide`: **`k = 6` full `hypTightH_5_ge91`**, **`k = 18` full `hasLR_tightLift17_ge5000`** (`d = 2` + `d = 3` + 2-stage `3 → 9` step-lift, plus `diagLift_17_2_ge1621`), **`k = 20` `diagLift_19_4_ge1901`**, and **`k = 21` `diagLift_20_3_ge4000`**. Ready for Wave 3 (`S4`: `k = 16..21` cell-table/torus-LP optimizer).
