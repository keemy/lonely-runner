# IDEAS.md — strategies to shrink the sieve workload (target: `k = 18, 19`)

Living strategy & benchmark digest. Lean claims and active tasks: [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md). Published bounds & prime sets: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md). Solver run plan: [`ideas/PLAN_k18_k19.md`](ideas/PLAN_k18_k19.md). Zonotope proofs: [`LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md`](LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md).

**Indexing:** Lean `k` = total runners, `n = k - 1` moving (papers' `k` = Lean `n`). `k = 18 ⇔ n = 17`, `k = 19 ⇔ n = 18`. `k = 16 / 17` are claimed externally (Allikvere Zenodo 23304361, Toner Zenodo 23552885) — do not replay those searches.

_Last cleaned: 2026-11-28. Pruned all disproved conjectures, withdrawn composite moduli, and dead-end `p²` / flatness / Fourier / LP proof routes into a concise **Disproved / Dead Ends** table at the bottom so nobody retries them. Updated to reflect landed `ALL_k18_k19.patch` (`O8 + sharding + knuth + klift`), landed `ZonotopeL4.lean` + `ZonotopeAssembly.lean` (`DualCap+V2` `k = 7..19` + unconditional `L₄` `k = 15..19`), landed `RelationRank.lean` (Idea N Tier A at `k = 17..19`, dropping 2 top primes at each dimension), and `ElevenRunners`–`ThirteenRunners` (`k ≤ 13` proved)._

---

## 0. Current Active Roadmap (`k = 18 / 19`)

| # | Idea | Status | Measured effect / next step for `k = 18 / 19` |
|---|---|---|---|
| **A** | **Capacity pruning + look-ahead** (`ideas/A_*`) | **LANDED** in `tools/solver` (`LR_CAP=2`) & Lean (`FastSieve.capOK` / `CapPrune`) | 7–8× wall speedup (`10–150×` fewer nodes). |
| **L** | **Lift-subtree pruning** (`ideas/L_*`) | **LANDED** in `tools/solver` (`LR_LIFT_PRUNE=1`) & Lean (`LiftPrune`) | 12–32× faster lifts. At `k = 18`, direct `[2,3,3]` (`ell = 18`) with L kills the tight orbit at `p ≥ 307` (`p = 307, 467` verified 0 survivors). |
| **M** | **Composite moduli `q^e` gcd fix** (`ideas/M_*`) | **LANDED** in `tools/solver` (`prime_divisors(ell * p)`) | No-op on primes. No `q^e` moduli in `k = 18/19` default lists without a survivor audit. |
| **O** | **Orderly root rule O4 + LEAF + sharding + `knuth`/`klift`** (`ideas/O_*`, `ideas/ALL_k18_k19.patch`) | **LANDED** in `tools/solver` (`LR_ORDERLY=4 LR_ORDERLY_LEAF=1`, forces `fix0` off). **Lean O open.** | 5.5–6.5× wall speedup at `n = 11..13`, ~7× (~10–11× nodes) at `n = 17/18`. **Next Lean step:** `exists_orderly_canonical_improper` + DFS soundness + `OP_ORDERLY_CUT` (~450–750 lines). Never set `LR_ORDERLY` when emitting Lean certs. |
| **B** | **Tight orbit kill at `Kp`** (S–T Prop 4.1 / Lemma 4.3, `ideas/B_*`) | **LANDED** (Lean glue, Lemma 4.3, `K = 19` `p = 331, 337` shards, CRT splice, `fastTightOrbitChainSearch` soundness). Drop-ins still `ell = 1`. | **Mandatory for `k = 19`** (`K = 19` prime; `19^{17}` lifts infeasible). Works for `p ≥ 331`; BitSet4 caps at `p ≤ 509` (needs LRC1 orbit-leaf replay for `p ≥ 513`); `p ≤ 317` fails `linPatterns`. At `k = 18`, `K = 18` is composite (Prop 4.1 N/A; direct `[2,3,3]` + L replaces B at `p ≥ 307`). |
| **Z** | **Zonotope / Non-Euclidean Flag (`DualCap + 2D-Voronoi` + Unconditional `L₄`)** (`ZonotopeL4.lean`, `ZonotopeAssembly.lean`) | **LANDED** (pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). | **`k = 18`: `log B = 681.12` (`−4.00` nats, drops `p = 719`, `p_max = 709`)**; **`k = 19`: `log B = 788.84` (`−4.52` nats, drops `p = 827`, `p_max = 823`)**; also drops `p = 293` (`k = 13`) and `p = 617` (`k = 17`), and lowers `k = 15..17` to `411.05 / 492.50 / 582.44`. |
| **N** | **Relation-rank product bound (Tier A landed; Tier B optional)** (`RelationRank.lean`) | **Tier A LANDED** (`k = 17, 18, 19`, pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). **Tier B open.** | **Tier A:** **`k = 17`: `log B = 574.44` (`−11.39` nats, drops `617, 613`)**; **`k = 18`: `log B = 673.30` (`−11.82` nats, drops `719, 709`, `p_max = 701`)**; **`k = 19`: `log B = 781.12` (`−12.24` nats, drops `827, 823`, `p_max = 821`)**. **Tier B** (Gram-determinant classifications, est. additional `−20..−30` nats) can plug directly into `weighted_flag_bound_of_dual_sublattice` / `ellipsoid_bound_of_dual_sublattice`. |
| **GPU** | **Cover DFS port (Metal / CUDA)** | **SPECULATIVE** (not built yet) | Main remaining multiplier (~10²–10³× per hardware-hour vs CPU, cf. Toner's 2,000 H100-h for `k = 17`). MRV + capacity + ratio tables are bit-parallel. |

### Current Cost Outlook (`k = 18 / 19`, A + L + M + O4 + LEAF landed, no `p²`)
- **M5 Max §3.8 pilot recalibration** (3.6–3.9× faster per core than the bot-box model; `n = 17 p = 719`: `1.43 µs/node/core`, `n = 18 p = 827`: `1.81 µs/node/core`):
  - **`k = 18` (`log B = 681.12`, `p_max = 709` greedy / adjusted for small-prime B-drops):** **~1.85e6 M5-core-h** (bot-box model: ~4.6–6.9e6 core-h).
  - **`k = 19` (`log B = 788.84`, `p_max = 823` greedy):** **~3.7e7 M5-core-h** (bot-box model: ~1.36e8 core-h).
- Top primes (`p ≥ 450`) have ~0% lift share; cost is almost entirely level-1 cover search (proving no cover exists).
- **Making `k = 18 / 19` practical** requires a **GPU port** of the cover DFS (plus Lean O for certifying O-pruned runs, and LRC1 orbit-leaf replay for `k = 19, p ≥ 513`).

---

## 1. Certified Prime Budgets (Rigorous `ZonotopeAssembly.lean` & `RelationRank.lean` Bounds)

Threshold: `∑ ln p ≥ log B − ln baseLcm(n)`. All bounds below are proved unconditionally in [`LonelyRunner/Sieve/ZonotopeAssembly.lean`](LonelyRunner/Sieve/ZonotopeAssembly.lean) (`k = 13..16`) and [`LonelyRunner/Sieve/RelationRank.lean`](LonelyRunner/Sieve/RelationRank.lean) (Tier A, `k = 17..19`), using strictly `[propext, Classical.choice, Quot.sound]` and pure kernel `decide` (zero `native_decide`).

| `k` (`n`) | `log B` (Euc → Best Certified) | `baseLcm(n)` (`ln`) | Needed `∑ ln p` | Best Certified Greedy List (`#` / `p_max`) | Margin |
|---:|---|---:|---:|---|---:|
| 13 (12) | 274.37 → **272.57** *(DualCap+V2)* | 360360 (12.80) | 259.77 | `primesTwelveDual`: 55 / **283** *(drops 293)* | +1.26 |
| 15 (14) | 413.35 → **411.05** *(`L₄`)* | 360360 (12.80) | 398.26 | `primesFourteen`: 79 / 439 | +4.48 |
| 16 (15) | 495.30 → **492.50** *(`L₄`)* | 720720 (13.49) | 479.01 | `primesFifteen`: 92 / 521 | +3.94 |
| 17 (16) | 585.83 → **574.44** *(RelRank Tier A)* | 12252240 (16.32) | 558.12 | `primesSixteenRR`: 104 / **607** *(drops 617, 613)* | **+4.53** |
| **18 (17)** | 685.12 → **673.30** *(RelRank Tier A)* | 12252240 (16.32) | 656.98 | `primesSeventeenRR`: 119 / **701** *(drops 719, 709)* | **+2.90** |
| **19 (18)** | 793.36 → **781.12** *(RelRank Tier A)* | 232792560 (19.27) | 761.85 | `primesEighteenRR`: 134 / **821** *(drops 827, 823)* | **+1.26** |

*(Optional extra boost: folding `PrimePowerGate` extra powers `q^{e+1}` adds `+13.14` nats at `k = 17, 18` and `+16.09` nats at `k = 19` once small-prime-power emptiness certificates are built.)*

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

### N (Tier A). Relation-Rank Speed-Product Bounds — **LANDED** (`LonelyRunner/Sieve/RelationRank.lean`)
- Modular 5-section formalization (11,273 lines, pure kernel `decide`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, lake-built in ~99s):
  1. **Discrete-sum Riesz product** (`riesz_odd_sub_even_gt_delta`, finite averaging over `t = k / N`, zero `MeasureTheory`) + degree-6 Taylor lower bounds on `rieszDelta`.
  2. **General dual-sublattice orthogonal splitting + Cauchy–Binet `Q`-coupling** (`weighted_flag_bound_of_dual_sublattice`) and **reduced shape factors `H_{0,r}`** (`ellipsoid_bound_of_dual_sublattice`, `r ∈ 3..8`, `k = 17..19`) — modular and ready for future Tier B plug-in.
  3. **Tier A `𝔽₂` saturated odd-coset lattice + even-elimination + Schur `m = 1` parity + `[3,3,3]` rigidity + pure-kernel `by decide` odd-only DP** (`exists_low_det_of_checkOddDP`).
- **Unconditional gains:** **`k = 17 → 574.44` (`−11.39` vs Euc / `−8.01` vs `L₄`, `primesSixteenRR` `p ≤ 607`, drops `617, 613`)**; **`k = 18 → 673.30` (`−11.82` vs Euc / `−7.82` vs `L₄`, `primesSeventeenRR` `p ≤ 701`, drops `719, 709`)**; **`k = 19 → 781.12` (`−12.24` vs Euc / `−7.73` vs `L₄`, `primesEighteenRR` `p ≤ 821`, drops `827, 823`)**.

### Remaining Speculative Levers (`k = 18 / 19`)
1. **GPU port of the cover DFS (highest priority):** Toner's 2,000 H100-h for `k = 17` vs ~7.7e5 CPU core-h in our model indicates ~10²–10³× per hardware-hour. MRV + `capOK` + ratio tables are bit-parallel.
2. **Relation-rank Tier B (moderate, saturating):** Gram-determinant classifications (rank 4–8) plugging directly into `RelationRank.weighted_flag_bound_of_dual_sublattice` / `ellipsoid_bound_of_dual_sublattice` for an estimated additional `−20..−30` nats (moving `p_max` ~701→691 / ~821→797), saturating near `−45` nats total.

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
