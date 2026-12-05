# IDEAS.md — strategies to shrink the sieve workload (target: `k = 18..21`)

Living strategy & benchmark digest. Lean claims and active tasks: [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md). Bounds & prime sets: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md). Solver run plan: [`ideas/PLAN_k18_k19.md`](ideas/PLAN_k18_k19.md). Zonotope proofs: [`LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md`](LonelyRunner/Sieve/HANDOFF_ZONOTOPE.md).

**Indexing:** Lean `k` = total runners, `n = k - 1` moving (papers' `k` = Lean `n`). `k = 18 ⇔ n = 17`, `k = 19 ⇔ n = 18`, `k = 20 ⇔ n = 19`, `k = 21 ⇔ n = 20`. Do not replay Allikvere (`k = 16`, Zenodo `23304361`), Toner (`k = 17`, Zenodo `23552885`), or Silver (`k = 18`, Zenodo `24662550`; `k = 19`, Zenodo `24822932`) searches. **Frontier is now `k = 20, 21`** (Silver closed `k = 19` on 2026-12-05).

_Last cleaned: 2026-12-04. Consolidated superseded R17–R24 status diaries, intermediate pre-Tier-B budgets, and duplicate notes; incorporated landed `RelationRankTierB`, `WeightedShiftC2`, `TightOrbitLrc1`, `lp_active` (`LR_LPACTIVE`), `lp_cuts` (`LR_BRANCH`/`LR_LPCUTS`), `wgain` (`LR_WGAIN`), and Silver Wave 1–3A Lean modules (`Bounds20_21`, `ForcedPrimePowers`, `WeightedGain`, `WeightedRounding`, `StagedClosure`, `TorusRppClosure`, `CompositeTightOrbit`, `FlagGeometry`, `BudgetTablesExt`)._

---

## 0. Current Active Roadmap (`k = 18..21`)

| # | Idea / Component | Status | Effect & Current Next Step |
|---|---|---|---|
| **A** | **Capacity pruning + look-ahead** (`ideas/A_*`) | **LANDED** in `tools/solver` (`LR_CAP=2`) & Lean (`FastSieve.capOK` / `CapPrune`) | 7–8× wall speedup (`10–150×` fewer nodes). |
| **L** | **Lift-subtree pruning** (`ideas/L_*`) | **LANDED** in `tools/solver` (`LR_LIFT_PRUNE=1`) & Lean (`LiftPrune`) | 12–32× faster lifts; direct `[2,3,3]` + L kills `k = 18` tight orbit at `p ≥ 307` (`p = 307, 467` verified 0 survivors). |
| **M** | **Composite moduli `q^e` gcd fix** (`ideas/M_*`) | **LANDED** in `tools/solver/src/math.rs` (`prime_divisors(ell * p)`) | Unlocks screened prime powers (`361`, `289`, etc.). Never add unscreened `q^e`. |
| **O** | **Orderly O4/O5 + LEAF + sharding + `knuth`/`klift`** | **LANDED** in `tools/solver` (`LR_ORDERLY=4|5|auto LR_ORDERLY_LEAF=1`); Lean math core **DONE** in `Orderly.lean` | 5.5–7× wall speedup (`fix0` off); `O5` adds depth-3 `(rho,sigma,tau)` tie-break + `O4`/`O5` forbid propagation; `auto` keeps `O0` for `p <= 8n`. DFS replay awaits approval on frozen `FastSieve.lean`. |
| **B** | **Tight orbit kill at `Kp` + LRC1 + C.2 + composite `K`** | **LANDED** (`TightOrbit*`, `TightOrbitLrc1.lean`, `WeightedShiftC2*`, `CompositeTight*`, **`CompositeTightBridge.lean`**) | **Mandatory for `k = 19`** (`linPatterns` `p ≥ 331`; `c2CertGen`). Composite `K`: `CompositeTightBridge` (`dvd_speedProd_{twelve,sixteen,eighteen}_of_rustTightLift`) + solver `tight_lift_only` + `--mode tight-lift`. |
| **W** | **Weighted shift for composite `d ∣ ell * p`** (Toner Lemma C.3) | **LANDED** in Lean (`WeightedShiftC2.lean`, `WeightedShiftC2Gen.lean`) & `tools/solver` (`LR_WSHIFT=1`, off in `cert`) | Unlocks `c2Cert` down to `p = 163, 191` (`j = 2`), kills non-tight `ell = 16/32` at `p = 211, 233`; boosts `few_ext` 4.2× on `k = 19 p = 343`. |
| **LP** | **Active-set packing-dual LP + warm start + RCF** (`lp.rs`, `lp_active.rs`) | **LANDED** in `tools/solver` (`LR_LPACTIVE=1`, `LR_LPCUT`, `LR_LPWARM=1`, `LR_LPRCF=1`) | `LR_LPCUT` cuts `100–350×` nodes (~2× CPU); **`LR_LPACTIVE=1`** adds **2.55–2.64×** LP speedup (`k=18/19` top primes) via lazy rows + `DualIncr`. |
| **WGAIN** | **`sbdd4` weighted-gain `(B)/(E)` + incremental `cv`/`deg` + unit prop** (`wgain.rs`, `solver.rs`) | **LANDED** in Lean (`WeightedGain.lean`) & `tools/solver` (`LR_WGAIN=0..3`, `LR_WGAIN_MIN_REM=3`, `LR_UNIT_PROP`) | **3.4–3.8×** fewer nodes vs `O4` on `k = 12..13`; incremental `cv`/`deg` stack + forced-speed unit prop + `INV_F64` LUT (`O5+UP` = `5.35×` faster than `O0` on `k=12 p=227`). |
| **Z / N** | **Zonotope (`DualCap+V2`, `L₄`) & Relation-Rank Tier A / A+ / Tier B** | **LANDED** (`Zonotope*`, `RelationRank*`, `Bounds20_21.lean`, strictly standard axioms) | Tier B cuts `log B` by **`−29.98..−37.77` nats** (`k = 16..19` → `465.32 / 553.38 / 650.06 / 755.59`), dropping `5..6` top primes (`p_max = 673 / 787`). `k = 20, 21` `DualCap+V2`: `907.94 / 1034.45`. |
| **S4** | **Silver Cell-Coupled `U_bound` + `(4,7)` Certs + `D_max` + Multi-Rank `R++(M=128)` `PB → PD` (`k = 7..21`)** | **LANDED** (`FlagGeometry` `6,310` lines, `GcdShiftGen` `1,343` lines, `BudgetTablesExt`/`Low`, `StagedCells`/`Low`, **`StagedPrimeFloors` `10,746` lines**, 0 `sorry`) | `k = 16..21` `strict_PB_Dmax` **`451.63..981.03`**, Track A = Track B **`393.13..839.37`**; `StagedPrimeFloors` certifies **18** Track A lowered-floor & screened-`q^e` lists (`k = 18 p ≥ 173` + `289`; `k = 19 p ≥ 163`, `p ≥ 211` + `361,289,343`; `k = 20 p ≥ 211` `[211..937]` < `1025`). |
| **S5** | **`W`-Sliced `R++` + `SchurShapeW` + `PddWaste` + `GenumCaps` + Rust `lr-wbounds` (`k = 7..21`)** | **LANDED** (`BudgetTablesW*`, `SchurShapeWCerts*`, `RelationCaps*`, `GenumCaps*`, `StagedCellsWLow`/`W16..21`, `tools/wbounds`, `tools/genum`, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`) | `tools/wbounds` (`lr-wbounds`): **`~12.9×`** faster `k = 18..21` build (`107.2s` vs `1,385.3s` Python, `108 MB` vs `677 MB`) + `k = 7..17` in **`4.20s`**. Lowers `k = 7..17` best tracks to **`30.17 / 46.84 / 68.27 / 94.10 / 125.55 / 163.21 / 206.07 / 254.15 / 309.68 / 382.67 / 448.91`** and `k = 18..21` to **`523.04 / 605.79 (Set II) / 701.22 / 809.37`** (`StagedCellsW19` also closes `Silver_Q18`). |
| **GPU** | **Cover DFS port (Metal / CUDA)** | **OPEN (highest compute priority)** | Main remaining multiplier (`~10²–10³×` per hardware-hour vs CPU). Pair bit-parallel DFS with `LR_WGAIN` + GPU-friendly `LR_BRANCH`. |

---

## 1. Current Certified Prime Budgets (`k = 13..21`)

Threshold: `∑ ln p ≥ log B − ln baseLcm(n)`. All bounds below are certified unconditionally in Lean (`0 sorry`, `0 warnings`, pure kernel `by decide`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

| `k` (`n`) | `log B` (Euc → Best Certified) | `baseLcm(n)` (`ln`) | Needed `∑ ln p` | Best Certified Greedy List (`#` / `p_max`) | Margin | Lean Source |
|---:|---|---:|---:|---|---:|---|
| 13 (12) | 274.37 → **272.57** *(DualCap+V2)* | 360360 (12.80) | 259.77 | `primesTwelveDual`: 55 / **283** *(drops 293)* | +1.26 | `ZonotopeAssembly` |
| 15 (14) | 413.35 → **409.29** *(Tier A+)* | 360360 (12.80) | 396.49 | `primesFourteenRR2`: 78 / **433** *(drops 439)* | +0.15 | `RelationRankSchur` |
| 16 (15) | 495.30 → **465.32** *(Tier B)* | 720720 (13.49) | 451.84 | `primesFifteenTierB`: 87 / **487** *(drops 5 top)* | +0.00 | `RelationRankTierB` |
| 17 (16) | 585.83 → **553.38** *(Tier B)* | 12252240 (16.32) | 537.06 | `primesSixteenTierB`: 100 / **587** *(drops 6 top)* | +0.00 | `RelationRankTierB` |
| **18 (17)** | 685.12 → **650.06** *(Tier B)* | 12252240 (16.32) | 633.74 | `primesSeventeenTierB`: 115 / **673** *(drops 6 top)* | +0.00 | `RelationRankTierB` |
| **19 (18)** | 793.36 → **755.59** *(Tier B)* | 232792560 (19.27) | 736.33 | `primesEighteenTierB`: 130 / **787** *(drops 6 top)* | +0.00 | `RelationRankTierB` |
| **20 (19)** | 910.72 → **907.94** *(DualCap)* / **856.44** *(`strict_PB_Dmax`)* / **730.32** *(Strict & AllOK→PD)* | 232792560 (19.27) | 888.67 / 730.32 | `primesNineteen`: 153 / **947** (`Strict→PD` `D₁₉` `730.32`: **125 / 751**; `p≥347`: **109 / 1051**) | +2.78 / +0.41 | `Bounds20_21` / `StagedCells` |
| **21 (20)** | 1037.36 → **1034.45** *(DualCap)* / **981.03** *(`strict_PB_Dmax`)* / **839.37** *(Strict & AllOK→PD)* | 232792560 (19.27) | 1015.18 / 839.37 | `primesTwentyDual`: 171 / **1063** (`Strict→PD` `D₂₀` `839.37`: **141 / 863**; `p≥401`: **123 / 1229**) | +2.19 / +0.02 | `Bounds20_21` / `StagedCells` |

*Screened prime powers on Tier B:* adding screened `289` at `k = 18` gives `+2.83` nats (`+5.97` w/ `529`); adding `361` (full EMPTY at `[2,2]`) + `289` (tight-only at `[2,3,3]`) at `k = 19` gives `+5.78` nats (`+7.72` w/ `343`, dropping `p_max` to `773`).
*`S4` Cell-Coupled Sharp `Cᶜ` `H₀`-Free Staged `PB → PD` prime breakthroughs ([`ideas/S4_staged_bounds_k16_k21.md`](ideas/S4_staged_bounds_k16_k21.md), [`ideas/S4_staged_bounds_k7_k15.md`](ideas/S4_staged_bounds_k7_k15.md), `StagedCells.lean`, `StagedCellsLow.lean`, adapted from Silver `github.com/silverdavi/lonely-runner` / Zenodo `10.5281/zenodo.24662550`):* discharged via `FlagGeometry` (`6,310` lines: `log_prod_le_cell_{sharp,amgm}`, `scaled_clearance_ge_quarter_margin_of_ge_15`, 15-piece `ex1` `qmax(t)`, `ex2`/`ex3`), `GcdShiftGen` (`1,343` lines: `dmaxTable` + `rankPrefPowN` per-rank `min(sharp, amgm)` + `heavy_class_closed_Dmax_of_cell_table`), `(4,7,126)` Schur theorems `schur_H_{15..20}_r4_{sum1,out}`, `RelationRankTierB`, and `RppAllOK` (`M = 128`). **Prime-Free Stage 1 (`strict_PB_Dmax`, ZERO primes, ZERO `hcoloop`)** reaches **`451.63 / 539.45 / 635.85 / 741.12 / 856.44 / 981.03`** (`k = 16..21`); **Track A (`Strict → PD`, `S = 3..5` T8 stages, zero `hcoloop`) collapses identically onto Track B (`AllOK → PD`) and the `R++(M=128)` floor everywhere (`baseLcm` and `D_n`): `393.13 / 462.26 / 542.22 / 632.03 / 730.32 / 839.37`**, beating Silver's `487.82` at `k = 17` and `561.98` at `k = 18` unconditionally, and keeping **`k = 19` (`D_18`, `p ≥ 331`)** at `95` primes (`p_max = 947 ≤ 1025`) and **`k = 18` (`D_17`, `p ≥ 257`)** at `84` primes (`p_max = 797`). At lower `k = 7..15` (`StagedCellsLow.lean`, `24,239` lines, multi-rank `k = 12..15`), `strict_PB_Dmax` reaches `35.07..395.78`, Track A `31.84 / 50.99 / 73.83 / 101.56 / 134.99 / 175.81 / 223.54 / 275.52 / 333.87`, and Track B `30.17 / 47.21 / 68.64 / 96.48 / 129.46 / 168.69 / 213.68 / 260.95 / 319.54`.

---

## 2. Validated & Landed Techniques (Summary)

### Search Pruning & Ordering (`tools/solver` + Lean)
- **Idea A (`LR_CAP=2`, `CapPrune.lean`):** greedy/weighted fractional capacity + O(1) child look-ahead (`7.4–7.9×` wall speedup, `10–150×` fewer nodes).
- **Idea L (`LR_LIFT_PRUNE=1`, `LiftPrune.lean`):** suffix witness intersections prune lift subtrees (`12–32×` faster lifts); `[2,3,3]` + L kills `k = 18` tight orbits directly at `p ≥ 307`.
- **Idea O (`LR_ORDERLY=4 LR_ORDERLY_LEAF=1`, `Orderly.lean`):** unit-orbit canonical key `(ρ, σ, U)` with `fix0` forced off (`5.5–7×` wall speedup; `O4` requires `split_depth ≥ 2`). Lean math core DONE; `FastSieve` DFS wiring pending.
- **Idea B + `C.2` + `W` (`TightOrbit*`, `TightOrbitLrc1.lean`, `WeightedShiftC2.lean`, `CompositeTightOrbit.lean`, `LR_WSHIFT=1`):**
  - Prime `K = 19`: `linPatterns_nineteen` handles `p ≥ 331`; `TightOrbitLrc1` replays `BitSet8` up to `p ≤ 1025`; Prop C.2 binary-lift `c2Cert` closes the tight orbit at `k = 19` down to `p = 61` (`j ≤ 2` for `107..317` except `139, 157` at `j = 3`; Lean `WeightedShiftC2` supports `useW = true` down to `p = 163`).
  - Composite `K`: `CompositeTightOrbit.lean` proves `hasLR_tightLift17_ge5000` (`∀ Q ≥ 5000`) for `k = 18` and minimal lift bounds for `k = 20, 21`.
- **R24/R25 Packing-Dual LP (`lp.rs`, `lpw.rs`, `lp_active.rs`, `LR_LPCUT`, `LR_LPWARM`, `LR_LPRCF`, `LR_LPACTIVE`):** sound rescaled f32 simplex prunes `100–350×` nodes (~2× CPU); **`LR_LPACTIVE=1`** keeps only lazy/binding rows (`~49–170` vs `~335–396` full) + `DualIncr`, winning **`2.55–2.64×`** in LP time at `k = 18, 19`.
- **R25 Branching (`lp_cuts.rs`, `LR_BRANCH=1..3` at `depth ≥ 3 || !orderly`):** `DualMrv` / `Cap2Strong` / `LpDualStrong` cut `cover_nodes` **`25–36%`**, though strong-branching costs CPU wall time (`8.58s → 10.77s` on `k = 13 p = 251`) — mainly attractive for deep GPU trees.
- **S7 `sbdd4` Weighted-Gain (`WeightedGain.lean`, `wgain.rs`, `LR_WGAIN=0..3`):** Silver's Lagrangian marginal gain + `O(1)` `(E)` deletions runs in `3.2–15.2 µs/node` (`~50×` cheaper than LP), cutting `k = 12 p = 199` nodes **`3.1×`** alone (`7.92M → 2.56M`) and **`9.4×`** stacked with `LR_LPACTIVE=1` (`7.92M → 841k`).

### Analytical Product Bounds (`LonelyRunner/Sieve/`)
- **`ZonotopeL4` + `ZonotopeAssembly` (`DualCap+V2` + `L₄`):** uniform HKZ replacement for the disproved `ρ = 4/5` approach (`k = 7..21`; `L₄` gain is `+0.00` for `k ≤ 14`).
- **`RelationRank` Tier A / Tier A+ / Tier B:** discrete-sum Riesz product + Schur-complement `H_{0,r}` + support-prefix PAV `γ(r,a)` + `gFull` + rank-4/5/6 exact classifications (`Tier B` reaches `465.32 / 553.38 / 650.06 / 755.59` for `k = 16..19`).
- **Silver Staged `PB → PD` (`Wave 1–4`, `k = 7..21`):** `WeightedRounding`, `StagedClosure`, `TorusRppClosure`, `FlagGeometry` (`6,310` lines, `ex1` 15-piece `qmax(t)`, `ex2`/`ex3`, `scaled_clearance_ge_quarter_margin_of_ge_15`, cell-coupled `log_prod_le_cell_{sharp,amgm}`), `GcdShiftGen` (`1,343` lines, `dmaxTable` + `rankPrefPowN` per-rank `min(sharp, amgm)` + `heavy_class_closed_Dmax_of_cell_table`), `BudgetTablesExt`/`Low` (`RppAllOK` `M = 128`), **`StagedCells`** (`29,597` lines, `18,378` jobs: `k = 16..21`: `4,930` cells, `298` `D_max` + `3,328` `checkPDWitnessCellSharp` witnesses, `44` `log_bound_of_cert_sub` thresholds, `10` `(4,7,126)` Schur theorems `schur_H_{15..20}_r4_{sum1,out}`, `18` extended `schur_H_*` certs), and **`StagedCellsLow`** (`24,239` lines, `18,382` jobs: `k = 7..15`: `9` baseline + `20` new/`26` total Schur `H` certs, `rieszDelta_{11,12}_ge`, `1,931` cells with multi-rank `k = 12..15`, `216` `D_max` + `1,592` PD witnesses, `46` prime thresholds).

### Floor Screening Notes (`R17–R25`)
- **Non-tight 2-adic ladders set the small-prime floor:** w/ `LR_WSHIFT=1`, `k = 19` clears sampled `p ≥ 211` at `ℓ = 16` (`289` tight-only at `[2,3,3]`, `361` EMPTY at `[2,2]`), while `p = 113, 127, 149` show rare 2-adic ladder survivors requiring `ℓ = 64` or `ℓ = 96` (`2^5·3`), and `k = 18 p = 113` needs `[2,2,2,2,2,3]` (`0` non-tight in shard `9/407`, all `1,768` covers). Full-tree sharded runs (`LR_SPLIT_DEPTH=4`) remain required to certify primes below ~200 (`scripts/screen_floor.py`).
- **S5 forced prime powers (`ForcedPrimePowers.lean`, `scripts/find_forced_divisors.py --mixed`):** `find_adversary` proved pure `q`-adic `LiftTree` (`2^5, 3^3, 5^2`, hence `2^7/2^8/2^9, 3^4/3^5`) cannot close at `n = 16..20` through `M = 256, 81, 125` due to `(q^{e-1}, r_1..r_{n-1})` blocking `100%` of grid witnesses, and `find_mixed_adversary` (`--mixed`) further proved mixed moduli (`2^5 @ M=96, 192`, `3^3 @ M=54, 108`, `5^2 @ M=150`) are **100% obstructed** across `n = 12..20` (`k = 13..21`). Compact `LiftTree`s (`ℓ₀ > 1`) cannot instantiate `D_16..D_20`.

---

## 3. Disproved Ideas & Dead Ends (DO NOT RETRY)

| Idea / Claim | Verdict | Exact Reason / Counterexample |
|---|---|---|
| **Freeze-6 18-point `ρ = 4/5` zonotope splice** (`ProductBoundRho` / `KannanCover`) | **DISPROVED** | Explicit orthogonal-basis counterexamples at `n = 12, s = 7..11` give `0.8275..0.9173 > 0.80`; full CVP fails at `s = 7` (`0.8090`). Superseded by `ZonotopeL4.lean`. |
| **Orderly + `fix0`** (Round 7) | **DISPROVED (unsound)** | Drops valid orbits when minimal copy lacks a unit coord mod `ℓ_fix` (`7/23/[2,2,2]`). Fixed by forcing `fix0` off. |
| **`p²` multiplicity (`C`)** (Rounds 3–16) | **DEAD for `k = 18..21`** | All sub-statements (`Kp`, `P*(2)`, composite-K tower, BS families, fiberwise shifts, coarse `IT`) disproved; flatness vacuous at `p ≤ 512`; direct `p²` search costs `~p^{16}`. |
| **Composite moduli `81, 125, 243, 289, 343` at `k = 16`** | **INFEASIBLE** | Genuine `q`-block survivors (`10^{11}..5·10^{14}`) at `ℓ = 16` require infeasible `×q` lifts. |
| **Composite-`K` Idea B at small `k = 18` primes & `steps=[5]`** | **DISPROVED / UNVIABLE** | `C(17, p)` fails at `p ∈ {19..61, 73, 79, 109}`; `steps=[5]` takes ~3.2 s/cover (`[2,3,3]+L` kills tight orbit at `p ≥ 307`). |
| **R25 `0-½` CG odd-set cuts (`LR_LPCUTS=1`) on CPU** | **NET SLOWER** | Sound (`+0.05..+0.22` at `k=11..13`), but only `+0.015..+0.047` at `k=18..19` at `3.5–4.6 ms/call` (`8.58s → 34.75s` on `k=13 p=251`). Keep `LR_LPCUTS=0`. |
| **Pure `q`-adic & mixed-modulus `LiftTree` for `2^5+, 3^3+, 5^2+` (`n = 12..20`)** | **OBSTRUCTED** | `find_adversary` & `find_mixed_adversary` (`--mixed`): `100%` of pure `q`-adic (`M = 256, 81, 125`) and mixed-modulus (`2^5 @ 96,192`; `3^3 @ 54,108`; `5^2 @ 150`) grid points are blocked at `n = 12..20` (`k = 13..21`). |
| **Partial-slope Lemma 4.3, mixed-radix C.2, two-prime tight pairing** | **DEAD / INFEASIBLE** | Explicit miss at `K = 19`; mixed-radix `p = 59` gives `91k` non-unit lifts; pairing costs `~8e16` nodes. |
| **SAT/CP-SAT, Bohr small heights, `k=18→19` slack coupling, memo/nogood caching, inclusion–exclusion** | **DEAD** | CP-SAT `2/117` in 600s vs `7.3s` DFS; non-tight orbits reach height `0.35p`; coupling gives `1.00×`; repeat rate `0.11%` at `n=8 p=151`; `2^{half}` blows up. |
| **LP per-prime certs, large-`p` flatness (`R`), uniform Track A, Beck–Everett short rels, Fourier global bound, Kneser/char sums/large sieve** | **DEAD / BARRIER** | Fractional `τ* ≈ K/2 < n`; `P₀ ~ H^n ≫ p_max`; non-tight near-tight real vectors persist to `p = 887`; Fourier worsens flag bound (`W·τ₁ ≈ 41`). |
| **Search micro-heuristics (`PRIV`, `IRR`, `TAU`, inc `c_v`, `O2`, `LR_RCF=2`, non-MRV roots)** | **NO / NEGATIVE GAIN** | `< 1%` node gain or slower wall time (`rcf2` slower than `rcf1`; greedy packing crash lost to `DualIncr`). |
| **`L₄` prefix booster at `k = 7..14`** | **ZERO GAIN** | `+0.00` over `DualCap+V2` (`r ≥ 6` dimension threshold + `M₄` penalty). |
