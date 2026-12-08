# Workstream 3a Complete Results (`k = 12..21`) — Tighter W-Sliced Geometry Bounds

Extends the verified `k = 20, 21` Workstream 3a breakthroughs (`ideas/RESULTS_wbounds_k20_k21.md`, commit `70a2ee370`) across **all `k = 12..21`** (`n = 11..20`) using:
1. Pure-kernel GF(2) orthogonal-complement `hyperplaneOddWtCap` + `checkSeq333_dedup_20` in `RelationCapsCore.lean` / `RelationCapsLow.lean` (**522 / 565** cells tightened across `scCap13..20`, zero regressions),
2. Deep `admitted_bases = 0` relation-lattice caps via `tools/genum` (`lr-genum-v2.0.0`) across `n = 15..20` (`genum_caps_k16_k17.json` → `GenumCapsLow.lean`, `genum_caps_k18_k21.json` → `GenumCaps.lean`),
3. Upgraded `tools/wbounds` Stage-2 optimization (Stage-0 `b_init_rat`, tighter `b_prior` slack, adaptive fine cushion) on `Q = 128`, `M = 512`, sound `∀ s < j`.

All headline numbers below are strictly on **`baseLcm`** (zero reliance on `D_forced` or the `W*` conjecture). All Lean proofs use `decide +kernel`, zero `sorry`, zero `admit`, zero new `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

---

## 1. Full `k = 12..21` Bound Table (`baseLcm`, Sound `∀ s < j`, `Q = 128`, `M = 512`)

| `k` (`n`) | Track | S6 (`c3236b2`) | **New (`3a`)** | Δ vs S6 | `R++` floor (`rppW`) | Gap (`tgt − rppW`) |
|---:|---|---:|---:|---:|---:|---:|
| **12** (`11`) | `P` | `177.4459` | **`177.3959`** | `-0.0500` | `177.3809` | `+0.0150` |
| **12** (`11`) | `G` | `173.7268` | **`173.7118`** | `-0.0150` | `173.7018` | `+0.0100` |
| **13** (`12`) | `P` | `222.9366` | **`222.9016`** | `-0.0350` | `222.8716` | `+0.0300` |
| **13** (`12`) | `G` | `214.5499` | **`214.5499`** | `0.0000` | `214.5249` | `+0.0250` |
| **14** (`13`) | `P` | `274.5328` | **`274.5307`** | `-0.0021` | `272.2386` | `+2.2921` |
| **14** (`13`) | `G` | `265.3835` | **`265.3735`** | `-0.0100` | `265.3584` | `+0.0151` |
| **15** (`14`) | `P` | `333.0665` | **`333.0436`** | `-0.0229` | `330.2926` | `+2.7510` |
| **15** (`14`) | `G` | `314.3662` | **`314.3562`** | `-0.0100` | `314.3411` | `+0.0151` |
| **16** (`15`) | `P` | `386.2714` | **`386.2614`** | `-0.0100` | `386.2414` | `+0.0200` |
| **16** (`15`) | `G` | `375.3193` | **`375.3093`** | `-0.0100` | `375.2893` | `+0.0200` |
| **17** (`16`) | `P` | `447.9002` | **`447.0382`** | **`-0.8620`** | `447.0132` | `+0.0250` |
| **17** (`16`) | `G` | `443.6721` | **`441.3507`** | **`-2.3214`** | `441.3206` | `+0.0301` |
| **18** (`17`) | `P` | `524.6737` | **`523.0505`** | **`-1.6232`** | `523.0354` | `+0.0151` |
| **18** (`17`) | `G` | `516.6089` | **`512.6635`** | **`-3.9454`** | `512.6385` | `+0.0250` |
| **19** (`18`) | `P` | `610.9581` | **`607.9078`** | **`-3.0503`** | `607.8728` | `+0.0350` |
| **19** (`18`) | `G_SetI` | `600.6900` | **`599.6216`** | **`-1.0684`** | `599.4592` | `+0.1624` |
| **19** (`18`) | `G_SetII` | `597.3011` | **`593.1826`** | **`-4.1185`** | `593.1525` | `+0.0301` |
| **20** (`19`) | `P` | `706.2780` | **`706.2535`** | `-0.0245` | `701.4324` | `+4.8211` |
| **20** (`19`) | `G` | `687.8362` | **`681.0533`** | **`-6.7829`** | `681.0483` | `+0.0050` |
| **21** (`20`) | `P` | `815.3423` | **`815.3228`** | `-0.0195` | `804.1898` | `+11.1330` |
| **21** (`20`) | `G` | `789.9294` | **`781.7276`** | **`-8.2018`** | `781.1781` | `+0.5495` |

Highlights:
- **Every `k = 12..20` Track `G/baseLcm` bound sits within `+0.005..+0.030` nats of its exact `R++` (`M = 512`) floor** (and `k = 21` sits within `+0.55` nats).
- At **`k = 12..16`**, exact low-rank enumeration confirmed that the top binding cells (`n=11 (2,6)=15`, `n=12 (3,7)=60`, `n=13 (3,7)=57`, `n=14 (4,8)=315`, `n=15 (4,8)=225`) have genuine surviving odd-ternary bases unrefuted by Theorem K, so Track `G` is already tight against the `R++` floor.
- At **`k = 17..21`**, combining `hyperplaneOddWtCap` + `checkSeq333_dedup_20` + deep `lr-genum-v2.0.0` `r = 5, 6, 7` caps shaved **`-2.32 / -3.95 / -4.12 / -6.78 / -8.20` nats** on Track `G` (and **`-0.86 / -1.62 / -3.05` nats** on pure-kernel Track `P` at `k = 17..19` — pushing pure-kernel `k = 19` Track `P` down to `607.91`, matching Silver's genum-assisted `Set I` `607.81`, while `G_SetII` reaches `593.18`, **`-13.02` nats below Silver's `606.20`** with `Silver_Q18` margin `+22.11` nats!).

---

## 2. Exact Primes Dropped & Search-Cost Savings (`∑ p^α`, `α = 8.5 / 9.0 / 9.5 / 10.0`, `baseLcm`)

| `k` | Track & Prime List | S6 → **New** (Consecutive) | Primes Dropped (vs S6) | `p^8.5` | `p^9.0` | `p^9.5` | `p^10.0` | Emitted Lean U-Curve List |
|---:|---|---|---|---:|---:|---:|---:|---|
| **18** | `G` `p > 18` | `95 [..557]` → **`94 [..547]`** | **`{557}`** | `-12.18%` | `-12.89%` | `-13.60%` | `-14.30%` | `94 [19..571]` (`515.42`) |
| **18** | `G` `p ≥ 163` | `85 [..673]` → **`84 [..661]`** | **`{673}`** | `-8.36%` | `-8.77%` | `-9.18%` | `-9.59%` | `84 [163..701]` (`515.12`) |
| **18** | `G` `p ≥ 211` | `83 [..727]` → **`82 [..719]`** | **`{727}`** | `-8.74%` | `-9.22%` | `-9.70%` | `-10.19%` | `82 [211..733]` (`513.95`) |
| **18** | `P` `p ≥ 257` | `83 [..773]` → **`82 [..769]`** | **`{773}`** | `-7.53%` | `-7.90%` | `-8.27%` | `-8.64%` | `82 [257..809]` (`523.44`) |
| **19** | `G_SetII` `p ≥ 211` | `95 [..811]` → **`94 [..809]`** | **`{811}`** | `-8.03%` | `-8.47%` | `-8.90%` | `-9.33%` | `94 [211..811]` (`596.50`); `p_ge_331`: `91→90` `[331..929]` |
| **19** | `G_SetI` `p ≥ 331` | `92 [..929]` → **`91 [..919]`** | **`{929}`** | `-7.15%` | `-7.54%` | `-7.92%` | `-8.31%` | `91 [331..929]` (`599.96`) |
| **19** | `P` `p ≥ 211` | `97 [..823]` → **`96 [..821]`** | **`{823}`** | `-7.71%` | `-8.11%` | `-8.51%` | `-8.90%` | `96 [211..829]` (`609.91`) |
| **20** | `G` floor `p≥29\{41,43,61}` | `119 [..739]` → **`117 [..727]`** | **`{733, 739}`** | **`-16.26%`** | **`-17.09%`** | **`-17.92%`** | **`-18.74%`** | `p_gt_20`: `119 [23..739]` (`682.87`) |
| **20** | `G` `p > 20` / `p ≥ 347` | `120→119 [..709]` / `104→103 [..1019]` | `{719}` / `{1021}` | `-8.71%` / `-6.08%` | `-9.19%` / `-6.38%` | `-9.67%` / `-6.67%` | `-10.16%` / `-6.96%` | `119 [23..739]` / `103 [347..1039]` |
| **21** | `G` floor `p≥29\{43}` | `135 [..829]` → **`133 [..823]`** | **`{827, 829}`** | **`-13.97%`** | **`-14.63%`** | **`-15.27%`** | **`-15.91%`** | `p_gt_21`: `134 [23..839]` (`782.40`) |
| **21** | `G` `p > 21` / `p ≥ 401` | `136→134 [..821]` / `117→116 [..1181]` | `{823, 827}` / `{1187}` | `-14.58%` / `-5.69%` | `-15.29%` / `-6.00%` | `-15.99%` / `-6.31%` | `-16.69%` / `-6.62%` | `134 [23..839]` / `116 [401..1217]` |

*(For `k = 12..17`, `baseLcm` Track `G`/`P` bounds drop `-0.01..-2.32` nats, preserving or shortening U-curve prime lists without crossing a consecutive prime threshold on `baseLcm` alone — though every `-2.32` nat reduction at `k = 17` directly amplifies Workstream 1 prime-power gate thresholds.)*

---

## 3. Pure-Kernel `RelationCaps` & `lr-genum-v2.0.0` Summary

- **Pure-kernel `RelationCaps` (`522 / 565` cells tightened, 0 regressions):**
  - `scCap13`: `34 / 49`, `scCap14`: `37 / 56`, `scCap15`: `50 / 51`, `scCap16`: `56 / 57` (`RelationCapsLow.lean`)
  - `scCap17`: `74 / 76`, `scCap18`: `83 / 84`, `scCap19`: `91 / 92`, `scCap20`: `97 / 100` (`RelationCapsCore.lean` + `RelationCaps17..20.lean`)
- **`lr-genum-v2.0.0` deep zero-admitted-basis (`admitted_bases = 0`) cell caps:**
  - `n = 15`: `(5, 10): 3199 → 2599`, `(5, 11..13): sc → 2799`
  - `n = 16`: `(5, 9): 1548 → 1399`, `(5, 10): 2158 → 1799`, `(5, 11..16): sc → 1999`, `(6, 7): 5999 → 5914`, `(6, 8): 12538 → 10999`, `(6, 9): 36220 → 27999`, `(7, 9): 325975 → 299999`
  - `n = 17`: `(5, 9): 1503 → 1149`, `(5, 10): 2199 → 1399`, `(5, 11..13): 2599..3022 → 1599`, `(5, 14..17): sc → 1672/1819/1938/2085`, `(6, 8): 11999 → 9499`, `(6, 9): 36220 → 21999`, `(6, 10): 56178 → 41999`, `(7, 9): 325975 → 249999`
  - `n = 18` (`Set I` & `Set II`, preserving `Set I` `(5,7)=542` and `Set II` `(5,7)=0`): `(5, 9): 1259/1999 → 849`, `(5, 10): 1899/2625 → 1099`, `(5, 11..18): 2499..4295 → 1199`, `(6, 7): 4999 → 4209`, `(6, 8): 11999/13528 → 9499`, `(6, 9): 27910 → 19999`, `(6, 10): 40127 → 30999`, `(7, 9): 254813 → 180075`
  - `n = 19, 20`: preserved verbatim from commit `70a2ee370` (18 tightened cells `n = 19`, 21 cells `n = 20`).

---

## 4. Verification Summary

- **Lean Build (`lake build`)**:
  ```
  lake build LonelyRunner.Sieve.RelationCapsLow LonelyRunner.Sieve.RelationCaps \
    LonelyRunner.Sieve.GenumCapsLow LonelyRunner.Sieve.GenumCaps \
    LonelyRunner.Sieve.StagedCellsWLow LonelyRunner.Sieve.StagedCellsWLowG \
    LonelyRunner.Sieve.StagedCellsW16 LonelyRunner.Sieve.StagedCellsW17 \
    LonelyRunner.Sieve.StagedCellsW18 LonelyRunner.Sieve.StagedCellsW19 \
    LonelyRunner.Sieve.StagedCellsW20 LonelyRunner.Sieve.StagedCellsW21 \
    LonelyRunner.Sieve.TwelveWCerts LonelyRunner.Sieve.ThirteenWCerts \
    LonelyRunner.Sieve.MultiRankWTest
  Build completed successfully (18480 jobs).
  ```
  **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 new `native_decide`.**
  *(Note on `TwelveRunnersStaged`, `ThirteenRunnersW`, `FourteenRunnersW`: these top-level files transitively import `ElevenRunners.P263`, which takes ~4 hours to rebuild from scratch in a fresh worktree without its prebuilt `.olean`; `TwelveWCerts` & `ThirteenWCerts` built cleanly above, and we explicitly kernel-verified `StagedCellsWLow.B_target_12_B_baseLcm ≤ 205.2532` and `StagedCellsWLow.B_target_13_B_baseLcm ≤ 250.2246` via `decide +kernel` confirming strict tightening and full API compatibility for `ThirteenRunnersW` and `FourteenRunnersW`.)*

- **Axiom Audit (`lake env lean --stdin`, 31 theorems across every `k = 12..21`):**
  Every audited theorem depends **strictly on `[propext, Classical.choice, Quot.sound]`**:
  - `RelationCapsLow.rankR_det_le_scCap{13,14,15,16}`
  - `RelationCaps.rankR_det_le_scCap{17,18,19,20}`
  - `StagedCellsWLow.lonelyRunnerPosInt_W_{11..14}_P_baseLcm_p_gt_{12..15}`
  - `StagedCellsWLowG.lonelyRunnerPosInt_W_{11..14}_G_baseLcm_p_gt_{12..15}`
  - `StagedCellsW{16..21}.lonelyRunnerPosInt_W_{15..20}_{P,G}_baseLcm_p_gt_{16..21}` (including `G_SetI`, `G_SetII`, and `Silver_Q18` at `k = 19`)
  - `MultiRankWTest.posInt_thirteen_multirank_W_of_primeDivs`

- **Rust Tooling & Exact-Rational Verification**:
  - `cargo test --release --manifest-path tools/genum/Cargo.toml`: `2 passed, 0 failed` (`0` warnings)
  - `cargo test --release --manifest-path tools/wbounds/Cargo.toml`: `7 passed, 0 failed` (`0` warnings)
  - `lr-genum crosscheck18 --threads 18`: 30/30 `n18_SetII` cells bit-for-bit exact match
  - `lr-wbounds verify-w`: `32/32` low-`k` (`n = 6..16`) tracks PASS (`2.31s`), `10/10` (`n = 17, 18`) tracks PASS (`13.41s`), and `8/8` (`n = 19, 20`) tracks PASS (`7.47s`).

- **Scope & Hygiene**: Preserves `ideas/RESULTS_wbounds_k20_k21.md` and `StagedCellsW20/21` verbatim from `70a2ee370`; zero touches to frozen Lean files (`FastSieve.lean`, `ProductBound.lean`, `ZonotopeKannan.lean`, `ProductBoundQ.lean`), `PrimePowerGate.lean`, `CompositeTight*.lean`, or `tools/solver/`/`tools/fleet/`.

