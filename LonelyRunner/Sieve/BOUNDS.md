# Bounds, Prime Sets & Verification Summary (`k = 7..21`)

**Updated:** 2026-12-12 *(Campaign D `StagedCellsW17Quartic{12..21}` `07259c9` + Campaign C `ded5d4b` deployed + `fb3e42c` Band-2 cherries `k=17 p=67`, `k=18 p=71`, `k=19 p=71,73`, `k=21 p=37` closed)*  
**Active Stack:** Pure-kernel Lean `v4.37.0-rc1` (`QuarticColoopBridge` `Mix(.50, 1/4)` + `ColoopLambdaShift` + `Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-coupled `th2` + `Voronoi2DPooling` + `RelationCapsSpecConeV3` + `GenumCapsW15R6` / `GenumCapsW16HighR6`; `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). **Track `G` ONLY for `k ≥ 13`** (`k ≤ 12` uses zero-`GenumCaps` Track `P`).  
**Indexing:** Lean `LonelyRunnerConjecture k` = `k` total runners = `n + 1` moving (`n = k - 1`).  
**Threshold:** `ln(baseLcm n) + Δ_PP + Δ_cherry + ∑_{p ∈ floor} ln p ≥ log B(n)` — equivalently `∑_{p ∈ floor} ln p ≥ Eff. Floor Target`, strictly separating analytic `log B` from `+PP` (`qᵉ` gates) and `+Cherry` (low primes).  
**Related:** [`HANDOFF.md`](HANDOFF.md) · [`tools/fleet/BENCHMARK.md`](../../tools/fleet/BENCHMARK.md) · [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](../../ideas/CHERRY_AND_PP_MATRIX_k12_k21.md)

Build targeted Lean modules only (never `lake build LonelyRunner`):

```bash
lake build LonelyRunner.Sieve.StagedCellsW17Quartic18 LonelyRunner.Sieve.StagedCellsW17Quartic19
./tools/solver/target/release/lr-solver bench all
```

---

## 1. Master Bounds & Budget Table (`k = 7..21`)

Analytic `log B` (`B_target`, Stage-2 CLOSED, `∀ s < j`, zero `hcoloop`) is tracked strictly separately from `+PP` and `+Cherry` bonus nats.

| `k` (`n`) | `H₀` | `log B` (Analytic, `W17Quartic`) | `Δ` vs W15/W16 | `ln(baseLcm)` | `+PP Nats` (`qᵉ` Gates) | `+Cherry Nats` (Closed Low Primes) | **Eff. Floor Target** | Status & Active Frontier |
|---:|---:|---:|---:|---:|---|---|---:|---|
| ≤ 6 | — | — | — | — | — | — | — | **proved** (`SmallCases` / `SixRunners`) |
| **7** (`6`) | 101 | **33.37** | — | `6.04` *(420)* | — | — | **27.33** | **proved** (`SevenRunners`) |
| **8** (`7`) | 157 | **52.00** | — | `6.73` *(840)* | — | — | **45.27** | **proved** (`EightRunners`) |
| **9** (`8`) | 228 | **75.15** | — | `7.83` *(2,520)* | — | — | **67.32** | **proved** (`NineRunners`) |
| **10** (`9`) | 316 | **103.37** | — | `7.83` *(2,520)* | — | — | **95.53** | **proved** (`TenRunners`) |
| **11** (`10`) | 416 | **137.51** | — | `10.23` *(27,720)* | — | — | **127.28** | **proved** (`ElevenRunners`) |
| **12** (`11`) | 530 | **168.98** (`P`) | **`-6.79`** | `10.23` *(27,720)* | **+5.69** (`121, 243`) | — *(in `B47` floor)* | **153.06** | **proved** (`TwelveRunnersStaged`) + `StagedCellsW17Quartic12` + v2 bundle |
| **13** (`12`) | 659 | **208.24** (`G`) | **`-7.11`** | `12.79` *(360k)* | **+5.86** (`169, 243`) | **+60.33** (`14p`) | **129.25** | **proved** (`ThirteenRunnersW`) + `StagedCellsW17Quartic13` + ROI `12.3s` 3-PC |
| **14** (`13`) | 802 | **254.61** (`G`) | **`-7.95`** | `12.79` *(360k)* | — *(top beats PP)* | **+13.76** (`19,23,41,53`) | **228.05** | **uncond. MR + bundle** (`StagedCellsW17Quartic14`; drops `[137, 401]`) |
| **15** (`14`) | 961 | **302.00** (`G`) | **`-9.31`** | `12.79` *(360k)* | **+3.89** (`343`) | **+49.44** (`11p`) | **235.87** | **uncond. MR + bundle** (`StagedCellsW17Quartic15`; drops `[467, 487]`) |
| **16** (`15`) | 1133 | **352.06** (`G`) | **`-15.59`** | `13.49` *(721k)* | — *(hybrid beats PP)* | **+9.94** (`23,29,31`) | **328.64** | **uncond. MR + bundle** (`StagedCellsW17Quartic16`; drops `4p`, `-29.8%` bundle) |
| **17** (`16`) | 1320 | **416.45** (`G`) | **`-16.79`** | `16.32` *(12.25M)* | **+6.30** (`289, 512`) | **+11.01** (`29,31,67`; `+7.93` GO `47,59`) | **382.82** | **v2 bundle + Lean** (`SeventeenRunnersW` + `StagedCellsW17Quartic17`, `-4p`; **`~2.1h`** hyb / `~7.2h` safe 3-PC) |
| **18** (`17`) | 1522 | **475.44** (`G`) | **`-21.32`** | `16.32` *(12.25M)* | **+24.59** (`243,289,343,512,529,625`) | **+11.06** (`29,31,71`; `+8.17` queued `53,67`) | **423.47** *(`415.29` w/ `53,67`)* | **ready** (`StagedCellsW17Quartic18`, `-3p..-4p`; **`~21.1h`** hyb / `~2.6d` safe 3-PC) |
| **19** (`18`) | 1739 | **549.46** (`G`) | **`-23.05`** | `19.27` *(232.8M)* | **+12.92** (`125,243,361,512`) | **+15.60** (`31,37,71,73`; `+8.17` queued `53,67`) | **501.68** *(`493.50` w/ `53,67`)* | **ready** (`StagedCellsW17Quartic19`, `-3p..-4p`; **`~9.0d`** hyb / `~24.2d` safe 3-PC) |
| **20** (`19`) | 1971 | **623.36** (`G`) | **`-35.07`** | `19.27` *(232.8M)* | **+24.70** (`243,343,361,512,529,625`) | **+3.61** (`37`; `+12.74` queued `59,73,79`) | **575.79** *(`563.05` w/ `59,73,79`)* | **open frontier** (`StagedCellsW17Quartic20`, `-5p..-6p`; **`~4.8 mo`** hyb / `~1.17y` safe 3-PC) |
| **21** (`20`) | 2217 | **712.62** (`G`) | **`-39.01`** | `19.27` *(232.8M)* | **+29.59** (`343,512,529,625,729,841`) | **+7.32** (`37,41`; `+3.43` queued `31`) | **656.44** *(`653.01` w/ `31`)* | **open frontier** (`StagedCellsW17Quartic21`, `-5p..-6p`; **`~3.3y`** hyb / `~8.7y` safe 3-PC) |

*Deltas are strictly against Campaign A `StagedCellsW15Sharp{12..21}` (`175.77 / 215.35 / 262.56 / 311.31 / 367.65 / 433.25 / 496.76 / 572.51 / 658.43 / 751.63`). Full Campaign D reports: [`RESULTS_d4_backport_k12_17.md`](../../ideas/RESULTS_d4_backport_k12_17.md), [`RESULTS_d4_cert_k18_19.md`](../../ideas/RESULTS_d4_cert_k18_19.md), [`RESULTS_d4_cert_k20_21.md`](../../ideas/RESULTS_d4_cert_k20_21.md).*

---

## 2. Certified `StagedCellsW17Quartic` Analytic Frontier & `baseLcm` Prime Sets (`k = 12..21`)

All `pick-primes` figures below use `lr-wbounds pick-primes` on `D = baseLcm` with **zero `+PP`/`+Cherry` bonus nats** (`verify_log_bound_cert_sub: PASS`).

| `k` (`n`) | Track | Lean Module | `B_scen` | `B_target` | Exact `B_target` (`ℚ`) | Binding Cell | `p_gt_k` Consec / DP (`#p, p_max`) | Safe Floor Consec / DP (`#p, p_max`) |
|---:|:---:|---|---:|---:|---|:---:|---|---|
| **12** (`11`) | `P` | `StagedCellsW17Quartic12` | `168.8625` | **`168.9807`** | `1689807/10000` | `(2, 4)` | `37p, 181` / `37p, 191` (`-1p`) | `B137`: `30p, 293` / `30p, 311` (`-1p`) |
| **13** (`12`) | `G` | `StagedCellsW17Quartic13` | `207.7329` | **`208.2371`** | `2082371/10000` | `(3, 5)` | `44p, 229` / `43p, 233` (`-1p`) | `B157`: `36p, 359` / `36p, 373` (`-1p`) |
| **14** (`13`) | `G` | `StagedCellsW17Quartic14` | `254.0156` | **`254.6063`** | `2546063/10000` | `(3, 5)` | `52p, 271` / `52p, 293` (`-1p`) | `B191`: `43p, 439` / `43p, 461` (`-1p`) |
| **15** (`14`) | `G` | `StagedCellsW17Quartic15` | `301.4516` | **`302.0014`** | `1510007/5000` | `(4, 6)` | `60p, 317` / `60p, 359` (`-1p`) | `B211`: `50p, 503` / `50p, 523` (`-1p`) |
| **16** (`15`) | `G` | `StagedCellsW17Quartic16` | `352.0364` | **`352.0622`** | `1760311/5000` | `(4, 8)` | `69p, 379` / `68p, 397` (`-3p`) | `p≥191`: `59p, 547` / `58p, 557` (`-3p`) |
| **17** (`16`) | `G` | `StagedCellsW17Quartic17` | `416.4206` | **`416.4505`** | `832901/2000` | `(4, 6)` | `79p, 443` / `78p, 491` (`-3p`) | `p≥211`: `68p, 619` / `67p, 643` (`-3p`) |
| **18** (`17`) | `G` | `StagedCellsW17Quartic18` | `475.4125` | **`475.4364`** | `1188591/2500` | `(6, 8)` | `88p, 499` / `88p, 521` (`-3p`) | `p≥211`: `77p, 677` / `76p, 701` (`-4p`) |
| **19** (`18`) | `G` | `StagedCellsW17Quartic19` | `549.4409` | **`549.4647`** | `5494647/10000` | `(6, 10)` | `99p, 587` / `98p, 607` (`-4p`) | `p≥211`: `87p, 751` / `87p, 757` (`-4p`) |
| **20** (`19`) | `G` | `StagedCellsW17Quartic20` | `623.3526` | **`623.3626`** | `3116813/5000` | `(7, 9)` | `110p, 647` / `110p, 677` (`-5p`) | `p≥211`: `99p, 829` / `98p, 859` (`-5p`) |
| **21** (`20`) | `G` | `StagedCellsW17Quartic21` | `712.6069` | **`712.6169`** | `7126169/10000` | `(6, 10)` | `124p, 743` / `123p, 773` (`-6p`) | `p≥211`: `112p, 929` / `111p, 941` (`-6p`) |

**Live proved Lean prime lists (`k = 7..13`):**
- `k = 7` (`SevenRunners`, `8p [41..73]`), `k = 8` (`EightRunners`, `12p [47..149]`), `k = 9` (`NineRunners`, `18p [53..181]`), `k = 10` (`TenRunners`, `23p [19, 137..257]`), `k = 11` (`ElevenRunners`, `32p [31, 43, 53, 97..263]`), `k = 12` (`TwelveRunnersStaged`, `35p [47..241] \ {53,59,61,73}`, `4.59s`), `k = 13` (`ThirteenRunnersW`, `38p [167..389] \ {173}`, `47.49s`).

---

## 3. Prime-Power Gates & Closed / Unlocked High-`k` Cherries

- **Prime-Power Gates (`PrimePowerGate.lean` + `PrimePowerGateHigh.lean`, strictly `[propext, Classical.choice, Quot.sound]`):** Unobstructed high prime powers (`2^8 = 256`, `2^9 = 512`, `3^5 = 243` across `k = 12..21`; `5^4 = 625`, `23^2 = 529` on composite `k = 18, 20, 21`; `3^6 = 729`, `29^2 = 841` on `k = 21`) deliver `+12.92` (`k = 19`) to `+29.59` (`k = 21`) nats over `baseLcm`. `12` audited `proof_bundles/pp_gates/` bundles (`k12..17`) pass `repro/verify_bundle.py` + `--ref-cpu` bit-exact `l1_hash`.
- **Closed & Unlocked High-`k` Band-2 Cherries (`fb3e42c` coupled-`WShift` `lr_tree_pure`, `0` bad survivors across `48/48` candidates):**
  - `k = 17`: `{29, 31}` (`+6.80`) + **`p = 67` CLOSED `TIGHT` locally** (`105.05s @ 2T` / `~6.6s` 3-PC, `7,215` L1, `l1_hash = c3598be8…`, `+4.205` → **`+11.01` nats closed**); `{47, 59}` (`+7.93`) unlocked GO.
  - `k = 18`: `{29, 31}` (`+6.80`) + **`p = 71` CLOSED `TIGHT`** (`64/64`, `77.7s` 1n / `~1.7m` 3-PC, `12,801` L1, `+4.263` → **`+11.06` nats closed**); `{53 (~1.3m), 67 (~10–25m)}` (`+8.17`) queued on idle 3-PC CPU.
  - `k = 19`: `{31, 37}` (`+7.04`) + **`p = 73` CLOSED `TIGHT`** (`128/128`, `8.36h` 1n / `~2.8h` 3-PC, `20,755` L1, `+4.290`) + **`p = 71` CLOSED `TIGHT`** (`512/512`, `4.23h` 1n / **`1.40h` 3-PC**, `15,839` L1, `+4.263` → **`+15.60` nats closed**); `{53 (~2.5h, running), 67 (~5.5–11h)}` (`+8.17`) GO + `p = 89` (`+4.49`) HOLD; exact Band-2/Band-3 boundary pinned at **`p = 103 → 107`**.
  - `k = 20`: `{37}` (`+3.61` closed); `{59 (~0.3–2h), 73 (~3–10h), 79 (~6–14h)}` (`+12.74`) queued on idle 3-PC CPU.
  - `k = 21`: `{41}` (`+3.71`) + **`p = 37` CLOSED `TIGHT`** (`256/256`, `2.18h` 1n / `~44m` 3-PC, `493,456` L1, `+3.611` → **`+7.32` nats closed**); `{31}` (`+3.43`) queued + `p = 79` (`+4.37`, `~15–40h` directly at `q0 = 2311`) HOLD.
- Full per-cell justification & ROI matrix: [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](../../ideas/CHERRY_AND_PP_MATRIX_k12_k21.md) & [`ideas/RESULTS_cherry_reprobe_k17_21.md`](../../ideas/RESULTS_cherry_reprobe_k17_21.md).

---

## 4. End-to-End Verification & Proof Bundles (`k = 7..21`)

| `k` | Solver / Cluster Verification | Lean Module(s) | Bundle / Status |
|---:|---|---|---|
| **7–11** | `lr-solver` `0.02s–57.6s` | `SevenRunners`..`ElevenRunners` | **Lean-proved** (CoverChecker / FastSieve) |
| **12** | `k12_g_v2`: `3.8s` 1n (`33p`); `W17` reuse drops `[251]` (`3.1s` 1n) | `TwelveRunnersStaged` + `StagedCellsW17Quartic12` | [`proof_bundles/k12`](../../proof_bundles/k12) (**audited v2**) |
| **13** | `k13_roi`: **`12.25s`** 3-PC (`p_max=311`); `W17` reuse drops `[389]` | `ThirteenRunnersW` + `StagedCellsW17Quartic13` | [`proof_bundles/k13`](../../proof_bundles/k13) (**audited v2**) |
| **14** | `k14_roi`: **`82.7s`** 3-PC (`p_max=389`); `W17` reuse drops `[137, 401]` | `FourteenRunnersW` + `StagedCellsW17Quartic14` | [`proof_bundles/k14`](../../proof_bundles/k14) (**audited v2**) |
| **15** | `k15_roi`: **`4.94m`** 3-PC (`p_max=463`); `W17` reuse drops `[467, 487]` | `FifteenRunnersW` + `StagedCellsW17Quartic15` | [`proof_bundles/k15`](../../proof_bundles/k15) (**audited v2**) |
| **16** | `k16_g_v2`: `2.31h` 2-PC; `W17` reuse drops `4p` (`-29.8%` / `-1.35h` 1n) | `SixteenRunnersW` + `StagedCellsW17Quartic16` | [`proof_bundles/k16`](../../proof_bundles/k16) (**audited v2**) |
| **17** | `k17_g_v2 + pp289`: `3,537/3,537` (`0` bad surv); `W17` reuse drops `4p` (`-26.4%` w/ `289`) | `SeventeenRunnersW` + `StagedCellsW17Quartic17` | [`proof_bundles/k17`](../../proof_bundles/k17) (**audited v2, NO GAP**) |
| **18–21** | Deployed `ded5d4b` `lr-solver` + `lr_hybrid` + `fb3e42c` `lr_tree_pure` | `StagedCellsW17Quartic{18..21}`, `PrimePowerGateHigh`, `ConcreteQCertsK*` | **Ready** — see [`tools/fleet/BENCHMARK.md`](../../tools/fleet/BENCHMARK.md) for 3-PC ETAs |
