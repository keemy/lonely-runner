# Bounds, Prime Sets & Verification Summary (`k = 7..21`)

**Updated:** 2026-12-18 *(End-to-End `k ≤ 18` Proved in Lean 4 `EighteenRunnersN2` + `proof_bundles/k18/` + Wave N2 `StagedCellsN2Delta{18..21}` **`466.50 / 532.90 (+D_512) / 611.50 / 705.25`** + `SpecConeV5R6Hi`, `SpecConeV5R6K19`, `SpecConeV5R6K20`, `SpecConeV5R6K21`, `GenumCapsN2_K19_529`, `GenumCapsN2_K19_532`, `GenumCapsN2_K20_611`, `GenumCapsN2_K21_702`, `RelationCapsFifthRow`, `DyadicDoublingTwoStep` + Pure-Rust `tools/n2synth/` (`RppSubCache` fix + failure-memo + `u128` `gp` widening + `--d512`) + `lr_hybrid` 13 Stacked Algo+CUDA Waves (`9559b6a`, saturated optimum deployed on all 5 GPU PCs) + `lr-solver` `S1` (`1.448×` `k = 20 nw12`, `d449c94`) + `k = 19` Live on 5-PC Fleet)*  
**Active Stack:** Lean `v4.37.0-rc1`:
- **Pure-kernel baseline (`k = 12..21`, `StagedCellsW17Sound{12..21}`):** `QuarticFlagDispatchExt` / `QuarticIgnitionBridge` + `Mix(.50, 1/4)` + 30-tangent support-capped `Coloop λ-Shift R++` (always checking `s = 0`) + `L5b` Coloop-Complement + `L5a` `W`-Complement + `Lagrange-(C, E')` + `rhoT3w` + `PddLadder` + `HKZ-3`/`Voronoi2DPooling` + `SpecConeSound` + `oddHadamardCap` (`r_hi = 8..14`) + `GenumCapsDeg2Low` / `GenumCapsW15R6` / `GenumCapsW16HighR6` (**ZERO `hcell`, ZERO `hcone`, ZERO `sorry`, ZERO `native_decide`**, strictly `[propext, Classical.choice, Quot.sound]`).
- **Wave N2 frontier (`k = 18..21`, `StagedCellsN2Delta{18..21}`):** Adds pure-kernel `QuarticN2Kernel` (submodular flat shift, HKZ-3 anisotropic Babai, Stage-2 tail cascade, `subsetDmaxTableN2`) + `QuarticStage0Boost` + `RelationCapsSpecConeV5` + `GenumCapsN2` (18/18 verified cells) + pure-kernel `QuarticCertCodec` (`QCert1` base-64 streaming decoder/checker soundness, strictly `[propext, Classical.choice, Quot.sound]`), with compact `include_str` `.cert` blobs (`CertData{18..21}/*.cert`) dispatched via `native_decide` (`Lean.ofReduceBool`; **ZERO `hcell`, ZERO `hcone`, ZERO `sorry`**).
- **Track `G` ONLY for `k ≥ 13`** (`k ≤ 12` uses zero-`GenumCaps` Track `P`).  
**Indexing:** Lean `LonelyRunnerConjecture k` = `k` total runners = `n + 1` moving (`n = k - 1`).  
**Threshold:** `ln(baseLcm n) + Δ_PP + Δ_cherry + ∑_{p ∈ floor} ln p ≥ log B(n)` — equivalently `∑_{p ∈ floor} ln p ≥ Eff. Floor Target`, strictly separating analytic `log B` from `+PP` (`qᵉ` gates) and `+Cherry` (closed low primes).  
**Related:** [`HANDOFF.md`](HANDOFF.md) · [`tools/fleet/BENCHMARK.md`](../../tools/fleet/BENCHMARK.md) · [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](../../ideas/CHERRY_AND_PP_MATRIX_k12_k21.md)

Build targeted Lean modules only (never `lake build LonelyRunner`):

```bash
lake build LonelyRunner.StandardW17 LonelyRunner.FrontierW17Template
lake build LonelyRunner.Sieve.StagedCellsN2Delta18 LonelyRunner.Sieve.StagedCellsN2Delta19 \
  LonelyRunner.Sieve.StagedCellsN2Delta20 LonelyRunner.Sieve.StagedCellsN2Delta21
lake build LonelyRunner.Sieve.StagedCellsW17Sound18 LonelyRunner.Sieve.StagedCellsW17Sound19
./tools/solver/target/release/lr-solver bench all
```

---

## 1. Master Bounds & Budget Table (`k = 7..21`)

Analytic `log B` (`B_target`, Stage-2 CLOSED, `∀ s ≤ min(j - 1, n - a)`, zero `hcell`, zero `hcone`; `k = 12..17` pure-kernel `StagedCellsW17Sound{12..17}`, `k = 18..21` Wave N2 `StagedCellsN2Delta{18..21}` with pure-kernel `W17Sound` baseline noted in §2) is tracked strictly separately from `+PP` and `+Cherry` bonus nats.

| `k` (`n`) | `H₀` | `log B` (Active Best) | `Δ` vs W15Sharp | `ln(baseLcm)` | `+PP Nats` (`qᵉ` Gates) | `+Cherry Nats` (Live Closed Low Primes) | **Eff. Floor Target** | Status & Active Frontier (`41e198c` F2 5-PC / 3-PC ref) |
|---:|---:|---:|---:|---:|---|---|---:|---|
| ≤ 6 | — | — | — | — | — | — | — | **proved** (`SmallCases` / `SixRunners`) |
| **7** (`6`) | 101 | **33.37** | — | `6.04` *(420)* | — | — | **27.33** | **proved** (`SevenRunners`) |
| **8** (`7`) | 157 | **52.00** | — | `6.73` *(840)* | — | — | **45.27** | **proved** (`EightRunners`) |
| **9** (`8`) | 228 | **75.15** | — | `7.83` *(2,520)* | — | — | **67.32** | **proved** (`NineRunners`) |
| **10** (`9`) | 316 | **103.37** | — | `7.83` *(2,520)* | — | — | **95.53** | **proved** (`TenRunners`) |
| **11** (`10`) | 416 | **137.51** | — | `10.23` *(27,720)* | — | — | **127.28** | **proved** (`ElevenRunners`) |
| **12** (`11`) | 530 | **166.28** (`P`) | **`-9.49`** | `10.23` *(27,720)* | **+5.69** (`121, 243`) | — *(in `B47` floor)* | **150.36** | **standardized** (`StandardW17` / `TwelveRunnersW17`, full-stack `d682678`, `RustTrustV2`) |
| **13** (`12`) | 659 | **205.42** (`G`) | **`-9.93`** | `12.79` *(360k)* | **+5.86** (`169, 243`) | **+60.33** (`14p`) | **126.44** | **standardized** (`StandardW17` / `ThirteenRunnersW17`, full-stack `d682678`, `RustTrustV2`) |
| **14** (`13`) | 802 | **251.62** (`G`) | **`-10.94`** | `12.79` *(360k)* | — *(top beats PP)* | **+13.76** (`19,23,41,53`) | **225.07** | **standardized** (`StandardW17` / `FourteenRunnersW17`, full-stack `d682678`, `RustTrustV2`) |
| **15** (`14`) | 961 | **301.68** (`G`) | **`-9.63`** | `12.79` *(360k)* | **+3.89** (`343`) | **+49.44** (`11p`) | **235.56** | **standardized** (`StandardW17` / `FifteenRunnersW17`, full-stack `d682678`, `RustTrustV2`) |
| **16** (`15`) | 1133 | **356.83** (`G`) | **`-10.82`** | `13.49` *(721k)* | — *(hybrid beats PP)* | **+9.94** (`23,29,31`) | **333.40** | **standardized** (`StandardW17` / `SixteenRunnersW17`, full-stack `d682678`, `RustTrustV2`) |
| **17** (`16`) | 1320 | **421.02** (`G`) | **`-12.23`** | `16.32` *(12.25M)* | **+6.30** (`289, 512`) | **+18.93** (`29,31,47,59,67`) | **379.47** | **standardized** (`StandardW17` / `SeventeenRunnersW17`, full-stack `490eebc`; **`~40m`** 5-PC / `~1.2h` 3-PC hyb) |
| **18** (`17`) | 1522 | **466.50** (`N2`) | **`-30.26`** *(`-16.80` vs W17)* | `16.32` *(12.25M)* | **+3.14** (`23` via `529 = 23²`, **closed**) | **+19.24** (`29,31,53,67,71`, **closed**) | **427.80** | **PROVED end-to-end** (`EighteenRunnersN2.lean`, `proof_bundles/k18/`, `76p + 529 = 23²`, `2,650` sh, `0` surv, `NO GAP`) |
| **19** (`18`) | 1739 | **532.90** (`N2`) | **`-39.61`** *(`-27.88` vs W17)* | `19.27` *(232.8M)* / `22.73` *(`D_512`)* | **+3.47** (`512 = 2⁹`, **closed**) / pure opt. | **+19.57** (`31,37,53,71,73`, **closed**) | **490.59** *(`D_512`)* / `494.06` *(pure)* | **ACTIVE on 5-PC fleet** (`StagedCellsN2Delta19_532_d512` → `532.90` w/ `D = 7.45B`, `GenumCapsN2_K19_529` + `SpecConeV5R6K19`, **`89p`, `p_max = 659`, retires `661` via closed `512 = 2⁹`**; pure `StagedCellsN2Delta19_532` `90p, p_max = 661` intact) |
| **20** (`19`) | 1971 | **611.50** (`N2`) | **`-46.93`** *(`-33.10` vs W17)* | `19.27` *(232.8M)* | **+3.14** (`529 = 23²`) / opt. `+24.70` | **+23.15** (`29,31,37,59,73,79`, **6 closed**) | **569.08** *(no-PP)* | **open frontier** (`StagedCellsN2Delta20_611` → `611.50`, `-3.45` vs `614.95`, retires `p = 719` via `529 = 23²`; `GenumCapsN2_K20_611` + `SpecConeV5R6K20`; `103p`, `p_max = 709`, `log = 611.513`) |
| **21** (`20`) | 2217 | **705.25** (`N2`) | **`-46.38`** *(`-32.85` vs W17)* | `19.27` *(232.8M)* | **+29.59** *(opt. high-PP)* | **+10.76** (`31,37,41`, **3 closed**, `31` salvaged by `DyadicDoubling`) | **675.22** *(no-PP)* | **open frontier** (`StagedCellsN2Delta21_705` → `705.25`, `-3.63` vs `708.88`, retires `p = 829` via `667 = 23*29`; `GenumCapsN2_K21_702` + `SpecConeV5R6K21`; `115p + 667`, `p_max = 827`, `log = 705.296`) |

*Deltas are strictly against Campaign A `StagedCellsW15Sharp{12..21}` (`175.77 / 215.35 / 262.56 / 311.31 / 367.65 / 433.25 / 496.76 / 572.51 / 658.43 / 751.63`), with `Δ` vs pure-kernel `StagedCellsW17Sound{18..21}` (`483.30 / 560.78 / 644.60 / 738.10`) also shown for `k = 18..21`. Audit & certificate reports: [`AUDIT_sound_w17_bounds.md`](../../ideas/AUDIT_sound_w17_bounds.md), [`RESULTS_n1c_genum_caps.md`](../../ideas/RESULTS_n1c_genum_caps.md), [`RESULTS_w17_sound_k18.md`](../../ideas/RESULTS_w17_sound_k18.md), [`RESULTS_w17_sound_k19.md`](../../ideas/RESULTS_w17_sound_k19.md), [`RESULTS_w17_sound_k20_21.md`](../../ideas/RESULTS_w17_sound_k20_21.md).*

---

## 2. Certified 100%-Sound `StagedCellsW17Sound` Analytic Frontier & `baseLcm` Prime Sets (`k = 12..21`)

All modules below are pure-kernel (`0` `sorry`, `0` `native_decide`, ZERO `hcell`, ZERO `hcone`, strictly `[propext, Classical.choice, Quot.sound]`). All `pick-primes` figures use `lr-wbounds pick-primes` on `D = baseLcm` with **zero `+PP`/`+Cherry` bonus nats** (`verify_log_bound_cert_sub: PASS`).

| `k` (`n`) | Track | Lean Module | `r_hi` | `B_scen` | `B_target` | Exact `B_target` (`ℚ`) | Mode / Tail-Cut | `p > k` Consec / DP (`#p, p_max`, vs W15) | Safe Floor Consec / DP (`#p, p_max`, vs W15) |
|---:|:---:|---|---:|---:|---:|---:|---|---|---|
| **12** (`11`) | `P` | `StagedCellsW17Sound12` | `8` | `166.2800` | **`166.28`** | `4157/25` | `HKZ-3`, 0-TC (`16` ivs) | `37p, 181` / `36p, 191` (`-2p`) | `B137`: `30p, 293` / `30p, 311` (`-1p`) |
| **13** (`12`) | `G` | `StagedCellsW17Sound13` | `9` | `205.4200` | **`205.42`** | `10271/50` | `HKZ-3`, 0-TC (`5` ivs) | `43p, 227` / `43p, 233` (`-1p`) | `B157`: `36p, 359` / `35p, 373` (`-2p`) |
| **14** (`13`) | `G` | `StagedCellsW17Sound14` | `9` | `251.6200` | **`251.62`** | `12581/50` | `HKZ-3`, 0-TC (`6` ivs) | `52p, 271` / `51p, 307` (`-2p`) | `B191`: `42p, 433` / `42p, 443` (`-2p`) |
| **15** (`14`) | `G` | `StagedCellsW17Sound15` | `9` | `301.6800` | **`301.68`** | `7542/25` | `HKZ-3`, 0-TC (`5` ivs) | `60p, 317` / `60p, 359` (`-1p`) | `B211`: `50p, 503` / `50p, 523` (`-1p`) |
| **16** (`15`) | `G` | `StagedCellsW17Sound16` | `10` | `356.8005` | **`356.83`** | `3568299/10000` | 4-rd ladder, hybrid `HKZ-3`/`Vor2D`, 0-TC | `70p, 383` / `69p, 397` (`-2p`) | `p≥191`: `59p, 547` / `59p, 557` (`-2p`) |
| **17** (`16`) | `G` | `StagedCellsW17Sound17` | `11` | `420.9636` | **`421.02`** | `2105109/5000` | 4-rd ladder, hybrid `HKZ-3`/`Vor2D`, 0-TC | `79p, 443` / `79p, 457` (`-2p`) | `p≥211`: `68p, 619` / `68p, 643` (`-2p`) |
| **18** (`17`) | `G` | `StagedCellsW17Sound18` | `12` | `483.2900` | **`483.30`** | `4833/10` | 3-rd ladder, `HKZ-3`, 0-TC (`30` ivs) | `89p, 503` / `89p, 521` (`-2p`) | `p≥211`: `78p, 683` / `78p, 701` (`-2p`) |
| **19** (`18`) | `G` | `StagedCellsW17Sound19` | `12` | `560.7800` | **`560.78`** | `28039/50` | 13-rd ladder, `Vor2D`, 0-TC (`96` ivs) | `101p, 599` / `100p, 607` (`-2p`) | `p≥211`: `89p, 761` / `89p, 797` (`-2p`) |
| **20** (`19`) | `G` | `StagedCellsW17Sound20` | `13` | `644.5800` | **`644.60`** | `3223/5` | 8-rd ladder, TC2 `[17/20, 8/5]` (`93` ivs) | `114p, 673` / `113p, 719` (`-2p`) | `p≥211`: `102p, 857` / `101p, 877` (`-2p`) |
| **21** (`20`) | `G` | `StagedCellsW17Sound21` | `14` | `738.0800` | **`738.10`** | `7381/10` | 8-rd (`ExtDmax20`), **0-TC uncut** (`78` ivs) | `128p, 769` / `127p, 797` (`-2p`) | `p≥211`: `115p, 947` / `115p, 983` (`-2p`) |

- **Concrete & generic pure-kernel endpoints (`k = 18..21`):** Each `StagedCellsW17Sound{18..21}` verifies its global ladder ONCE at a certified `N_Q` floor and lifts via pure-kernel `N_Q`/PDD monotonicity to generic `of_primeCert` / `of_primeCert_noImproper` (arbitrary `+PP`/`+Cherry` bundles) plus concrete `baseLcm` endpoints (`k=18`: `p>18 [19..503] 89p`, `p≥163 79p`, `p≥211 78p`, `p≥257 76p`; `k=19`: `p>19 100p`, `p≥211 89p`, `p≥331 86p`; `k=20`: `p>20 113p`, `p≥211 101p`, `p≥347 98p`; `k=21`: `p>21 127p`, `p≥211 115p`, `p≥401 109p`).

### 2b. Certified Wave N2 `StagedCellsN2Delta` Analytic Frontier (`k = 18..21`, Compact `QuarticCertCodec`)

All mathematical soundness (`QuarticN2Kernel`, `QuarticStage0Boost`, `RelationCapsSpecConeV5`, `QuarticCertCodec`) is 100% pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `hcell`, `0` `hcone`); `StagedCellsN2Delta{18..21}` dispatches compact `include_str` `.cert` blobs (`CertData{18..21}/*.cert`) via `native_decide` (`Lean.ofReduceBool`). All `pick-primes` figures use `lr-wbounds pick-primes` on `D = baseLcm` with **zero `+PP`/`+Cherry` bonus nats**.

| `k` (`n`) | Track | Lean Module | `r_hi` | `B_ign` | `B_scen` | `B_target` | Exact `ℚ` | Rounds / Compact Chunks | `p > k` Consec / DP (`#p, p_max`, vs W17) | `p ≥ 211` Consec / DP (`#p, p_max`, vs W17) | High-Floor Concrete Endpoint |
|---:|:---:|---|---:|---:|---:|---:|---:|---|---|---|---|
| **18** (`17`) | `G` | `StagedCellsN2Delta18` | `13` | `503` | `466.49` | **`466.50`** | `933/2` | `14` rd (`4B+10N`) / `33` chunks (`312` sh) | `87p, 491` / `86p, 503` (`-2..-3p`) | `75p, 661` / `75p, 701` (`-3p`) | `p≥163`: `77p, 619`; `p≥257`: `74p, 719` |
| **19** (`18`) | `G` | `StagedCellsN2Delta19` (`_532` & `_532_d512`) | `13` | `592` | `532.89` | **`532.90`** | `5329/10` | `29` rd / `108` ch (`1,054.0 MB`) pure; `40` rd / `133` ch (`1,334.4 MB`) `D_512` | `-3.00` vs `535.90` + `D_512` (`0` `sorry`) | `PlannedCerts.k19_d512_cert` (**`89p`, `p_max = 659`, retires `661` via closed `512 = 2⁹`**) & pure `k19_planned_cert` (`90p`, `p_max = 661`) | `StagedCellsN2Delta19_532_d512` (`GenumCapsN2_K19_529` + `SpecConeV5R6K19`) & `_532` (`GenumCapsN2_K19_532`) |
| **20** (`19`) | `G` | `StagedCellsN2Delta20` (`_611`) | `14` | `680` | `611.49` | **`611.50`** | `1223/2` | `38` rd (`6B+32N`) / `179` chunks (`1,660.2 MB`) | `-3.45` vs `614.95` (`0` `sorry`) | `PlannedCerts.k20_planned_cert` (`103p`, `p_max = 709`, retires `719` via `529`) & `k20_pure_cert` (`103p`, `p_max = 719`) | `StagedCellsN2Delta20_611` (`GenumCapsN2_K20_611` + `SpecConeV5R6K20`) |
| **21** (`20`) | `G` | `StagedCellsN2Delta21` (`_705`) | `14` | `765` | `705.24` | **`705.25`** | `2821/4` | `25` rd (`6B+19N`) / `122` chunks (`1,122.5 MB`) | `-3.63` vs `708.88` (`0` `sorry`) | `PlannedCerts.k21_min_cert` (`115p + 667`, `p_max = 827`, retires `829`) & `k21_708_cert` (`116p`, `p_max = 829`) | `StagedCellsN2Delta21_705` (`GenumCapsN2_K21_702` + `SpecConeV5R6K21`) |

- Each `StagedCellsN2Delta{18..21}` exposes generic `lonelyRunnerPosInt_N2_{17..20}_of_primeCert` / `_of_primeCert_noImproper` (accepting arbitrary `+PP`/`+Cherry` bundles) plus the concrete `baseLcm` endpoints listed above.
- **Live proved Lean prime lists (`k = 7..17`):**
  - `k = 7..11`: `SevenRunners` (`8p [41..73]`), `EightRunners` (`12p [47..149]`), `NineRunners` (`18p [53..181]`), `TenRunners` (`23p [19, 137..257]`), `ElevenRunners` (`32p [31, 43, 53, 97..263]`).
  - `k = 12..17` (**standardized `StandardW17.lean`, `lonelyRunnerConjecture_le_17_W17`, uniform `RustTrustV2` trust boundary, ZERO `hcell`/`hcone`**): `TwelveRunnersW17` (`33/34p [47..239]`, Track `P`), `ThirteenRunnersW17` (`36/37p [157..373]`), `FourteenRunnersW17` (`45/46p [131..389]`), `FifteenRunnersW17` (`51/52p [191..491]`), `SixteenRunnersW17` (`59/62p [191..547]`), `SeventeenRunnersW17` (`68/71p [31, 211..641]` + `pp289`).

---

## 3. Prime-Power Gates & Live Closed / Active High-`k` Cherries

- **Prime-Power Gates (`PrimePowerGate.lean` + `PrimePowerGateHigh.lean`, strictly `[propext, Classical.choice, Quot.sound]`):** Unobstructed high prime powers deliver **`+17.40`** (`k = 18`, final closed `{289, 512, 529, 625}` via `b038fb1` divisible-prime CEGAR SAT lifter; `243` & `343` eliminated), **`+20.81`** (`k = 19`, `{243, 361, 512, 529, 625}` unlocked by `hasLR_tightLift18_ge325` + `b038fb1`; `125, 343, 729, 1024` eliminated), **`+24.70`** (`k = 20`, `{243, 343, 361, 512, 529, 625}`), and **`+29.59`** (`k = 21`, `{343, 512, 529, 625, 729, 841}`) nats over `baseLcm`. Audited `proof_bundles/` bundles (`k12..17`) pass `repro/verify_bundle.py` + `--ref-cpu` bit-exact `l1_hash` and are wired into `RustTrustV2.rustPrimePowEmptyLogV2`.
- **Live Closed High-`k` Band-1/2 Cherries (`fb3e42c`/`a8093aa` coupled-`WShift` `lr_tree_pure`, `0` bad survivors, accelerated by Sailbox CPU-only burst `tools/fleet/sail_runner.py` + fleet CPUs — EVERY high-ROI `GO` cherry across `k = 17..21` is CLOSED):**
  - **`k = 17` (`+18.93` nats closed — ALL 5 Band-1/2 cherries CLOSED):** `{29, 31}` (`+6.80`) + **`p = 67`** (`16/16`, `25.8s` sum, `7,215` L1, `+4.205`) + **`p = 59`** (`128/128`, `53.5m` sum / `11.3m` wall, `52` Sail + `76` PC, `+4.078`) + **`p = 47`** (`256/256`, `23.2m` sum / `2.9m` wall, `119` Sail + `137` PC, `+3.850`).
  - **`k = 18` (`+19.24` nats closed — ALL 5 Band-1/2 cherries CLOSED):** `{29, 31}` (`+6.80`) + **`p = 71`** (`64/64`, `77.7s` sum, `12,801` L1, `+4.263`) + **`p = 53`** (`k18_cherry_53_v2`, `128/128`, `491.6s` sum / `74.9s` wall, `72` Sail + `56` PC, `+3.970`) + **`p = 67`** (`256/256`, `4.17h` sum, `144` Sail + `112` PC, `+4.205`).
  - **`k = 19` (`+19.57` nats closed):** `{31, 37}` (`+7.04`) + **`p = 73`** (`128/128`, `8.36h` sum / `3.23h` wall, `+4.290`) + **`p = 71`** (`512/512`, `4.23h` sum / `1.43h` wall, `+4.263`) + **`p = 53`** (`k19_cherry_53_v3`, `512/512`, `12.06h` sum / `5.16h` wall, `15.98M` L1, `+3.970`); `p = 67` & `p = 89` eliminated NO-GO (single-item `wi = 1` >60m timeouts on Sailbox).
  - **`k = 20` (`+23.15` nats closed — 6 cherries CLOSED):** `{29}` (`+3.37`), **`p = 31`** (`k20_cherry_p31_e8`, `2,048/2,048`, `2` `TIGHT`, `0` bad, `4h 18m` wall on Sailboxes, `+3.434`), `{37}` (`+3.61`), **`p = 59`** (`120/120`, `2.62h` sum, `+4.078`), **`p = 73`** (`512/512`, `217.63h` sum, `21,005` L1, `+4.290`), and **`p = 79`** (`512/512`, `2.56h` sum, `57,149` L1, `+4.369`, `0` bad surv); `p = 71` eliminated (single-item `wi = 1` >60m timeouts) and `p = 41` confirmed obstructed (`surv = 1,024` at `--max-e 7`).
  - **`k = 21` (`+10.76` nats closed — ALL 3 GO cherries CLOSED):** `{41}` (`+3.71`) + **`p = 37`** (`256/256`, `2.18h` sum / `1.10h` wall, `493,456` L1, `+3.611`) + **`p = 31`** (`256/256`, `73.74h` sum, `886,780` L1, `0` bad surv, `+3.434`); `p = 79` eliminated NO-GO (single-item `wi = 1` >60m timeouts on Sailbox).
- Full per-cell justification, closed ledger & ROI matrix: [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](../../ideas/CHERRY_AND_PP_MATRIX_k12_k21.md).

---

## 4. End-to-End Verification & Proof Bundles (`k = 7..21`)

| `k` | Solver / Cluster Verification | Standardized Lean Module(s) | Bundle / Trust Status |
|---:|---|---|---|
| **7–11** | `lr-solver` `0.02s–57.6s` | `SevenRunners`..`ElevenRunners` | **Lean-proved** (`CoverChecker` / `FastSieve`) |
| **12** | `k12_g_v2`: `3.8s` 1n (`33/34p` drops `[251]`, Track `P`) | `StandardW17` (`TwelveRunnersW17` + `StagedCellsW17Sound12`) | [`proof_bundles/k12`](../../proof_bundles/k12) (**audited v2**, `RustTrustV2`, ZERO `GenumCaps`) |
| **13** | `k13_roi`: **`12.25s`** 3-PC (`36/37p` drops `[389]`) | `StandardW17` (`ThirteenRunnersW17` + `StagedCellsW17Sound13`) | [`proof_bundles/k13`](../../proof_bundles/k13) (**audited v2**, `RustTrustV2`) |
| **14** | `k14_roi`: **`82.7s`** 3-PC (`45/46p` drops `[401]`) | `StandardW17` (`FourteenRunnersW17` + `StagedCellsW17Sound14`) | [`proof_bundles/k14`](../../proof_bundles/k14) (**audited v2**, `RustTrustV2`) |
| **15** | `k15_roi`: **`4.94m`** 3-PC (`51/52p` drops `[509]`) | `StandardW17` (`FifteenRunnersW17` + `StagedCellsW17Sound15`) | [`proof_bundles/k15`](../../proof_bundles/k15) (**audited v2**, `RustTrustV2`) |
| **16** | `k16_g_v2`: `2.31h` 2-PC (`59/62p` drops `[557, 569, 571]`) | `StandardW17` (`SixteenRunnersW17` + `StagedCellsW17Sound16`) | [`proof_bundles/k16`](../../proof_bundles/k16) (**audited v2**, `RustTrustV2`, NO GAP) |
| **17** | `k17_g_v2 + pp_289`: `3,537/3,537` (`68/71p` drops `[643, 659, 661]`) | `StandardW17` (`SeventeenRunnersW17` + `StagedCellsW17Sound17`) | [`proof_bundles/k17`](../../proof_bundles/k17) (**audited v2**, `RustTrustV2`, NO GAP) |
| **18** | `k18_fs_{hyb,main,finish,close}` + `529 = 23²` + `5` cherries (`2,650/2,650`, `0` surv, `53.01B` L1) | **`EighteenRunnersN2`** (`lonelyRunnerConjecture_le_18_N2` + `StagedCellsN2Delta18`) | [`proof_bundles/k18`](../../proof_bundles/k18) (**PROVED & audited v2**, `14/14 SHA256SUMS OK`, `RustTrustV2`, NO GAP) |
| **19–21** | Deployed `d449c94` `lr-solver` (`S1` `1.448×` `k = 20 nw12`) + `9559b6a` `lr_hybrid` (13 stacked algo+CUDA waves: Waves 4–13 reach saturated `sm_120` optimum, ~5–7× GPU over `7dd7d98`, `-82%..-87%` nodes, `32/30/27w/SM`, `p* > 293`) + `--units-only` (`k19_fs_hyb` + `k19_fs_tail` active on 5-PC fleet) | `StagedCellsN2Delta{19..21}` (`532.90 / 611.50 / 705.25`), `SpecConeV5R6Hi`, `SpecConeV5R6K20`, `SpecConeV5R6K21`, `GenumCapsN2_K19_532`, `GenumCapsN2_K20_611`, `GenumCapsN2_K21_702`, `RelationCapsFifthRow`, `DyadicDoublingTwoStep`, `PlannedCerts`, `SemiprimeDisjunction`, `FrontierW17Template` | **`k = 19` live on 5-PC fleet (`{613, 683}` held in reserve); `k = 20..21` ready** — see [`tools/fleet/BENCHMARK.md`](../../tools/fleet/BENCHMARK.md) & [`ideas/RESULTS_overnight_hillclimb_2026_12_18.md`](../../ideas/RESULTS_overnight_hillclimb_2026_12_18.md) |
