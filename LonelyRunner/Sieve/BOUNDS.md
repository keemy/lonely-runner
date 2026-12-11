# Bounds, Prime Sets & Verification Summary (`k = 7..21`)

**Updated:** 2026-12-11 *(Campaign A `StagedCellsW15Sharp{12..21}` + Campaign B `4095d41` deployed + closed cherries `k = 19 p = 73` & `k = 21 p = 37`)*  
**Active Stack:** Pure-kernel Lean `v4.37.0-rc1` (`CubeSharpCore` `Mix(.60, 1/3)` + `Voronoi2DPooling` + `RelationCapsSpecConeV2` + `GenumCapsW15R6`; `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). **Track `G` ONLY for `k ≥ 13`** (`k ≤ 12` uses zero-`GenumCaps` Track `P`).  
**Indexing:** Lean `LonelyRunnerConjecture k` = `k` total runners = `n + 1` moving (`n = k - 1`).  
**Threshold:** `ln(baseLcm n) + Δ_PP + Δ_cherry + ∑_{p ∈ floor} ln p ≥ log B(n)` — equivalently `∑_{p ∈ floor} ln p ≥ Eff. Floor Target`, separating analytic `log B` strictly from `+PP` (`qᵉ` gates) and `+Cherry` (low primes).  
**Related:** [`HANDOFF.md`](HANDOFF.md) · [`tools/fleet/BENCHMARK.md`](../../tools/fleet/BENCHMARK.md) · [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](../../ideas/CHERRY_AND_PP_MATRIX_k12_k21.md)

Build targeted Lean modules only (never `lake build LonelyRunner`):

```bash
lake build LonelyRunner.Sieve.StagedCellsW15Sharp18 LonelyRunner.Sieve.StagedCellsW15Sharp19
./tools/solver/target/release/lr-solver bench all
```

---

## 1. Master Bounds & Budget Table (`k = 7..21`)

Analytic `log B` (`B_target`, Stage-2 CLOSED, `∀ s < j`, zero `hcoloop`) is tracked strictly separately from `+PP` and `+Cherry` bonus nats.

| `k` (`n`) | `H₀` | `log B` (Analytic, `W15Sharp`) | `Δ` vs Prior | `ln(baseLcm)` | `+PP Nats` (`qᵉ` Gates) | `+Cherry Nats` (Closed Low Primes) | **Eff. Floor Target** | Status & Active Frontier |
|---:|---:|---:|---:|---:|---|---|---:|---|
| ≤ 6 | — | — | — | — | — | — | — | **proved** (`SmallCases` / `SixRunners`) |
| **7** (`6`) | 101 | **33.37** | — | `6.04` *(420)* | — | — | **27.33** | **proved** (`SevenRunners`) |
| **8** (`7`) | 157 | **52.00** | — | `6.73` *(840)* | — | — | **45.27** | **proved** (`EightRunners`) |
| **9** (`8`) | 228 | **75.15** | — | `7.83` *(2,520)* | — | — | **67.32** | **proved** (`NineRunners`) |
| **10** (`9`) | 316 | **103.37** | — | `7.83` *(2,520)* | — | — | **95.53** | **proved** (`TenRunners`) |
| **11** (`10`) | 416 | **137.51** | — | `10.23` *(27,720)* | — | — | **127.28** | **proved** (`ElevenRunners`) |
| **12** (`11`) | 530 | **175.77** (`P`) | `-1.08` *(vs W11)* | `10.23` *(27,720)* | **+5.70** (`121, 243`) | — *(in `B47` floor)* | **159.84** | **proved** (`TwelveRunnersStaged`) + `StagedCellsW15Sharp12` + v2 bundle |
| **13** (`12`) | 659 | **215.35** (`G`) | `-1.20` *(vs W11)* | `12.79` *(360k)* | **+5.86** (`169, 243`) | **+60.44** (`14p`) | **136.26** | **proved** (`ThirteenRunnersW`) + `StagedCellsW15Sharp13` + ROI `12.3s` 3-PC |
| **14** (`13`) | 802 | **262.56** (`G`) | `-1.40` *(vs W11)* | `12.79` *(360k)* | — *(top beats PP)* | **+13.76** (`19,23,41,53`) | **236.01** | **uncond. MR + bundle** (`StagedCellsW15Sharp14`; ROI `82.7s` 3-PC) |
| **15** (`14`) | 961 | **311.31** (`G`) | `-1.54` *(vs W11)* | `12.79` *(360k)* | **+3.89** (`343`) | **+49.43** (`11p`) | **245.20** | **uncond. MR + bundle** (`StagedCellsW15Sharp15`; ROI `4.94m` 3-PC) |
| **16** (`15`) | 1133 | **367.65** (`G`) | `-3.23` *(vs W11)* | `13.49` *(721k)* | — *(hybrid beats PP)* | **+9.94** (`23,29,31`) | **344.22** | **uncond. MR + bundle** (`StagedCellsW15Sharp16`, drops `p=547`; `k16_roi` done) |
| **17** (`16`) | 1320 | **433.25** (`G`) | `-1.97` *(vs W11)* | `16.32` *(12.25M)* | **+6.30** (`289, 512`) | **+6.80** (`29,31`) | **403.83** | **v2 bundle + Lean** (`SeventeenRunnersW` + `StagedCellsW15Sharp17`, drops `661`; `~3.4h` hyb 3-PC) |
| **18** (`17`) | 1522 | **496.76** (`G`) | **`-6.16`** *(post-W12)* | `16.32` *(12.25M)* | **+24.59** (`243,289,343,512,529,625`) | **+6.80** (`29,31`; queued `53,71`) | **449.05** | **ready** (`StagedCellsW15Sharp18`, `4/4` endpoints `-1p`; `~1.9d` hyb / `~4.7d` safe 3-PC) |
| **19** (`18`) | 1739 | **572.51** (`G`) | **`-5.81`** *(post-W12)* | `19.27` *(232.8M)* | **+12.92** (`125,243,361,512`) | **+11.33** (`31,37,73` closed; `+8.23` queued `53,71`) | **528.99** *(`520.76` w/ `53,71`)* | `StagedCellsW15Sharp19` (clears `572.5578`, `3/3` endpoints `-1p`; `~18.5d` hyb / `~50d` safe 3-PC) |
| **20** (`19`) | 1971 | **658.43** (`G`) | **`-5.44`** *(post-W12)* | `19.27` *(232.8M)* | **+24.70** (`243,343,361,512,529,625`) | **+3.61** (`37`; `+4.37` queued `79`) | **610.85** | `StagedCellsW15Sharp20` (`-1p` on `p_gt_20` & `p_ge_211`; `~10.5 mo` hyb / `~2.4y` safe 3-PC) |
| **21** (`20`) | 2217 | **751.63** (`G`) | **`-5.22`** *(post-W12)* | `19.27` *(232.8M)* | **+29.59** (`343,512,529,625,729,841`) | **+7.32** (`37,41` closed; `+3.43` queued `31`) | **695.45** | `StagedCellsW15Sharp21` (`3/3` DP endpoints `-1p`; `~7.0y` hyb / `~19.1y` safe 3-PC) |

*Note: Post-W12 deltas on `k = 18..21` are strictly against Wave 12 `StagedCellsWCubeVor2D{18,20,21}` (`502.91 / 663.87 / 756.85`) and `StagedCellsWCube19` (`578.32`); vs Wave 11 `WSqrt`, `k = 18..21` drops are `-6.83 / -6.47 / -6.69 / -6.69` nats. Full reports: [`RESULTS_w15_backport_k12_17.md`](../../ideas/RESULTS_w15_backport_k12_17.md), [`RESULTS_w16_cert_k18_19.md`](../../ideas/RESULTS_w16_cert_k18_19.md), [`RESULTS_w16_cert_k20_21.md`](../../ideas/RESULTS_w16_cert_k20_21.md).*

---

## 2. Certified `StagedCellsW15Sharp` Analytic Frontier & `baseLcm` Prime Sets (`k = 12..21`)

All `pick-primes` figures below use `lr-wbounds pick-primes` on `D = baseLcm` with **zero `+PP`/`+Cherry` bonus nats** (`verify_log_bound_cert_sub: PASS`).

| `k` (`n`) | Track | Lean Module | `B_scen` | `B_target` | Exact `B_target` (`ℚ`) | Binding Cell | `p_gt_k` Consec / DP (`#p, p_max`) | Safe Floor Consec / DP (`#p, p_max`) |
|---:|:---:|---|---:|---:|---|:---:|---|---|
| **12** (`11`) | `P` | `StagedCellsW15Sharp12` | `175.7509` | **`175.7721`** | `1757721/10000` | `(2, 4)` | `39p, 193` / `38p, 199` | `B137`: `31p, 307` / `31p, 311` (`-1p`) |
| **13** (`12`) | `G` | `StagedCellsW15Sharp13` | `215.3308` | **`215.3517`** | `2153517/10000` | `(3, 5)` | `45p, 233` / `44p, 241` (`-1p`) | `B157`: `37p, 367` / `37p, 389` |
| **14** (`13`) | `G` | `StagedCellsW15Sharp14` | `262.5353` | **`262.5577`** | `2625577/10000` | `(3, 5)` | `54p, 281` / `53p, 293` (`-14`) | `B191`: `44p, 443` / `44p, 461` |
| **15** (`14`) | `G` | `StagedCellsW15Sharp15` | `311.2945` | **`311.3149`** | `3113149/10000` | `(4, 6)` | `62p, 337` / `61p, 359` (`-1p`) | `B211`: `52p, 521` / `51p, 523` (`-1p`) |
| **16** (`15`) | `G` | `StagedCellsW15Sharp16` | `367.6304` | **`367.6523`** | `3676523/10000` | `(4, 8)` | `71p, 389` / `71p, 397` (`-1p`) | `p≥191`: `61p, 563` / `61p, 571` (`-1p`) |
| **17** (`16`) | `G` | `StagedCellsW15Sharp17` | `433.2237` | **`433.2450`** | `86649/200` | `(4, 6)` | `81p, 457` / `81p, 491` (`-1p`) | `p≥211`: `70p, 641` / `70p, 661` |
| **18** (`17`) | `G` | `StagedCellsW15Sharp18` | `496.7419` | **`496.7581`** | `4967581/10000` | `(5, 9)` | `92p, 523` / `91p, 557` (`-1p`) | `p≥211`: `80p, 701` / `80p, 719` (`-1p`) |
| **19** (`18`) | `G` | `StagedCellsW15Sharp19` | `572.5019` | **`572.5121`** | `5725121/10000` | `(5, 10)` | `102p, 601` / `102p, 607` (`-1p`) | `p≥211`: `91p, 773` / `91p, 797` (`-1p`) |
| **20** (`19`) | `G` | `StagedCellsW15Sharp20` | `658.4070` | **`658.4276`** | `1646069/2500` | `(6, 10)` | `116p, 683` / `115p, 719` (`-1p`) | `p≥211`: `104p, 863` / `103p, 877` (`-1p`) |
| **21** (`20`) | `G` | `StagedCellsW15Sharp21` | `751.6094` | **`751.6300`** | `75163/100` | `(6, 10)` | `130p, 787` / `129p, 797` (`-1p`) | `p≥211`: `117p, 967` / `117p, 983` (`-1p`) |

**Live proved Lean prime lists (`k = 7..13`):**
- `k = 7` (`SevenRunners`, `8p [41..73]`), `k = 8` (`EightRunners`, `12p [47..149]`), `k = 9` (`NineRunners`, `18p [53..181]`), `k = 10` (`TenRunners`, `23p [19, 137..257]`), `k = 11` (`ElevenRunners`, `32p [31, 43, 53, 97..263]`), `k = 12` (`TwelveRunnersStaged`, `35p [47..241] \ {53,59,61,73}`, `4.59s`), `k = 13` (`ThirteenRunnersW`, `38p [167..389] \ {173}`, `47.49s`).

---

## 3. Prime-Power Gates & Closed High-`k` Cherries

- **Prime-Power Gates (`PrimePowerGate.lean` + `PrimePowerGateHigh.lean`, strictly `[propext, Classical.choice, Quot.sound]`):** Unobstructed high prime powers (`2^8 = 256`, `2^9 = 512`, `3^5 = 243` across all `k = 12..21`; `5^4 = 625`, `23^2 = 529` on composite `k = 18, 20, 21`; `3^6 = 729`, `29^2 = 841` on `k = 21`) deliver `+12.92` (`k = 19`) to `+29.59` (`k = 21`) nats over `baseLcm`. `12` audited `proof_bundles/pp_gates/` bundles (`k12..17`) pass `repro/verify_bundle.py` + `--ref-cpu` bit-exact `l1_hash`.
- **Closed High-`k` Cherries (`lr_tree_pure`, `0` bad survivors):**
  - `k = 18`: `{29, 31}` (`+6.80` nats); `{53, 71}` queued on idle 3-PC cluster.
  - `k = 19`: `{31, 37}` (`+7.04` nats) + **`p = 73` CLOSED `TIGHT` (`128/128`, `20,755` L1, `30,091.6s` 1n, `+4.29` nats → `+11.33` nats closed)**; `{53, 71}` running/queued on idle cluster.
  - `k = 20`: `{37}` (`+3.61` nats); `{79}` queued.
  - `k = 21`: `{41}` (`+3.71` nats) + **`p = 37` CLOSED `TIGHT` (`256/256`, `493,456` L1, `7,857.6s` 1n, `+3.61` nats → `+7.32` nats closed)**; `{31}` queued.
- Full per-cell justification & ROI matrix: [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](../../ideas/CHERRY_AND_PP_MATRIX_k12_k21.md).

---

## 4. End-to-End Verification & Proof Bundles (`k = 7..21`)

| `k` | Solver / Cluster Verification | Lean Module(s) | Bundle / Status |
|---:|---|---|---|
| **7–11** | `lr-solver` `0.02s–57.6s` | `SevenRunners`..`ElevenRunners` | **Lean-proved** (CoverChecker / FastSieve) |
| **12** | `k12_g_v2`: `3.8s` 1n (`33p`); `k12_w10`: `10.6s` (`34p`) | `TwelveRunnersStaged` + `StagedCellsW15Sharp12` | [`proof_bundles/k12`](../../proof_bundles/k12) (**audited v2**) |
| **13** | `k13_roi`: **`12.25s`** 3-PC (`p_max=311`); `k13_g_v2`: `27.1s` 1n | `ThirteenRunnersW` + `StagedCellsW15Sharp13` | [`proof_bundles/k13`](../../proof_bundles/k13) (**audited v2**) |
| **14** | `k14_roi`: **`82.7s`** 3-PC (`p_max=389`); `k14_g_v2`: `3.63m` 1n | `FourteenRunnersW` + `StagedCellsW15Sharp14` | [`proof_bundles/k14`](../../proof_bundles/k14) (**audited v2**) |
| **15** | `k15_roi`: **`4.94m`** 3-PC (`p_max=463`); `k15_g_v2`: `24.6m` 1n | `FifteenRunnersW` + `StagedCellsW15Sharp15` | [`proof_bundles/k15`](../../proof_bundles/k15) (**audited v2**) |
| **16** | `k16_g_v2`: `2.31h` 2-PC (`4.54h` 1n); `k16_roi_main`: `1.16h` 1n (`170/170`) | `SixteenRunnersW` + `StagedCellsW15Sharp16` | [`proof_bundles/k16`](../../proof_bundles/k16) (**audited v2**) |
| **17** | `k17_g_v2 + pp289`: `3,537/3,537` (`52.2h` 1n, `20.11B` L1, `0` bad surv) | `SeventeenRunnersW` + `StagedCellsW15Sharp17` | [`proof_bundles/k17`](../../proof_bundles/k17) (**audited v2, NO GAP**) |
| **18–21** | Deployed `4095d41` `lr-solver` + `lr_hybrid` + `9f0c176` `lr_tree_pure` | `StagedCellsW15Sharp{18..21}`, `PrimePowerGateHigh`, `ConcreteQCertsK*` | **Ready** — see [`tools/fleet/BENCHMARK.md`](../../tools/fleet/BENCHMARK.md) for 3-PC ETAs |
