# Campaign D4 Back-Port Results: `StagedCellsW17Quartic{12..17}` (`k = 12..17`, `n = 11..16`)

## 1. Executive Summary

We back-ported the universal Campaign D `QuarticColoopBridge` stack (`ColoopLambdaShift` + `QuarticSharpCore` `Mix(.50, 1/4)` + `Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-coupled `th2` + `Voronoi2DPooling` + `RelationCapsSpecConeV3`) across all six lower dimensions **`k = 12..17`** (`n = 11..16`), emitting six standalone, Stage-2-closed, `baseLcm`-only Lean `v4.37.0-rc1` certificate modules:

- `scripts/emit_w17_quartic_k12_17.py`
- `LonelyRunner/Sieve/StagedCellsW17Quartic12.lean` (Track `P`, `0` `GenumCaps`, `D = 27,720`)
- `LonelyRunner/Sieve/StagedCellsW17Quartic13.lean` (Track `G`, `scCapCone12` + `genumCaps12_deg2`, `D = 360,360`)
- `LonelyRunner/Sieve/StagedCellsW17Quartic14.lean` (Track `G`, `scCapCone13` + `genumCaps13_deg2`, `D = 360,360`)
- `LonelyRunner/Sieve/StagedCellsW17Quartic15.lean` (Track `G`, `scCapCone14` + `genumCaps14_deg2`, `D = 360,360`)
- `LonelyRunner/Sieve/StagedCellsW17Quartic16.lean` (Track `G`, `scCapConeV3_15` + `genumCaps15_deg2` + `log_speedProd_lt_of_rank4_tierB_15`, `D = 720,720`)
- `LonelyRunner/Sieve/StagedCellsW17Quartic17.lean` (Track `G`, `scCapConeV3_16` + `genumCaps16_deg2` + `log_speedProd_lt_of_rank4_tierB_16`, `D = 12,252,240`)

All six modules compile cleanly (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) and pass exhaustive `#print axioms` + `Lean.collectAxioms` auditing across all **4,853 theorems** (`bad = 0`, strictly `[propext, Classical.choice, Quot.sound]`).

Analytic `log B` drops by **`-6.89 / -7.60 / -8.52 / -9.84 / -15.59 / -16.80` nats** over `StagedCellsW15Sharp{12..17}` (**6×–10× larger than Wave 15** across every dimension), translating directly into **1–3 fewer primes** on every `baseLcm` endpoint and **`-4` primes (`-29.83%` / `-1.35h` 1-PC) on `k = 16`** and **`-4` primes (`-23.81%` / `-12.43h` 1-PC without `pp289`; `-26.35%` / `-13.76h` 1-PC with `+pp289`) on `k = 17`** with zero new primes required from existing `proof_bundles/k{12..17}/primes.tsv`.

---

## 2. Exact `W15Sharp{12..17}` vs `W17Quartic{12..17}` Analytic Bounds (`baseLcm`, Stage-2-CLOSED, Zero `+PP`/`+Cherry`)

| `k` (`n`) | Track & Caps (`D = baseLcm`) | `W15Sharp` `B_scen` | `W15Sharp` `B_target` | **`W17Quartic` `B_scen`** | **`W17Quartic` `B_target`** | **`ΔB_scen`** | **`ΔB_target`** | Exact `rppW` Ceiling | Exact `B_scen` / `B_target` (`ℚ`) | Ints / Rows / `wf_cells` / Lines | Binding Cell |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|---:|:---:|
| **12 (11)** | **P** (`0` `GenumCaps`, `D = 27,720`) | `175.7509` | `175.7721` | **`168.8625`** | **`168.9807`** | **`-6.8884`** | **`-6.7914`** | `167.0420` | `13509/80` / `1689807/10000` | `2` / `76` / `254` / `785` | `(2, 4)` |
| **13 (12)** | **G** (`scCapCone12` + `deg2`, `D = 360,360`) | `215.3308` | `215.3517` | **`207.7329`** | **`208.2371`** | **`-7.5979`** | **`-7.1146`** | `205.4414` | `30329/146` / `2082371/10000` | `7` / `266` / `825` / `2,089` | `(3, 5)` |
| **14 (13)** | **G** (`scCapCone13` + `deg2`, `D = 360,360`) | `262.5353` | `262.5577` | **`254.0156`** | **`254.6063`** | **`-8.5197`** | **`-7.9514`** | `250.5484` | `16257/64` / `2546063/10000` | `2` / `78` / `307` / `1,106` | `(3, 5)` |
| **15 (14)** | **G** (`scCapCone14` + `deg2`, `D = 360,360`) | `311.2945` | `311.3149` | **`301.4516`** | **`302.0014`** | **`-9.8429`** | **`-9.3135`** | `298.0241` | `9345/31` / `1510007/5000` | `3` / `132` / `424` / `1,344` | `(4, 6)` |
| **16 (15)** | **G** (`scCapConeV3_15` + `deg2` + TierB, `D = 720,720`) | `367.6304` | `367.6523` | **`352.0364`** | **`352.0622`** | **`-15.5940`** | **`-15.5901`** | `352.0301` | `19362/55` / `1760311/5000` | `20` / `960` / `3,371` / `4,705` | `(4, 8)` |
| **17 (16)** | **G** (`scCapConeV3_16` + `deg2` + TierB, `D = 12,252,240`) | `433.2237` | `433.2450` | **`416.4206`** | **`416.4505`** | **`-16.8031`** | **`-16.7945`** | `414.8486` | `52469/126` / `832901/2000` | `27` / `1,242` / `5,202` / `6,229` | `(4, 6)` |

### Honest Reconciliation vs `probe_d1_rpp_geometry.py` (`-13.0 / -15.3 / -18.6 / -21.2 / -23.9 / -28.4` nats)

Two concrete mechanisms account for the difference between the exploratory Python numbers in `probe_d1_rpp_geometry.py` and the 100%-sound Lean kernel numbers above:

1. **Tiny-`W_F` linear-interpolation artifact in `probe_d1_rpp_geometry.py`:** `probe_d1_rpp_geometry.py` inherited `audit_campaign_a_frontier.SpeedMetric.q_of_w_vec`, which linearly interpolated `q_F(W_F)` near `0` (reporting e.g. `q(10⁻⁵ / 14) = 1.00032` instead of the exact quartic value `1 + (10⁻⁵ / 14)^(1/8) = 1.17050`). In the exact `ColoopLambdaShift` kernel Case B (`k_0 ∈ S`, `wfMin = 0`), `q_F(W_F)` rises as `W_F^(1/8)` while `λ_max(W_F)` rises only as `W_F^(1/2)`, producing an unavoidable genuine local maximum near `W_F ~ 10⁻⁵`. Consequently, the exact pure-kernel `rppW` ceilings (evaluated with exact `ℚ` `QuarticSharpCore` arithmetic) are **`167.04 / 205.44 / 250.55 / 298.02 / 352.03 / 414.85`** (`-8.71 / -9.89 / -11.99 / -13.27 / -15.60 / -18.37` nats vs `W15Sharp`).
2. **Soundness-preserving descending `B`-ladder (`a = 0` reset):** To guarantee zero circularity in Stage-2 Lagrange closure, `solve_interval_ladder_quartic` starts every interval from unshifted `a = 0` and descends through verified intermediate thresholds `B_r`. On `k = 16`, this matches the exact `rppW` ceiling to **`0.006` nats** (`352.0364` vs `352.0301`); on `k = 17` it sits within **`1.57` nats** (`416.4206` vs `414.8486`), and on `k = 12..15` within **`1.82–3.47` nats**, while keeping every module compact (`785`–`6,229` lines) and fast to verify.

### Key Solver Engineering Highlights in `scripts/emit_w17_quartic_k12_17.py`

- **Exact `LagrangeMuTable` with `μ_max = 10²⁶`:** Raising the Stage-2 Lagrange multiplier grid to `[10⁻⁷, 10²⁶]` (`257` log-spaced points, `56` bisections, cached `LagrangeMinCert` / `LagrangeMoutCert` per `μ_idx`) eliminated Stage-2 clipping on `j ≥ 5` (worth `-3.8` nats on `k = 14`, `-9.3` nats on `k = 15`, and closing the Stage-2 gap completely on `k = 16`).
- **Zero-GCD rational compaction & fast `t = 6` certificates:** `compact_rat_upper_num_den` avoided multi-kilobyte `BigUint::gcd` stalls during `synth_exp_endpoint_cert` and `build_rat_log_cert_big`, with automatic fallback to `t = 22` / `tight = true` whenever needed.
- **Bounded parallelism (`<= 4` workers):** Rayon thread pool and Python workers are strictly capped at `<= 4`.

---

## 3. Exact `lr-wbounds pick-primes` Across All 17 `baseLcm` Endpoints

All 17 `baseLcm` endpoints passed `verify_log_bound_cert_sub: PASS` with exact `lr-wbounds pick-primes` (`--target-log-b <exact B_target>` vs `W15Sharp` baseline):

| `k` | Endpoint (`p_min`) | `W15Sharp` Consec | **`W17Quartic` Consec** | Consec Δ | `W15Sharp` DP (`p_max`, cost) | **`W17Quartic` DP (`p_max`, cost)** | **DP ΔPrimes / Cost** | Margin |
|---:|---|---|---|---:|---|---|---:|---:|
| **12** | `p_gt_12` (`p ≥ 13`) | `39p / 193` | **`37p / 181`** | **`-2p`** | `38p / 199` (`89.6`) | **`37p / 191` (`56.6`)** | **`-1p` (`-36.77%`)** | `+1.03` |
| **12** | `B47` (`p ≥ 47`) | `35p / 227` | **`34p / 223`** | **`-1p`** | `35p / 239` (`212.4`) | **`34p / 227` (`182.7`)** | **`-1p` (`-13.99%`)** | `+3.48` |
| **12** | `B137` (`p ≥ 137`) | `31p / 307` | **`30p / 293`** | **`-1p`** | `31p / 311` (`1,533.5`) | **`30p / 311` (`1,360.2`)** | **`-1p` (`-11.30%`)** | `+1.60` |
| **13** | `p_gt_13` (`p ≥ 17`) | `45p / 233` | **`44p / 229`** | **`-1p`** | `44p / 241` (`390.7`) | **`43p / 233` (`324.1`)** | **`-1p` (`-17.06%`)** | `+0.10` |
| **13** | `B157` (`p ≥ 157`) | `37p / 367` | **`36p / 359`** | **`-1p`** | `37p / 389` (`7,420.5`) | **`36p / 373` (`6,566.5`)** | **`-1p` (`-11.51%`)** | `+3.02` |
| **13** | `B167` (`p ≥ 167`) | `37p / 379` | **`36p / 373`** | **`-1p`** | `37p / 401` (`9,486.0`) | **`36p / 389` (`8,382.7`)** | **`-1p` (`-11.63%`)** | `+4.70` |
| **14** | `p_gt_14` (`p ≥ 17`) | `54p / 281` | **`52p / 271`** | **`-2p`** | `53p / 293` (`1,838.8`) | **`52p / 293` (`1,584.6`)** | **`-1p` (`-13.82%`)** | `+2.42` |
| **14** | `B191` (`p ≥ 191`) | `44p / 443` | **`43p / 439`** | **`-1p`** | `44p / 461` (`53,138.3`) | **`43p / 461` (`47,787.9`)** | **`-1p` (`-10.07%`)** | `+3.86` |
| **15** | `p_gt_15` (`p ≥ 17`) | `62p / 337` | **`60p / 317`** | **`-2p`** | `61p / 359` (`9,924.2`) | **`60p / 359` (`6,952.6`)** | **`-1p` (`-29.94%`)** | `+0.60` |
| **15** | `p_ge_191` (`p ≥ 191`) | `52p / 491` | **`51p / 487`** | **`-1p`** | `52p / 509` (`190,384.1`) | **`50p / 509` (`171,693.0`)** | **`-2p` (`-9.82%`)** | `+0.01` |
| **15** | `B211` (`p ≥ 211`) | `52p / 521` | **`50p / 503`** | **`-2p`** | `51p / 523` (`253,113.0`) | **`50p / 523` (`230,246.6`)** | **`-1p` (`-9.03%`)** | `+3.06` |
| **16** | `p_gt_16` (`p ≥ 17`) | `71p / 389` | **`69p / 379`** | **`-2p`** | `71p / 397` (`51,018.4`) | **`68p / 397` (`38,822.0`)** | **`-3p` (`-23.91%`)** | `+0.13` |
| **16** | `p_ge_181` (`p ≥ 181`) | `61p / 557` | **`59p / 541`** | **`-2p`** | `61p / 571` (`838,662.7`) | **`59p / 541` (`676,755.7`)** | **`-2p` (`-19.31%`)** | `+4.97` |
| **16** | `p_ge_191` (`p ≥ 191`) | `61p / 563` | **`59p / 547`** | **`-2p`** | `61p / 571` (`940,591.5`) | **`58p / 557` (`720,799.7`)** | **`-3p` (`-23.37%`)** | `+0.02` |
| **17** | `p_gt_17` (`p ≥ 19`) | `81p / 457` | **`79p / 443`** | **`-2p`** | `81p / 491` (`362,941.4`) | **`78p / 491` (`260,679.6`)** | **`-3p` (`-28.18%`)** | `+0.01` |
| **17** | `p_ge_211` (`p ≥ 211`) | `70p / 641` | **`68p / 619`** | **`-2p`** | `70p / 661` (`6,637,115.8`) | **`67p / 643` (`5,123,032.0`)** | **`-3p` (`-22.81%`)** | `+0.02` |
| **17** | `p_ge_257` (`p ≥ 257`) | `69p / 677` | **`66p / 659`** | **`-3p`** | `69p / 691` (`11,610,848.0`) | **`66p / 677` (`9,198,779.8`)** | **`-3p` (`-20.77%`)** | `+1.72` |

---

## 4. Exact `proof_bundles/k{12..17}/primes.tsv` Reuse-Only (0 New Primes) & `--costs` DP Savings

Evaluated directly against the shipped per-prime empirical timings in `proof_bundles/k{12..17}/primes.tsv` (reporting both 1-PC single-node walltime and 3-PC parallelized walltime):

| `k` | Shipped Bundle (`primes.tsv`) | Reuse-Only Primes Dropped (0 New) | **Reuse-Only Subset (1-PC / 3-PC)** | **Savings vs Shipped Bundle** | Margin | `--costs` DP (1-PC / 3-PC) |
|---:|---|---|---|---:|---:|---|
| **12** | `34p` (`13.7s` / `4.6s`) | `[251]` (`-1p`) | **`33p`, `3.1s` / `1.0s`** | **`-10.6s` (`-77.39%`, `4.422×`)** | `+3.36` | `33p` (`p_max=239`), `2.2s` / `0.7s` |
| **13** | `37p` (`20.4s` / `6.8s`) | `[389]` (`-1p`) | **`36p`, `18.7s` / `6.2s`** | **`-1.8s` (`-8.71%`, `1.095×`)** | `+3.02` | `36p`, `18.7s` / `6.2s` |
| **14** | `46p` (`202.0s` / `67.3s`) | `[137, 401]` (`-2p`) | **`44p`, `171.7s` / `57.2s`** | **`-30.3s` (`-14.99%`, `1.176×`)** | `+0.17` | `44p`, `171.7s` / `57.2s` |
| **15** | `52p` (`1,478.4s` / `492.8s`) | `[467, 487]` (`-2p`) | **`50p`, `1,255.2s` / `418.4s`** | **`-223.2s` (`-15.10%`, `1.178×`)** | `+0.08` | `50p`, `1,237.5s` / `412.5s` |
| **16** | `62p` (`16,342.7s` / `5,447.6s` = `1.51h`) | **`[193, 547, 569, 571]` (`-4p`)** | **`58p`, `11,467.6s` / `3,822.5s` (`1.06h`)** | **`-4,875.2s` (`-1.35h` 1-PC / `-27.1 min` 3-PC, `-29.83%`, `1.425×`)** | `+0.83` | `58p`, `11,467.6s` / `3,822.5s` |
| **17** *(no `pp289`)* | `71p` (`187,987.5s` / `62,662.5s` = `17.41h`) | **`[31, 641, 643, 661]` (`-4p`)** | **`67p`, `143,222.8s` / `47,740.9s` (`13.26h`)** | **`-44,764.7s` (`-12.43h` 1-PC / `-4.14h` 3-PC, `-23.81%`, `1.313×`)** | `+0.01` | `68p` (`p ≥ 211 + 31`), `143,222.8s` / `47,740.9s` |
| **17** *(`+pp289 = 17×`)* | `71p` (`187,987.5s` / `62,662.5s` = `17.41h`) | **`[547, 619, 641, 661]` (`-4p`)** | **`67p`, `138,460.9s` / `46,153.6s` (`12.82h`)** | **`-49,526.6s` (`-13.76h` 1-PC / `-4.59h` 3-PC, `-26.35%`, `1.358×`)** | — | `67p` (`p ≥ 211 + 31`), `138,460.2s` / `46,153.4s` |

Against the `W15Sharp` bundle subsets specifically, `W17Quartic` saves an additional **`-3,429.7s` (`-23.02%`) on `k = 16`** and **`-43,541.9s` (`-23.31%`) on `k = 17`** (zero `pp289`) using strictly existing certified primes.

---

## 5. Verification Transcript

### 5.1 Python Syntax Check

```text
$ python3 -m py_compile scripts/emit_w17_quartic_k12_17.py
Exit code: 0
```

### 5.2 Full Lean Build (`v4.37.0-rc1`)

```text
$ lake build LonelyRunner.Sieve.StagedCellsW17Quartic12 \
             LonelyRunner.Sieve.StagedCellsW17Quartic13 \
             LonelyRunner.Sieve.StagedCellsW17Quartic14 \
             LonelyRunner.Sieve.StagedCellsW17Quartic15 \
             LonelyRunner.Sieve.StagedCellsW17Quartic16 \
             LonelyRunner.Sieve.StagedCellsW17Quartic17
Build completed successfully (18414 jobs).
0 errors, 0 warnings.
```

### 5.3 Hygiene Audit (`sorry`, `admit`, `native_decide`, custom `axiom`)

Across all 6 files (`16,258` lines total):
- `sorry`: `0` occurrences in proof/code (`6` docstring mentions of `"Zero sorry, zero native_decide, strictly [propext, Classical.choice, Quot.sound]."`)
- `admit`: `0`
- `native_decide`: `0` in proof/code
- custom `axiom`: `0`
- Module headers: `module` + `public import` + `@[expose] public section` on all 6 files.

### 5.4 Exhaustive `#print axioms` + `Lean.collectAxioms` Audit (All 19 Flagship Endpoints & All 4,853 Theorems)

```text
'LonelyRunner.StagedCellsW17Quartic12.lonelyRunnerPosInt_W17Quartic_11_P_quartic_baseLcm_p_gt_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic12.lonelyRunnerPosInt_W17Quartic_11_P_quartic_baseLcm_B47' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic12.lonelyRunnerPosInt_W17Quartic_11_P_quartic_baseLcm_B137' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic13.lonelyRunnerPosInt_W17Quartic_12_G_quartic_baseLcm_p_gt_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic13.lonelyRunnerPosInt_W17Quartic_12_G_quartic_baseLcm_B157' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic13.lonelyRunnerPosInt_W17Quartic_12_G_quartic_baseLcm_B167' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic14.lonelyRunnerPosInt_W17Quartic_13_G_quartic_baseLcm_p_gt_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic14.lonelyRunnerPosInt_W17Quartic_13_G_quartic_baseLcm_B191' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic15.lonelyRunnerPosInt_W17Quartic_14_G_quartic_baseLcm_p_gt_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic15.lonelyRunnerPosInt_W17Quartic_14_G_quartic_baseLcm_p_ge_191' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic15.lonelyRunnerPosInt_W17Quartic_14_G_quartic_baseLcm_B211' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic16.lonelyRunnerPosInt_W17Quartic_15_G_quartic_baseLcm_p_gt_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic16.lonelyRunnerPosInt_W17Quartic_15_G_quartic_baseLcm_p_ge_181' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic16.lonelyRunnerPosInt_W17Quartic_15_G_quartic_baseLcm_p_ge_191' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic16.rank4_tierB_log_bound_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic17.lonelyRunnerPosInt_W17Quartic_16_G_quartic_baseLcm_p_gt_17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic17.lonelyRunnerPosInt_W17Quartic_16_G_quartic_baseLcm_p_ge_211' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic17.lonelyRunnerPosInt_W17Quartic_16_G_quartic_baseLcm_p_ge_257' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LonelyRunner.StagedCellsW17Quartic17.rank4_tierB_log_bound_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
AUDIT LonelyRunner.Sieve.StagedCellsW17Quartic12: theorems=207 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
AUDIT LonelyRunner.Sieve.StagedCellsW17Quartic13: theorems=627 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
AUDIT LonelyRunner.Sieve.StagedCellsW17Quartic14: theorems=301 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
AUDIT LonelyRunner.Sieve.StagedCellsW17Quartic15: theorems=370 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
AUDIT LonelyRunner.Sieve.StagedCellsW17Quartic16: theorems=1428 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
AUDIT LonelyRunner.Sieve.StagedCellsW17Quartic17: theorems=1920 bad=0 axioms_union=[Quot.sound, Classical.choice, propext]
```
