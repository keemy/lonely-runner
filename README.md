# Lonely Runner Conjecture — Lean 4 & High-Performance Sieve Framework

A formal **Lean 4** (`v4.37.0-rc1`) and high-performance **Rust / SIMD / GPU** (ARM64 NEON, x86-64 AVX2, Apple Metal, NVIDIA CUDA `sm_120` & `sm_86`) framework for proving instances of the **Lonely Runner Conjecture** and pushing the provable sieve frontier through `k = 21`.

> **Indexing convention:** Throughout this repository, `LonelyRunnerConjecture k` denotes **`k` total runners** (`n = k - 1` moving speeds, loneliness gap `≥ 1/k`). Papers that index by moving runners `k_paper` correspond to Lean `n = k - 1`.

---

## Proof Progress (`k ≤ 21`)

Analytic `log B` (**100%-sound pure-kernel `StagedCellsW17Sound{12..17}`** and **Wave N2 `StagedCellsN2Delta{18..21}`** — ZERO `hcell`, ZERO `hcone`, ZERO `sorry`; pure-kernel `StagedCellsW17Sound{18..21}` `483.30 / 560.78 / 644.60 / 738.10` also retained with zero `native_decide`; **Track `G` ONLY for `k ≥ 13`**, `k ≤ 12` Track `P`) is tracked strictly separately from `+PP` (`PrimePowerGateHigh`) and `+Cherry` (live closed low primes) bonus nats. ETAs reflect deployed **Campaign F Wave F2** (`41e198c`, `+19%` over `7f7e327`, `3.37×` `sm_120` / `3.07×` `sm_86` cumulative) + `b038fb1` divisible-prime CEGAR SAT lifting on the expanded **5-PC GPU fleet** (`cafe-1..4` + `office-1`, alongside **3-PC reference**). *(Full tables & benchmarks: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md), [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md), [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md).)*

| `k` (`n`) | Status in This Repo | Analytic `log B` (Active Best) | `+PP` / `+Cherry` (Closed) | **Eff. Floor** | Tight-Lift / **5-PC (3-PC ref) `@ 95%` ETA (`41e198c` F2)** | Primary Module / Proof Bundle |
|---:|---|---:|---|---:|---|---|
| **≤ 6** (`≤ 5`) | **Proved in Lean 4** *(pure kernel)* | — | — | — | — | `SmallCases.lean`, `SixRunners.lean` |
| **7–11** (`6–10`) | **Proved in Lean 4** *(`CoverChecker` / `FastSieve` shards)* | `33.37`–`137.51` | — | `27.33`–`127.28` | — | `SevenRunners.lean`–`ElevenRunners.lean` |
| **12** (`11`) | **Standardized `StandardW17` + full-stack v2 bundle** *(Track `P`, `d682678`)* | **`166.28`** (`P`) | `+5.69` / — | `150.36` | `Q₀ = 505` *(exact min)* | `StandardW17.lean`, `TwelveRunnersW17.lean`, `StagedCellsW17Sound12.lean`, [`proof_bundles/k12`](proof_bundles/k12) |
| **13** (`12`) | **Standardized `StandardW17` + full-stack v2 bundle** *(`d682678`; ROI `12.3s`)* | **`205.42`** (`G`) | `+5.86` / `+60.33` | `126.44` | Prime `k` (`TightOrbit`) | `StandardW17.lean`, `ThirteenRunnersW17.lean`, `StagedCellsW17Sound13.lean`, [`proof_bundles/k13`](proof_bundles/k13) |
| **14** (`13`) | **Standardized `StandardW17` + full-stack v2 bundle** *(`d682678`; ROI `82.7s`)* | **`251.62`** (`G`) | — / `+13.76` | `225.07` | **`Q₀ = 771`** *(exact min)* | `StandardW17.lean`, `FourteenRunnersW17.lean`, `StagedCellsW17Sound14.lean`, [`proof_bundles/k14`](proof_bundles/k14) |
| **15** (`14`) | **Standardized `StandardW17` + full-stack v2 bundle** *(`d682678`; ROI `4.94m`)* | **`301.68`** (`G`) | `+3.89` / `+49.44` | `235.56` | **`Q₀ = 901`** *(exact min)* | `StandardW17.lean`, `FifteenRunnersW17.lean`, `StagedCellsW17Sound15.lean`, [`proof_bundles/k15`](proof_bundles/k15) |
| **16** (`15`) | **Standardized `StandardW17` + full-stack v2 bundle** *(`d682678`, NO GAP)* | **`356.83`** (`G`) | — / `+9.94` | `333.40` | `Q₀ = 881` *(exact min)* | `StandardW17.lean`, `SixteenRunnersW17.lean`, `StagedCellsW17Sound16.lean`, [`proof_bundles/k16`](proof_bundles/k16) |
| **17** (`16`) | **Standardized `StandardW17` + full-stack v2 bundle** *(`490eebc`; `5` cherries closed)* | **`421.02`** (`G`) | `+6.30` / `+18.93` | `379.47` | Prime `k` · **`~40m`** (`~1.2h`) hyb / **`~2.3h`** (`~3.8h`) safe | `StandardW17.lean`, `SeventeenRunnersW17.lean`, `StagedCellsW17Sound17.lean`, [`proof_bundles/k17`](proof_bundles/k17) |
| **18** (`17`) | **Proved end-to-end in Lean 4** *(Wave N2 `466.50` + `76p + 529 = 23²`, `2,650` sh, `0` surv, `NO GAP`)* | **`466.50`** (`N2`) | `+3.14` (`529`) / `+19.24` | `427.80` | `Q₀ = 1621` · **COMPLETE** (`14/14 SHA256SUMS OK`) | **`EighteenRunnersN2.lean`**, `StagedCellsN2Delta18.lean`, [`proof_bundles/k18`](proof_bundles/k18) |
| **19** (`18`) | **Active on 5-PC fleet** *(Wave N2 **`532.90`** + **`D_512`** retires `p = 661` via closed `512 = 2⁹`, **`89p`, `p_max = 659`**; pure `90p, p_max = 661` intact; `PlannedCerts` PASS)* | **`532.90`** (`N2`) | `+3.47` (`512`) / `+19.57` | `490.59` | Prime `k` (`Q₀ = 325`) · **`k19_fs_hyb` live** (`9559b6a` `lr_hybrid` Wave 13) | `StagedCellsN2Delta19.lean` (`_532_d512`, `_532`), `GenumCapsN2_K19_529.lean`, `SpecConeV5R6K19.lean`, `PlannedCerts.lean` |
| **20** (`19`) | **Open frontier** *(Wave N2 **`611.50`** `-3.45` vs `614.95`, retires `719` via `529 = 23²`, `6` cherries `{29,31,37,59,73,79}` closed)* | **`611.50`** (`N2`) | `+3.14` (`529`) / **`+23.15`** | `569.08` | `Q₀ = 457` (`DyadicDoublingTwoStep`) · `103p` (`p_max = 709`, `log = 611.513`) | `StagedCellsN2Delta20.lean` (`_611`), `GenumCapsN2_K20_611.lean`, `SpecConeV5R6K20.lean` |
| **21** (`20`) | **Open frontier** *(Wave N2 **`705.25`** `-3.63` vs `708.88`, retires `829` via `667 = 23*29`, `{31,37,41}` closed)* | **`705.25`** (`N2`) | opt. / `+10.76` | `675.22` | `Q₀ = 457` (`DyadicDoublingTwoStep`) · `115p + 667` (`p_max = 827`, `log = 705.296`) | `StagedCellsN2Delta21.lean` (`_705`), `GenumCapsN2_K21_702.lean`, `SpecConeV5R6K21.lean` |

- **End-to-End `k ≤ 18` Proof & Wave N2 `StagedCellsN2Delta{18..21}` (`466.50 / 532.90 (+D_512) / 611.50 / 705.25`):** **`LonelyRunner/EighteenRunnersN2.lean`** proves `lonelyRunnerConjecture_le_18_N2` (`∀ k ≤ 18`, `0` `sorry`, `0` warnings) chained from `StandardW17` through the audited [`proof_bundles/k18`](proof_bundles/k18) bundle (`76` primes + `529 = 23²`, `2,650` shards, `0` survivors). Wave N2 (`QuarticN2Kernel` + `QuarticStage0Boost` + `RelationCapsSpecConeV5` + `SpecConeV5R6Hi` + `SpecConeV5R6K19` + `SpecConeV5R6K20` + `SpecConeV5R6K21` + `GenumCapsN2*` + `RelationCapsFifthRow` + `QuarticCertCodec`, synthesized by our zero-dependency pure-Rust `tools/n2synth/` with `5.5×` speedup, wide cell merging, telescoping `stage1_ge`, failure-memoization, `u128` `gp` widening, `--d512`, and fixed `RppSubCache`) pushes certified `k = 18..21` analytic `log B` down to **`466.50 / 532.90 (+D_512) / 611.50 / 705.25`** (**`-16.80` to `-33.10` nats** below pure-kernel `StagedCellsW17Sound{18..21}` and **`-30.26` to `-46.93` nats** below `W15Sharp`), retiring top primes **`661`** (`k = 19` via `D_512` + closed `512 = 2⁹`, `89p, p_max = 659`), **`719`** (`k = 20` via `529 = 23²`, `103p, p_max = 709`), and **`829`** (`k = 21` via `667 = 23*29`, `115p + 667, p_max = 827`), paired with pure-kernel `DyadicDoubling.lean` / `DyadicDoublingCerts.lean` (`122` closures) + `DyadicDoublingTwoStep.lean` (`36/36` closures, lowering tight-lift `Q₀` to `457`/`651`), `PlannedCerts.lean` + `scripts/check_fleet_plan_lean.py` pre-flight verification, `lr-solver` `d449c94` (`S1` `1.448×` `sm_120` on `k = 20 nw12`), and 13 stacked `lr_hybrid` algo+CUDA waves (`9559b6a`, saturated `sm_120` optimum deployed live on all 5 GPU PCs). Pure-kernel zero-`native_decide` `StagedCellsW17Sound{12..21}` and standardized `LonelyRunner/StandardW17.lean` (`k ≤ 17`, `lonelyRunnerConjecture_le_17_W17`) remain intact alongside `FrontierW17Template.lean`.
- **Deployed Solver Stack (`41e198c` Campaign F2 + `b038fb1` CEGAR SAT Lift + `a8093aa`) & Expanded 5-PC GPU Fleet + Sailbox CPU Burst (`cafe-1..4` RTX 5060 Ti `sm_120` + `office-1` RTX 3070 Ti `sm_86`, `~4.73×–4.82×` single RTX 5060 Ti):**
  - **`lr-solver`** (`41e198c`, Campaign F Wave F2 on top of Campaign E `7f7e327`): **`1.190×` wall_sum / `1.191×` wall_gm** (`9.556s` vs `11.374s`, **`3.37×` cumulative** vs `c8cc88d`, `0 B` spills, `32w/SM nw14` & `30w/SM nw16`) on `cafe-1..4` `sm_120`, and **`1.177×` wall_sum** (`13.246s`, **`3.07×` cumulative**) on `office-1` `sm_86`, plus **`b038fb1`** in-process divisible-prime CEGAR SAT lifting (`c ∣ q_old`, `>30×` speedup closing `k = 18 p = 625` in `8.22h` 1-GPU sum). Verified `100/100` local + `94/94` CUDA tests PASS and bit-exact 128-bit `l1_hash` `--parity`.
  - **`lr_hybrid --gpu`** (`41e198c` F2 microarch pass: `20.55 M/s` `sm_120` [`1.16×`] / `19.27 M/s` `sm_86` [`1.46×`], `REDUX` warp ops, two-kernel `cov2` + streaming census-lift) + **Concrete-`Q`** lower the prime floor to `p ≥ 127/131` (`~2.7×–3.0×` faster than `Safe p ≥ 211`).
  - **`lr_tree_pure`** (`fb3e42c` coupled-`WShift` + `a8093aa` `--e1-shard`) + **Sailbox CPU-only burst** (`tools/fleet/sail_runner.py`, ephemeral `--no-network` `8`-vCPU boxes) closed **every high-ROI `GO` cherry across `k = 17..21`**: `k = 17 {47, 59, 67}`, `k = 18 {53, 67, 71}`, `k = 19 {53, 71, 73}`, **`k = 20 {59, 73, 79}`**, and **`k = 21 {31, 37}`** (`0` bad survivors across all closed cherries).
- **Tamper-evident full-stack proof bundles (`lr-proof-bundle-v2`):** Complete audited multi-engine (`lr-solver` + `hybrid` + `tree-pure` + `pp_gates`) bundles for **`proof_bundles/{k12..k17}`** (`d682678`, `490eebc`) plus **`proof_bundles/pp_gates/`**, each carrying 128-bit additive `total_l1_hash`, `SHA256SUMS`, `inputs/*`, standalone `repro/verify_bundle.py`, and scalar `--ref-cpu` replay verification.

---

## Architecture

- **`LonelyRunner/`** — Top-level `LonelyRunnerConjecture k` statements (`Basic.lean`, `Reductions.lean`, `SmallCases.lean`, `SixRunners.lean`–`ElevenRunners.lean`, standardized `TwelveRunnersW17.lean`–`SeventeenRunnersW17.lean`, unified **`StandardW17.lean`**, and drop-in **`FrontierW17Template.lean`**).
- **`LonelyRunner/Sieve/` & `LonelyRunner/Genum/`** — Formalized Rosenfeld / `W`-sliced `R++` sieve stack:
  - Analytic geometry, Wave N2 kernel & codec: `FlagGeometry.lean`, `GcdShiftGen.lean`, `LemmaWPlus.lean`, `FlagDispatch.lean`, `PddWaste.lean`, `RppWSlice.lean`, `SchurShapeW.lean`, `QuarticSharpCore.lean`, `ColoopLambdaShift.lean`, `QuarticColoopBridge.lean`, `QuarticFlagDispatch.lean`, `QuarticFlagDispatchExt.lean`, `QuarticIgnitionBridge.lean`, `QuarticN2Kernel.lean`, `QuarticStage0Boost.lean`, `QuarticCertCodec.lean`, `Voronoi2DPooling.lean`, `Hkz3Pooling.lean`.
  - Relation-rank caps & certified tables: `RelationCaps*.lean`, `RelationCapsSpecConeV3.lean`, `RelationCapsSpecConeV5.lean`, `SpecConeSound.lean`, `GenumCaps*.lean`, `GenumCapsDeg2Low.lean`, `GenumCapsW15R6.lean`, `GenumCapsW16HighR6.lean`, `GenumCapsN2.lean`, `FastGenum*.lean`, `GenumVerified*.lean`, **`StagedCellsW17Sound{12..21}.lean`**, **`StagedCellsN2Delta{18..21}.lean`** (`CertData{18..21}/*.cert`).
  - Divisibility gates & tight-lift closures: `PrimeGate.lean`, `PrimePowerGate.lean`, `PrimePowerGateHigh.lean`, `RustTrustV2.lean`, `TightOrbit*.lean`, `ConcreteQCertsK*.lean`, `CompositeTight{Orbit,Base,Low,RUP,K14,K15,K18,K20,K21,Bridge}.lean`.
- **`tools/solver/`** — High-performance Rust cover/lift sieve engines (`lr-solver`, `lr_hybrid`, `lr_tree_pure`) supporting primes up to `p ≤ 1281` (`640`-bit `BitSet10`), ARM64 NEON, x86-64 AVX2, Apple Metal (`metal/`, `F_A_top3_rtv` + `CPU_WARM_W`), and NVIDIA CUDA `sm_120`/`sm_86` (`cuda/`, Campaign F2 `41e198c` zero-spill `32w/SM` `nw14` & `30w/SM` `nw16`, `LogCDFS`, `WREG_BALLOT`, `SPARSE_V4/T4`, WDDM `ZC_OUT`, `P18+P19(inc_cvu)+CAND8` CPU prefix, lock-free `CPU_WARM_W`, `hybrid_dfs.cu` `REDUX` warp ops), with orderly generation (`O3/O4/O5`), weighted-gain pruning, coupled multi-divisor dyadic `WShift` + `--e1-shard`, `LR_DOM3`, `LR_SAT_JOINT` + `b038fb1` divisible-prime CEGAR SAT lifter (`c ∣ q_old`), simultaneous CPU+GPU work-stealing, and order-independent 128-bit additive `l1_hash`.
- **`tools/wbounds/`** (`lr-wbounds`) — Pure-`std` Rust builder and exact-rational verifier for `W`-sliced `R++`, `SchurShapeW`, `RelationCaps` (`--spec-cone`), `pick-primes`, and Stage-2 `PB → PD` certificates.
- **`tools/genum/`** (`lr-genum-v2.1.0`) — Accelerated odd-ternary relation-lattice enumerator and Theorem K / deg-2 & deg-3 Putinar SOS refuter backing `GenumCaps*.lean`.
- **`tools/fleet/`** — SQLite + HTTP shard & `PrimePowerGate` queue (`server.py`), CPU+GPU worker (`worker.py`), Sailbox CPU-only burst pull-proxy (`sail_runner.py`, `SAILBOX_FLEET.md`), minimal scalar `--ref-cpu` replay auditor (`audit.py`), `lr-proof-bundle-v2` exporter/verifier (`make_bundle.py`, `verify_bundle.py`), Windows setup guide (`WINDOWS_SETUP.md`), and cluster benchmarks & `k = 17..21` ETAs (`BENCHMARK.md`).
- **`proof_bundles/`** — Verified self-contained `lr-proof-bundle-v2` packages for `k = 12..17` and `12` `pp_gates/` bundles.

---

## Trust Boundaries & Axiom Hygiene

| Layer | Trust / Axiom Footprint | Scope |
|---|---|---|
| **Pure-kernel Lean 4** | Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` `hcell`, `0` `hcone`) | All 100%-sound `W`-sliced quartic & Wave N2 geometry/ignition/codec soundness (`QuarticSharpCore`, `ColoopLambdaShift`, `QuarticColoopBridge`, `QuarticFlagDispatchExt`, `QuarticIgnitionBridge`, `QuarticN2Kernel`, `QuarticStage0Boost`, `QuarticCertCodec`, `SpecConeSound`, `RelationCapsSpecConeV5`, `StagedCellsW17Sound{12..21}`, `Voronoi2DPooling`, `Hkz3Pooling`), all prime-power gates (`PrimePowerGate`, `PrimePowerGateHigh`), all `ConcreteQCertsK*`, and all composite tight-lift closures (`CompositeTight*`). |
| **Wave N2 compact certificates** | `[propext, Classical.choice, Quot.sound]` + `Lean.ofReduceBool` (`native_decide`) | `StagedCellsN2Delta{18..21}` (`466.50 / 532.90 (+D_512) / 611.50 / 705.25`): compact `include_str` `.cert` blobs (`CertData{18,19_532,19_532_d512,20_611,21_705}/*.cert`) verified by `native_decide` through pure-kernel `QuarticCertCodec` soundness (`0` `sorry`, `0` `hcell`, `0` `hcone`). |
| **Track `G` relation caps** | `GenumVerified*` (`Lean.ofReduceBool`) / `GenumCaps.HasRelationCellCaps` | `GenumVerified` (`32/32` `k=19 SetI`, `35/35` `k=20`, `39/39` `k=21`) and `GenumVerifiedLow` (`n = 11..16`); `GenumCapsDeg2Low` / `GenumCapsW15R6` / `GenumCapsW16HighR6` / `GenumCapsN2` (18/18 verified cells) audited via `lr-genum` + `rfl` table checks (`k = 12` Track `P` requires ZERO `HasRelationCellCaps`). |
| **Lean `native_decide` shards** | `Lean.ofReduceBool` | `k = 7..11` (`CoverChecker` / `FastSieve` shards) and `LonelyRunner/Genum/{Orbits*,Shards*}`. |
| **External Rust sieve bridge** | Uniform `RustTrustV2` (`rustEmptyLogV2_sound`, `rustTightLogV2_sound`, `rustTightLiftLogV2_sound`, `rustPrimePowEmptyLogV2_sound`) | `StandardW17.lean` (`k = 12..17`), `FrontierW17Template.lean` (`k = 18..21`), and audited v2 proof bundles (`proof_bundles/{k12..k17}`, `pp_gates/`), independently verified via `SHA256SUMS` + 128-bit `l1_hash` + minimal scalar `--ref-cpu` replays. |

---

## Quick Start

### Verify Proof Bundles (`lr-proof-bundle-v2`)
```bash
# Offline integrity + 90-digit ln(D) >= B + shard partition + 128-bit l1_hash check
for b in k12 k13 k14 k15 k16 k17 pp_gates/k17_289; do
  (cd "proof_bundles/$b" && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)
done

# Live minimal scalar CPU replay (--ref-cpu) against lr-solver
python3 tools/fleet/verify_bundle.py proof_bundles/k17 --replay 2 --ref-cpu
```

### Verify Lean 4 Modules
Target specific modules rather than bare `lake build LonelyRunner` (which rechecks `native_decide` shards in `EightRunners` / `ElevenRunners`):

```bash
# Standardized 100%-sound k <= 17 chain + k = 18..21 frontier template
lake build LonelyRunner.StandardW17 LonelyRunner.FrontierW17Template

# Wave N2 compact frontier bounds (k = 18..21: 466.50 / 532.90 / 611.50 / 705.25) + k <= 18 proof
lake build LonelyRunner.EighteenRunnersN2 LonelyRunner.Sieve.PlannedCerts \
  LonelyRunner.Sieve.DyadicDoublingCerts LonelyRunner.Sieve.DyadicDoublingTwoStep \
  LonelyRunner.Sieve.StagedCellsN2Delta18 LonelyRunner.Sieve.StagedCellsN2Delta19 \
  LonelyRunner.Sieve.StagedCellsN2Delta20 LonelyRunner.Sieve.StagedCellsN2Delta21

# 100%-sound pure-kernel StagedCellsW17Sound baseline bounds (k = 18..21, zero native_decide)
lake build LonelyRunner.Sieve.QuarticIgnitionBridge LonelyRunner.Sieve.SpecConeSound \
  LonelyRunner.Sieve.StagedCellsW17Sound18 LonelyRunner.Sieve.StagedCellsW17Sound19 \
  LonelyRunner.Sieve.StagedCellsW17Sound20 LonelyRunner.Sieve.StagedCellsW17Sound21
```

### Build & Test Rust Tools
```bash
# Sieve solver (Apple Silicon / Metal GPU default on macOS; add --features cuda on NVIDIA)
cargo test --release --manifest-path tools/solver/Cargo.toml
./tools/solver/target/release/lr-solver bench k12

# W-sliced geometry bound builder & exact-rational verifier
cargo test --release --manifest-path tools/wbounds/Cargo.toml

# Relation-lattice enumerator (lr-genum-v2.1.0)
cargo test --release --manifest-path tools/genum/Cargo.toml
```

---

## Documentation & References

- **Master bounds, prime lists, and verification status:** [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md)
- **Cluster benchmarks, deployed `7f7e327` throughput, & Track `G` 5-PC/3-PC ETAs:** [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md)
- **Sailbox CPU-only burst runbook:** [`tools/fleet/SAILBOX_FLEET.md`](tools/fleet/SAILBOX_FLEET.md)
- **Cherry & prime-power master report & matrix (`k = 12..21`):** [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md)
- **100%-sound `StagedCellsW17Sound{12..21}` audit & reports:** [`ideas/AUDIT_sound_w17_bounds.md`](ideas/AUDIT_sound_w17_bounds.md), [`ideas/RESULTS_w17_sound_k18.md`](ideas/RESULTS_w17_sound_k18.md), [`ideas/RESULTS_w17_sound_k19.md`](ideas/RESULTS_w17_sound_k19.md), [`ideas/RESULTS_w17_sound_k20_21.md`](ideas/RESULTS_w17_sound_k20_21.md)
- **Campaign F2 (`41e198c` `+19%`), Campaign E (`7f7e327` `+39%`–`+48%`), & Campaign B/C solver speedup closeouts:** [`ideas/RESULTS_f2_solver_20pct.md`](ideas/RESULTS_f2_solver_20pct.md), [`ideas/RESULTS_e2_solver_20pct.md`](ideas/RESULTS_e2_solver_20pct.md), & [`ideas/RESULTS_solver_speedup_1_5x.md`](ideas/RESULTS_solver_speedup_1_5x.md)
- **Engineering handoff & conventions:** [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md)
- **Windows CUDA/AVX2 fleet setup:** [`tools/fleet/WINDOWS_SETUP.md`](tools/fleet/WINDOWS_SETUP.md)

### Attribution
The prime-divisibility sieve framework builds on **Matthieu Rosenfeld** (*The Lonely Runner Conjecture holds for eight runners*, `arXiv:2509.14111`, and `k = 9`, `arXiv:2512.01912`), **Tanupat Trakulthongchai** (staged cover lifting for `k = 9, 10`, *Nine and ten lonely runners*, *Electron. J. Combin.* 33(2) P2.46, `arXiv:2511.22427`), **Touch Sungkawichai & Tanupat Trakulthongchai** (unit-orbit symmetry and tight-orbit polynomial elimination for `k = 11–13`, *Eleven, twelve, and thirteen lonely runners*, `arXiv:2604.23906`), **Jaan Allikvere** (`k = 14–16`, `arXiv:2609.02604`, Zenodo [`10.5281/zenodo.23304361`](https://doi.org/10.5281/zenodo.23304361)), and **William Toner** (`k = 17`, Zenodo [`10.5281/zenodo.23552885`](https://doi.org/10.5281/zenodo.23552885)). The `W`-sliced `R++` geometry, `PddWaste` p-adic bonus, `SchurShapeW`, `RelationCaps` / Theorem K Bernstein refutation, `tools/genum` relation enumeration, and composite tight-lift `interval_model` framework are adapted from **David H. Silver's** MIT-licensed [`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner) (`k = 18`: Zenodo [`10.5281/zenodo.24662550`](https://doi.org/10.5281/zenodo.24662550); `k = 19`: Zenodo [`10.5281/zenodo.24822932`](https://doi.org/10.5281/zenodo.24822932)).
