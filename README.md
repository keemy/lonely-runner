# Lonely Runner Conjecture — Lean 4 & High-Performance Sieve Framework

A formal **Lean 4** (`v4.37.0-rc1`) and high-performance **Rust / SIMD / GPU** (ARM64 NEON, x86-64 AVX2, Apple Metal, NVIDIA CUDA `sm_120` & `sm_86`) framework for proving instances of the **Lonely Runner Conjecture** and pushing the provable sieve frontier through `k = 21`.

> **Indexing convention:** Throughout this repository, `LonelyRunnerConjecture k` denotes **`k` total runners** (`n = k - 1` moving speeds, loneliness gap `≥ 1/k`). Papers that index by moving runners `k_paper` correspond to Lean `n = k - 1`.

---

## Proof Progress (`k ≤ 21`)

Analytic `log B` (**100%-sound `StagedCellsW17Sound{12..21}`**, ZERO `hcell`, ZERO `hcone`, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`; **Track `G` ONLY for `k ≥ 13`**, `k ≤ 12` Track `P`) is tracked strictly separately from `+PP` (`PrimePowerGateHigh`) and `+Cherry` (live closed low primes) bonus nats. ETAs reflect deployed Campaign E (`7f7e327`, `+39%`–`+48%`) on the expanded **5-PC GPU fleet** (`cafe-1..4` + `office-1`, alongside **3-PC reference**). *(Full tables & benchmarks: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md), [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md), [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md).)*

| `k` (`n`) | Status in This Repo | Analytic `log B` (`W17Sound`) | `+PP` / `+Cherry` (Closed) | **Eff. Floor** | Tight-Lift / **5-PC (3-PC ref) `@ 95%` ETA (`7f7e327`)** | Primary Module / Proof Bundle |
|---:|---|---:|---|---:|---|---|
| **≤ 6** (`≤ 5`) | **Proved in Lean 4** *(pure kernel)* | — | — | — | — | `SmallCases.lean`, `SixRunners.lean` |
| **7–11** (`6–10`) | **Proved in Lean 4** *(`CoverChecker` / `FastSieve` shards)* | `33.37`–`137.51` | — | `27.33`–`127.28` | — | `SevenRunners.lean`–`ElevenRunners.lean` |
| **12** (`11`) | **Standardized `StandardW17` + v2 bundle** *(Track `P`, `33/34p`)* | **`166.28`** (`P`) | `+5.69` / — | `150.36` | `Q₀ = 505` *(exact min)* | `StandardW17.lean`, `TwelveRunnersW17.lean`, `StagedCellsW17Sound12.lean`, [`proof_bundles/k12`](proof_bundles/k12) |
| **13** (`12`) | **Standardized `StandardW17` + v2 bundle** *(`36/37p`; ROI `12.3s`)* | **`205.42`** (`G`) | `+5.86` / `+60.33` | `126.44` | Prime `k` (`TightOrbit`) | `StandardW17.lean`, `ThirteenRunnersW17.lean`, `StagedCellsW17Sound13.lean`, [`proof_bundles/k13`](proof_bundles/k13) |
| **14** (`13`) | **Standardized `StandardW17` + v2 bundle** *(`45/46p`; ROI `82.7s`)* | **`251.62`** (`G`) | — / `+13.76` | `225.07` | **`Q₀ = 771`** *(exact min)* | `StandardW17.lean`, `FourteenRunnersW17.lean`, `StagedCellsW17Sound14.lean`, [`proof_bundles/k14`](proof_bundles/k14) |
| **15** (`14`) | **Standardized `StandardW17` + v2 bundle** *(`51/52p`; ROI `4.94m`)* | **`301.68`** (`G`) | `+3.89` / `+49.44` | `235.56` | **`Q₀ = 901`** *(exact min)* | `StandardW17.lean`, `FifteenRunnersW17.lean`, `StagedCellsW17Sound15.lean`, [`proof_bundles/k15`](proof_bundles/k15) |
| **16** (`15`) | **Standardized `StandardW17` + v2 bundle** *(`59/62p`, NO GAP)* | **`356.83`** (`G`) | — / `+9.94` | `333.40` | `Q₀ = 881` *(exact min)* | `StandardW17.lean`, `SixteenRunnersW17.lean`, `StagedCellsW17Sound16.lean`, [`proof_bundles/k16`](proof_bundles/k16) |
| **17** (`16`) | **Standardized `StandardW17` + v2 bundle** *(`68/71p + pp289`; `5` cherries closed)* | **`421.02`** (`G`) | `+6.30` / `+18.93` | `379.47` | Prime `k` · **`~48m`** (`~1.4h`) hyb / **`~2.7h`** (`~4.5h`) safe | `StandardW17.lean`, `SeventeenRunnersW17.lean`, `StagedCellsW17Sound17.lean`, [`proof_bundles/k17`](proof_bundles/k17) |
| **18** (`17`) | **Ready** *(W17Sound `-13.46` nats + high-PP + `{29,31,53,67,71}` closed)* | **`483.30`** (`G`) | `+24.59` / `+19.24` | `423.15` | `Q₀ = 1621` · **`~8.5h`** (`~14.5h`) hyb / **`~25.1h`** (`~42.8h`) safe | `StagedCellsW17Sound18.lean`, `FrontierW17Template.lean`, `ConcreteQCertsK18.lean` |
| **19** (`18`) | **Ready** *(W17Sound `-11.73` nats + high-PP + `{31,37,53,71,73}` closed; `67` active)* | **`560.78`** (`G`) | `+12.92` / `+19.57` | `509.03` | Prime `k` · **`~3.9d`** (`~6.8d`) hyb / **`~10.4d`** (`~18.4d`) safe | `StagedCellsW17Sound19.lean`, `FrontierW17Template.lean`, `PrimePowerGateHigh.lean` |
| **20** (`19`) | **Open frontier** *(W17Sound `-13.83` nats + high-PP + `{37,59}` closed; `73` at `511/512`)* | **`644.60`** (`G`) | `+24.70` / `+7.69` | `592.95` | `Q₀ = 1901` · **`~2.5 mo`** (`~4.3 mo`) hyb / **`~7.2 mo`** (`~1.02y`) safe | `StagedCellsW17Sound20.lean`, `FrontierW17Template.lean`, `ConcreteQCertsK20.lean` |
| **21** (`20`) | **Open frontier** *(W17Sound `-13.53` nats 0-TC uncut + high-PP + `{37,41}` closed)* | **`738.10`** (`G`) | `+29.59` / `+7.32` | `681.92` | `Q₀ = 7141` · **`~1.84y`** (`~3.10y`) hyb / **`~5.01y`** (`~8.43y`) safe | `StagedCellsW17Sound21.lean`, `FrontierW17Template.lean`, `CompositeTightK21.lean` |

- **100%-Sound Pure-Kernel `StagedCellsW17Sound{12..21}` & `StandardW17.lean` (`QuarticIgnitionBridge` + `QuarticFlagDispatchExt` + `SpecConeSound` + `RustTrustV2` + `FrontierW17Template`):** Replaces the superseded unsound `W17Quartic` certificates (which had the `effective_j = j + 1` bug) with 100%-sound pure-kernel certificates across all `k = 12..21` (`0` `hcell`, `0` `hcone`, `0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]` for all analytic bounds), cutting **`-9.49` to `-13.83` analytic nats** below `W15Sharp` (`-1` to `-2` top primes per endpoint). `LonelyRunner/StandardW17.lean` chains `k ≤ 17` (`lonelyRunnerConjecture_le_17_W17`) under the uniform `RustTrustV2` trust boundary, while `LonelyRunner/FrontierW17Template.lean` provides a ~30-line drop-in template for `k = 18..21`.
- **Deployed Solver Stack (`7f7e327` + `a8093aa`) & Expanded 5-PC GPU Fleet + Sailbox CPU Burst (`cafe-1..4` RTX 5060 Ti `sm_120` + `office-1` RTX 3070 Ti `sm_86`, `~4.73×–4.82×` single RTX 5060 Ti):**
  - **`lr-solver`** (`7f7e327`, Campaign E Wave E2 on top of `ded5d4b`): **`1.476×` wall_sum / `1.485×` wall_gm** (`11.087s` med / `11.142s` live) on `cafe-1` `sm_120`, **`1.390×`–`1.425×` wall_sum / `1.463×`–`1.512×` wall_gm** (`15.408s` med / `15.699s` live) on `office-1` `sm_86`, and **`1.105×` wall / `1.254×` GPU** (`28.637s`) on Apple M5 Max Metal (**`~2.91×`** `sm_120` / **`~2.61×–2.89×`** `sm_86` cumulative vs `c8cc88d`), with `0` CUDA regressions, `99/99` local + `93/93` CUDA tests PASS, and **`32/32 PASS`** bit-exact 128-bit `l1_hash` `--parity`.
  - **`lr_hybrid --gpu`** (`sm_120`/`sm_86`, two-kernel `cov2` + streaming census-lift, `100.000%` GPU Kernel-2 closure) + **Concrete-`Q`** lower the prime floor to `p ≥ 127/131` (`~2.7×–3.0×` faster than `Safe p ≥ 211`).
  - **`lr_tree_pure`** (`fb3e42c` coupled-`WShift` + `a8093aa` `--e1-shard`) + **Sailbox CPU-only burst** (`tools/fleet/sail_runner.py`, ephemeral `--no-network` `8`-vCPU boxes) closed **`k = 17 {47, 59, 67}`**, **`k = 18 {53, 67, 71}`**, **`k = 19 {53, 71, 73}`**, **`k = 20 {59}`** (with `p = 73` at `511/512`), and **`k = 21 {37}`** (`0` bad survivors across all closed cherries).
- **Tamper-evident proof bundles (`lr-proof-bundle-v2`):** Complete audited bundles for **`proof_bundles/{k12..k17}`** plus **`12` `proof_bundles/pp_gates/`** bundles, each carrying 128-bit additive `total_l1_hash`, `SHA256SUMS`, `inputs/*`, standalone `repro/verify_bundle.py`, and scalar `--ref-cpu` replay verification.

---

## Architecture

- **`LonelyRunner/`** — Top-level `LonelyRunnerConjecture k` statements (`Basic.lean`, `Reductions.lean`, `SmallCases.lean`, `SixRunners.lean`–`ElevenRunners.lean`, standardized `TwelveRunnersW17.lean`–`SeventeenRunnersW17.lean`, unified **`StandardW17.lean`**, and drop-in **`FrontierW17Template.lean`**).
- **`LonelyRunner/Sieve/` & `LonelyRunner/Genum/`** — Formalized Rosenfeld / `W`-sliced `R++` sieve stack:
  - Analytic geometry & pooling: `FlagGeometry.lean`, `GcdShiftGen.lean`, `LemmaWPlus.lean`, `FlagDispatch.lean`, `PddWaste.lean`, `RppWSlice.lean`, `SchurShapeW.lean`, `QuarticSharpCore.lean`, `ColoopLambdaShift.lean`, `QuarticColoopBridge.lean`, `QuarticFlagDispatch.lean`, `QuarticFlagDispatchExt.lean`, `QuarticIgnitionBridge.lean`, `Voronoi2DPooling.lean`, `Hkz3Pooling.lean`.
  - Relation-rank caps & certified tables: `RelationCaps*.lean`, `RelationCapsSpecConeV3.lean`, `SpecConeSound.lean`, `GenumCaps*.lean`, `GenumCapsDeg2Low.lean`, `GenumCapsW15R6.lean`, `GenumCapsW16HighR6.lean`, `FastGenum*.lean`, `GenumVerified*.lean`, **`StagedCellsW17Sound{12..21}.lean`**.
  - Divisibility gates & tight-lift closures: `PrimeGate.lean`, `PrimePowerGate.lean`, `PrimePowerGateHigh.lean`, `RustTrustV2.lean`, `TightOrbit*.lean`, `ConcreteQCertsK*.lean`, `CompositeTight{Orbit,Base,Low,RUP,K14,K15,K18,K20,K21,Bridge}.lean`.
- **`tools/solver/`** — High-performance Rust cover/lift sieve engines (`lr-solver`, `lr_hybrid`, `lr_tree_pure`) supporting primes up to `p ≤ 1281` (`640`-bit `BitSet10`), ARM64 NEON, x86-64 AVX2, Apple Metal (`metal/`, `F_A_top3_rtv` + `CPU_WARM_W`), and NVIDIA CUDA `sm_120`/`sm_86` (`cuda/`, Campaign E `7f7e327` `LogCDFS` + `32w/SM` `sm_120` & `28w/SM` `sm_86`, `WREG_BALLOT`, `SPARSE_V4/T4`, WDDM `ZC_OUT`, `P18+P19(inc_cvu)+CAND8` CPU prefix, lock-free `CPU_WARM_W`, `hybrid_dfs.cu`), with orderly generation (`O3/O4/O5`), weighted-gain pruning, coupled multi-divisor dyadic `WShift` + `--e1-shard`, `LR_DOM3`, `LR_SAT_JOINT`, simultaneous CPU+GPU work-stealing, and order-independent 128-bit additive `l1_hash`.
- **`tools/wbounds/`** (`lr-wbounds`) — Pure-`std` Rust builder and exact-rational verifier for `W`-sliced `R++`, `SchurShapeW`, `RelationCaps` (`--spec-cone`), `pick-primes`, and Stage-2 `PB → PD` certificates.
- **`tools/genum/`** (`lr-genum-v2.1.0`) — Accelerated odd-ternary relation-lattice enumerator and Theorem K / deg-2 & deg-3 Putinar SOS refuter backing `GenumCaps*.lean`.
- **`tools/fleet/`** — SQLite + HTTP shard & `PrimePowerGate` queue (`server.py`), CPU+GPU worker (`worker.py`), Sailbox CPU-only burst pull-proxy (`sail_runner.py`, `SAILBOX_FLEET.md`), minimal scalar `--ref-cpu` replay auditor (`audit.py`), `lr-proof-bundle-v2` exporter/verifier (`make_bundle.py`, `verify_bundle.py`), Windows setup guide (`WINDOWS_SETUP.md`), and cluster benchmarks & `k = 17..21` ETAs (`BENCHMARK.md`).
- **`proof_bundles/`** — Verified self-contained `lr-proof-bundle-v2` packages for `k = 12..17` and `12` `pp_gates/` bundles.

---

## Trust Boundaries & Axiom Hygiene

| Layer | Trust / Axiom Footprint | Scope |
|---|---|---|
| **Pure-kernel Lean 4** | Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` `hcell`, `0` `hcone`) | All 100%-sound `W`-sliced quartic geometry & ignition (`QuarticSharpCore`, `ColoopLambdaShift`, `QuarticColoopBridge`, `QuarticFlagDispatchExt`, `QuarticIgnitionBridge`, `SpecConeSound`, `StagedCellsW17Sound{12..21}`, `Voronoi2DPooling`, `Hkz3Pooling`), all prime-power gates (`PrimePowerGate`, `PrimePowerGateHigh`), all `ConcreteQCertsK*`, and all composite tight-lift closures (`CompositeTight*`). |
| **Track `G` relation caps** | `GenumVerified*` (`Lean.ofReduceBool`) / `GenumCaps.HasRelationCellCaps` | `GenumVerified` (`32/32` `k=19 SetI`, `35/35` `k=20`, `39/39` `k=21`) and `GenumVerifiedLow` (`n = 11..16`); `GenumCapsDeg2Low` / `GenumCapsW15R6` / `GenumCapsW16HighR6` audited via `lr-genum` + `rfl` table checks (`k = 12` Track `P` requires ZERO `HasRelationCellCaps`). |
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

# 100%-sound pure-kernel StagedCellsW17Sound frontier bounds (k = 18..21)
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
- **Cherry & prime-power justification matrix (`k = 12..21`):** [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md) & [`ideas/RESULTS_k20_hold_sail_probe.md`](ideas/RESULTS_k20_hold_sail_probe.md)
- **100%-sound `StagedCellsW17Sound{12..21}` audit & reports:** [`ideas/AUDIT_sound_w17_bounds.md`](ideas/AUDIT_sound_w17_bounds.md), [`ideas/RESULTS_w17_sound_k18.md`](ideas/RESULTS_w17_sound_k18.md), [`ideas/RESULTS_w17_sound_k19.md`](ideas/RESULTS_w17_sound_k19.md), [`ideas/RESULTS_w17_sound_k20_21.md`](ideas/RESULTS_w17_sound_k20_21.md)
- **Campaign E (`7f7e327` `+39%`–`+48%`) & Campaign B/C solver speedup closeouts:** [`ideas/RESULTS_e2_solver_20pct.md`](ideas/RESULTS_e2_solver_20pct.md) & [`ideas/RESULTS_solver_speedup_1_5x.md`](ideas/RESULTS_solver_speedup_1_5x.md)
- **Engineering handoff & conventions:** [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md)
- **Windows CUDA/AVX2 fleet setup:** [`tools/fleet/WINDOWS_SETUP.md`](tools/fleet/WINDOWS_SETUP.md)

### Attribution
The prime-divisibility sieve framework builds on **Matthieu Rosenfeld (2025)** (*The Lonely Runner Conjecture holds for eight runners*, and subsequent extensions by **Allikvere** for `k = 16` and **Toner** for `k = 17`). The `W`-sliced `R++` geometry, `PddWaste` p-adic bonus, `SchurShapeW`, `RelationCaps` / Theorem K Bernstein refutation, `tools/genum` relation enumeration, and composite tight-lift `interval_model` framework are adapted from **David H. Silver's** MIT-licensed [`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner) (`k = 18`: Zenodo [`10.5281/zenodo.24662550`](https://doi.org/10.5281/zenodo.24662550); `k = 19`: Zenodo [`10.5281/zenodo.24822932`](https://doi.org/10.5281/zenodo.24822932)).
