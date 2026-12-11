# Lonely Runner Conjecture — Lean 4 & High-Performance Sieve Framework

A formal **Lean 4** (`v4.37.0-rc1`) and high-performance **Rust / SIMD / GPU** (ARM64 NEON, x86-64 AVX2, Apple Metal, NVIDIA CUDA `sm_120` & `sm_86`) framework for proving instances of the **Lonely Runner Conjecture** and pushing the provable sieve frontier through `k = 21`.

> **Indexing convention:** Throughout this repository, `LonelyRunnerConjecture k` denotes **`k` total runners** (`n = k - 1` moving speeds, loneliness gap `≥ 1/k`). Papers that index by moving runners `k_paper` correspond to Lean `n = k - 1`.

---

## Proof Progress (`k ≤ 21`)

Analytic `log B` (`StagedCellsW17Quartic{12..21}`, **Track `G` ONLY for `k ≥ 13`**, `k ≤ 12` Track `P`, Stage-2 CLOSED, `∀ s < j`) is tracked strictly separately from `+PP` (`PrimePowerGateHigh`) and `+Cherry` (closed low primes) bonus nats. *(Full tables & benchmarks: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md), [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md), [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md).)*

| `k` (`n`) | Status in This Repo | Analytic `log B` (`W17Quartic`) | `+PP` / `+Cherry` (Closed) | **Eff. Floor** | Tight-Lift / 3-PC `@ 95%` ETA (`ded5d4b`) | Primary Module / Proof Bundle |
|---:|---|---:|---|---:|---|---|
| **≤ 6** (`≤ 5`) | **Proved in Lean 4** *(pure kernel)* | — | — | — | — | `SmallCases.lean`, `SixRunners.lean` |
| **7–11** (`6–10`) | **Proved in Lean 4** *(`CoverChecker` / `FastSieve` shards)* | `33.37`–`137.51` | — | `27.33`–`127.28` | — | `SevenRunners.lean`–`ElevenRunners.lean` |
| **12** (`11`) | **Proved in Lean 4 + v2 bundle** *(3-PC `10.6s`; W17 reuse `3.1s` 1n)* | **`168.98`** (`P`) | `+5.69` / — | `153.06` | `Q₀ = 505` *(exact min)* | `TwelveRunnersStaged.lean`, `StagedCellsW17Quartic12.lean`, [`proof_bundles/k12`](proof_bundles/k12) |
| **13** (`12`) | **Proved in Lean 4 + v2 bundle** *(3-PC ROI `12.3s`)* | **`208.24`** (`G`) | `+5.86` / `+60.33` | `129.25` | Prime `k` (`TightOrbit`) | `ThirteenRunnersW.lean`, `StagedCellsW17Quartic13.lean`, [`proof_bundles/k13`](proof_bundles/k13) |
| **14** (`13`) | **Uncond. MR Lean glue + v2 bundle** *(3-PC ROI `82.7s`)* | **`254.61`** (`G`) | — / `+13.76` | `228.05` | **`Q₀ = 771`** *(exact min)* | `FourteenRunnersW.lean`, `StagedCellsW17Quartic14.lean`, [`proof_bundles/k14`](proof_bundles/k14) |
| **15** (`14`) | **Uncond. MR Lean glue + v2 bundle** *(3-PC ROI `4.94m`)* | **`302.00`** (`G`) | `+3.89` / `+49.44` | `235.87` | **`Q₀ = 901`** *(exact min)* | `FifteenRunnersW.lean`, `StagedCellsW17Quartic15.lean`, [`proof_bundles/k15`](proof_bundles/k15) |
| **16** (`15`) | **Uncond. MR Lean glue + v2 bundle** *(`k16_g_v2` `2.31h` 2-PC; W17 `-4p`)* | **`352.06`** (`G`) | — / `+9.94` | `328.64` | `Q₀ = 881` *(exact min)* | `SixteenRunnersW.lean`, `StagedCellsW17Quartic16.lean`, [`proof_bundles/k16`](proof_bundles/k16) |
| **17** (`16`) | **v2 bundle + Lean (`NO GAP`)** *(`3,537/3,537` shards; W17 `-4p`; `p=67` closed)* | **`416.45`** (`G`) | `+6.30` / `+11.01` | `382.82` | Prime `k` · **`~2.1h`** hyb / `~7.2h` safe | `SeventeenRunnersW.lean`, `StagedCellsW17Quartic17.lean`, [`proof_bundles/k17`](proof_bundles/k17) |
| **18** (`17`) | **Ready** *(W17 `-21.32` nats + high-PP + `{29,31,71}` closed; `{53,67}` queued)* | **`475.44`** (`G`) | `+24.59` / `+11.06` | `423.47` | `Q₀ = 1621` · **`~21.1h`** hyb / `~2.6d` safe | `StagedCellsW17Quartic18.lean`, `ConcreteQCertsK18.lean`, `CompositeTightK18.lean` |
| **19** (`18`) | **Ready** *(W17 `-23.05` nats + high-PP + `{31,37,71,73}` closed; `{53,67}` queued)* | **`549.46`** (`G`) | `+12.92` / `+15.60` | `501.68` | Prime `k` · **`~9.0d`** hyb / `~24.2d` safe | `StagedCellsW17Quartic19.lean`, `GenumVerified.lean`, `PrimePowerGateHigh.lean` |
| **20** (`19`) | **Open frontier** *(W17 `-35.07` nats + high-PP + `{37}` closed; `{59,73,79}` queued)* | **`623.36`** (`G`) | `+24.70` / `+3.61` | `575.79` | `Q₀ = 1901` · **`~4.8 mo`** hyb / `~1.17y` safe | `StagedCellsW17Quartic20.lean`, `ConcreteQCertsK20.lean`, `CompositeTightK20.lean` |
| **21** (`20`) | **Open frontier** *(W17 `-39.01` nats + high-PP + `{37,41}` closed; `{31}` queued)* | **`712.62`** (`G`) | `+29.59` / `+7.32` | `656.44` | `Q₀ = 7141` · **`~3.3y`** hyb / `~8.7y` safe | `StagedCellsW17Quartic21.lean`, `CompositeTightK21.lean`, `PrimePowerGateHigh.lean` |

- **Pure-kernel `StagedCellsW17Quartic{12..21}` stack (`QuarticColoopBridge` + `ColoopLambdaShift` + `QuarticSharpCore` + `RelationCapsSpecConeV3` + `GenumCapsW15R6` / `GenumCapsW16HighR6`):** Unifies the `Mix(.50, 1/4)` quartic speed-weight metric, exact `Coloop λ-Shift`, `Lagrange-(C, E')` / `ρ`-coupled `T3w` / telescoping `LagrangeTailCut2` Stage-2 closure, `Subset-GCD Dmax`, `W`-coupled `th2`, 2D-block Voronoi pooling, and Rank-3 Spectral-Cone caps — all pure-kernel (`0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]` across `17,953` audited theorems), cutting **`-6.79` to `-16.79` analytic nats** on `k = 12..17` and **`-21.32 / -23.05 / -35.07 / -39.01` nats** on `k = 18..21` over `StagedCellsW15Sharp` (`-3` to `-6` top primes per endpoint).
- **Deployed GPU & CPU Solver Stack (`ded5d4b` + `fb3e42c`, 3-PC Cluster `cafe-1` + `cafe-2` RTX 5060 Ti `sm_120` + `office-1` RTX 3070 Ti `sm_86`):**
  - **`lr-solver`** (`ded5d4b`, Campaign C Wave C3 on top of Campaign B `4095d41`): **`1.32×–1.35×` isolated / `1.342×` sum (`1.360×` gm, `16.01s`) live** on `sm_120`, **`1.320×` live / `1.351×` rec** on `sm_86`, and **`1.200×` wall / `1.410×` `gpu_ms`** on Apple M5 Max Metal over `4095d41` (**`~2.02×–2.07×` cumulative steady-state** vs `c8cc88d`), with `0` regressions on `8/8` primes, `99/99` local + `72/72` CUDA tests PASS, and `8/8` live bit-exact 128-bit `l1_hash` `--parity` PASS.
  - **`lr_hybrid --gpu`** (`sm_120`/`sm_86`, two-kernel `cov2` + streaming census-lift, `100.000%` GPU Kernel-2 closure) + **Concrete-`Q`** lower the prime floor to `p ≥ 127/131` (`2.5×–3×` faster than `Safe p ≥ 211`).
  - **`lr_tree_pure`** (`fb3e42c` coupled multi-divisor dyadic `WShift`, `0` survivors across all `48/48` `k = 17..21` Band-2 candidates) closed high-`k` cherries including **`k = 17 p = 67`** (`+4.205`, local `105s @ 2T`), **`k = 18 p = 71`** (`+4.263`, `1.7m` 3-PC), **`k = 19 p = 71, 73`** (`+8.55`, `1.4h + 2.8h` 3-PC), and **`k = 21 p = 37`** (`+3.61`, `44m` 3-PC), unlocking `+28.91` additional free CPU nats.
- **Tamper-evident proof bundles (`lr-proof-bundle-v2`):** Complete audited bundles for **`proof_bundles/{k12..k17}`** plus **`12` `proof_bundles/pp_gates/`** bundles, each carrying 128-bit additive `total_l1_hash`, `SHA256SUMS`, `inputs/*`, standalone `repro/verify_bundle.py`, and scalar `--ref-cpu` replay verification.

---

## Architecture

- **`LonelyRunner/`** — Top-level `LonelyRunnerConjecture k` statements (`Basic.lean`, `Reductions.lean`, `SmallCases.lean`, `SixRunners.lean`–`SeventeenRunnersW.lean`).
- **`LonelyRunner/Sieve/` & `LonelyRunner/Genum/`** — Formalized Rosenfeld / `W`-sliced `R++` sieve stack:
  - Analytic geometry & pooling: `FlagGeometry.lean`, `GcdShiftGen.lean`, `LemmaWPlus.lean`, `FlagDispatch.lean`, `PddWaste.lean`, `RppWSlice.lean`, `SchurShapeW.lean`, `QuarticSharpCore.lean`, `ColoopLambdaShift.lean`, `QuarticColoopBridge.lean`, `Voronoi2DPooling.lean`, `Hkz3Pooling.lean`.
  - Relation-rank caps & certified tables: `RelationCaps*.lean`, `RelationCapsSpecConeV3.lean`, `GenumCaps*.lean`, `GenumCapsW15R6.lean`, `GenumCapsW16HighR6.lean`, `FastGenum*.lean`, `GenumVerified*.lean`, `StagedCellsW17Quartic{12..21}.lean`, `Twelve..TwentyOneWCerts.lean`.
  - Divisibility gates & tight-lift closures: `PrimeGate.lean`, `PrimePowerGate.lean`, `PrimePowerGateHigh.lean`, `TightOrbit*.lean`, `ConcreteQCertsK*.lean`, `CompositeTight{Orbit,Base,Low,RUP,K14,K15,K18,K20,K21,Bridge}.lean`.
- **`tools/solver/`** — High-performance Rust cover/lift sieve engines (`lr-solver`, `lr_hybrid`, `lr_tree_pure`) supporting primes up to `p ≤ 1281` (`640`-bit `BitSet10`), ARM64 NEON, x86-64 AVX2, Apple Metal (`metal/`, `F_A_top3_rtv`), and NVIDIA CUDA `sm_120`/`sm_86` (`cuda/`, `LogCDFS` + Campaign B/C `32w/SM` `sm_120` & `24w/SM` `sm_86`, arch-aware SM dispatch, `TOP_STEAL`/`OV_SPLIT`/`RESCUE`, `hybrid_dfs.cu`), with orderly generation (`O3/O4/O5`), weighted-gain pruning, coupled multi-divisor dyadic `WShift`, `LR_DOM3`, `LR_SAT_JOINT`, simultaneous CPU+GPU work-stealing, and order-independent 128-bit additive `l1_hash`.
- **`tools/wbounds/`** (`lr-wbounds`) — Pure-`std` Rust builder and exact-rational verifier for `W`-sliced `R++`, `SchurShapeW`, `RelationCaps` (`--spec-cone`), `pick-primes`, and Stage-2 `PB → PD` certificates.
- **`tools/genum/`** (`lr-genum-v2.1.0`) — Accelerated odd-ternary relation-lattice enumerator and Theorem K / deg-3 Putinar SOS refuter (`thmk_deg3.rs`) backing `GenumCaps*.lean`.
- **`tools/fleet/`** — SQLite + HTTP shard & `PrimePowerGate` queue (`server.py`), CPU+GPU worker (`worker.py`), minimal scalar `--ref-cpu` replay auditor (`audit.py`), `lr-proof-bundle-v2` exporter/verifier (`make_bundle.py`, `verify_bundle.py`), Windows setup guide (`WINDOWS_SETUP.md`), and cluster benchmarks & `k = 17..21` ETAs (`BENCHMARK.md`).
- **`proof_bundles/`** — Verified self-contained `lr-proof-bundle-v2` packages for `k = 12..17` and `12` `pp_gates/` bundles.

---

## Trust Boundaries & Axiom Hygiene

| Layer | Trust / Axiom Footprint | Scope |
|---|---|---|
| **Pure-kernel Lean 4** | Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) | All `W`-sliced quartic geometry & pooling (`QuarticSharpCore`, `ColoopLambdaShift`, `QuarticColoopBridge`, `Voronoi2DPooling`, `StagedCellsW17Quartic{12..21}`, `RelationCapsSpecConeV3`, `FlagDispatch`, `LemmaWPlus`, `Twelve..TwentyOneWCerts`), all prime-power gates (`PrimePowerGate`, `PrimePowerGateHigh`), all `ConcreteQCertsK*`, and all composite tight-lift closures (`CompositeTight*`). |
| **Track `G` relation caps** | `GenumVerified*` (`Lean.ofReduceBool`) / `GenumCaps.HasRelationCellCaps` | `GenumVerified` (`32/32` `k=19 SetI`, `35/35` `k=20`, `39/39` `k=21`) and `GenumVerifiedLow` (`n = 11..16`); remaining `GenumCapsW15R6` / `GenumCapsW16HighR6` cells audited via `lr-genum` + `rfl` table checks. |
| **Lean `native_decide` shards** | `Lean.ofReduceBool` | `k = 7..11` (`CoverChecker` / `FastSieve` shards) and `LonelyRunner/Genum/{Orbits*,Shards*}`. |
| **External Rust sieve bridge** | `rustEmptyLog_sound` / `rustTightLog_sound` / `rustTightLiftLog_sound` | `k = 12..17` Lean endpoints & audited v2 cluster Track `G` proof bundles (`proof_bundles/{k12..k17}`), independently verified via `SHA256SUMS` + 128-bit `l1_hash` + minimal scalar `--ref-cpu` replays. |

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
# Campaign D pure-kernel StagedCellsW17Quartic bounds & high prime-power gates
lake build LonelyRunner.Sieve.QuarticColoopBridge LonelyRunner.Sieve.RelationCapsSpecConeV3 \
  LonelyRunner.Sieve.PrimePowerGateHigh \
  LonelyRunner.Sieve.StagedCellsW17Quartic18 LonelyRunner.Sieve.StagedCellsW17Quartic19 \
  LonelyRunner.Sieve.StagedCellsW17Quartic20 LonelyRunner.Sieve.StagedCellsW17Quartic21

# Full k = 12, 13 Lean theorems (requires cached ElevenRunners)
lake build FastSieve +FastSieve:dynlib LonelyRunner.ThirteenRunners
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
- **Cluster benchmarks, deployed `ded5d4b` throughput, & Track `G` `k = 17..21` ETAs:** [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md)
- **Cherry & prime-power justification matrix (`k = 12..21`):** [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md) & [`ideas/RESULTS_cherry_reprobe_k17_21.md`](ideas/RESULTS_cherry_reprobe_k17_21.md)
- **Campaign D pure-kernel `StagedCellsW17Quartic{12..21}` reports:** [`ideas/RESULTS_d4_backport_k12_17.md`](ideas/RESULTS_d4_backport_k12_17.md), [`ideas/RESULTS_d4_cert_k18_19.md`](ideas/RESULTS_d4_cert_k18_19.md), [`ideas/RESULTS_d4_cert_k20_21.md`](ideas/RESULTS_d4_cert_k20_21.md)
- **Campaign B & C solver speedup closeout (`ded5d4b` `+32–35%` over `4095d41`, `~2.0×` cumulative vs `c8cc88d`):** [`ideas/RESULTS_solver_speedup_1_5x.md`](ideas/RESULTS_solver_speedup_1_5x.md) & [`ideas/RESULTS_c3_break_130.md`](ideas/RESULTS_c3_break_130.md)
- **Engineering handoff & conventions:** [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md)
- **Windows CUDA/AVX2 fleet setup:** [`tools/fleet/WINDOWS_SETUP.md`](tools/fleet/WINDOWS_SETUP.md)

### Attribution
The prime-divisibility sieve framework builds on **Matthieu Rosenfeld (2025)** (*The Lonely Runner Conjecture holds for eight runners*, and subsequent extensions by **Allikvere** for `k = 16` and **Toner** for `k = 17`). The `W`-sliced `R++` geometry, `PddWaste` p-adic bonus, `SchurShapeW`, `RelationCaps` / Theorem K Bernstein refutation, `tools/genum` relation enumeration, and composite tight-lift `interval_model` framework are adapted from **David H. Silver's** MIT-licensed [`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner) (`k = 18`: Zenodo [`10.5281/zenodo.24662550`](https://doi.org/10.5281/zenodo.24662550); `k = 19`: Zenodo [`10.5281/zenodo.24822932`](https://doi.org/10.5281/zenodo.24822932)).
