# Lonely Runner Conjecture — Lean 4 & High-Performance Sieve Framework

A formal **Lean 4** (`v4.37.0-rc1`) and high-performance **Rust / SIMD / GPU** (ARM64 NEON, x86-64 AVX2, Apple Metal, NVIDIA CUDA `sm_120` & `sm_86`) framework for proving instances of the **Lonely Runner Conjecture** and pushing the provable sieve frontier through `k = 21`.

> **Indexing convention:** Throughout this repository, `LonelyRunnerConjecture k` denotes **`k` total runners** (`n = k - 1` moving speeds, loneliness gap `≥ 1/k`). Papers that index by moving runners `k_paper` correspond to Lean `n = k - 1`.

---

## Proof Progress (`k ≤ 21`)

Analytic `log B` (`StagedCellsW15Sharp{12..21}`, **Track `G` for `k ≥ 13`**, `k ≤ 12` Track `P`, Stage-2 CLOSED, `∀ s < j`) is tracked strictly separately from `+PP` (`PrimePowerGateHigh`) and `+Cherry` (closed low primes) bonus nats. *(Full tables & benchmarks: [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md), [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md), [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md).)*

| `k` (`n`) | Status in This Repo | Analytic `log B` (`W15Sharp`) | `+PP` / `+Cherry` (Closed) | **Eff. Floor** | Tight-Lift / 3-PC `@ 95%` ETA | Primary Module / Proof Bundle |
|---:|---|---:|---|---:|---|---|
| **≤ 6** (`≤ 5`) | **Proved in Lean 4** *(pure kernel)* | — | — | — | — | `SmallCases.lean`, `SixRunners.lean` |
| **7–11** (`6–10`) | **Proved in Lean 4** *(`CoverChecker` / `FastSieve` shards)* | `33.37`–`137.51` | — | `27.33`–`127.28` | — | `SevenRunners.lean`–`ElevenRunners.lean` |
| **12** (`11`) | **Proved in Lean 4 + v2 bundle** *(3-PC `10.6s`)* | **`175.77`** (`P`) | `+5.70` / — | `159.84` | `Q₀ = 505` *(exact min)* | `TwelveRunnersStaged.lean`, `StagedCellsW15Sharp12.lean`, [`proof_bundles/k12`](proof_bundles/k12) |
| **13** (`12`) | **Proved in Lean 4 + v2 bundle** *(3-PC ROI `12.3s`)* | **`215.35`** (`G`) | `+5.86` / `+60.44` | `136.26` | Prime `k` (`TightOrbit`) | `ThirteenRunnersW.lean`, `StagedCellsW15Sharp13.lean`, [`proof_bundles/k13`](proof_bundles/k13) |
| **14** (`13`) | **Uncond. MR Lean glue + v2 bundle** *(3-PC ROI `82.7s`)* | **`262.56`** (`G`) | — / `+13.76` | `236.01` | **`Q₀ = 771`** *(exact min)* | `FourteenRunnersW.lean`, `StagedCellsW15Sharp14.lean`, [`proof_bundles/k14`](proof_bundles/k14) |
| **15** (`14`) | **Uncond. MR Lean glue + v2 bundle** *(3-PC ROI `4.94m`)* | **`311.31`** (`G`) | `+3.89` / `+49.43` | `245.20` | **`Q₀ = 901`** *(exact min)* | `FifteenRunnersW.lean`, `StagedCellsW15Sharp15.lean`, [`proof_bundles/k15`](proof_bundles/k15) |
| **16** (`15`) | **Uncond. MR Lean glue + v2 bundle** *(`k16_g_v2` `2.31h` 2-PC; `k16_roi` done)* | **`367.65`** (`G`) | — / `+9.94` | `344.22` | `Q₀ = 881` *(exact min)* | `SixteenRunnersW.lean`, `StagedCellsW15Sharp16.lean`, [`proof_bundles/k16`](proof_bundles/k16) |
| **17** (`16`) | **v2 bundle + Lean (`NO GAP`)** *(`3,537/3,537` shards, `20.11B` L1, `0` bad surv)* | **`433.25`** (`G`) | `+6.30` / `+6.80` | `403.83` | Prime `k` · `~3.4h` hyb / `~11.0h` safe | `SeventeenRunnersW.lean`, `StagedCellsW15Sharp17.lean`, [`proof_bundles/k17`](proof_bundles/k17) |
| **18** (`17`) | **Ready** *(bounds + high-PP + Concrete-`Q` `130/130` + `lr_hybrid`)* | **`496.76`** (`G`) | `+24.59` / `+6.80` | `449.05` | `Q₀ = 1621` · **`~1.9d`** hyb / `~4.7d` safe | `StagedCellsW15Sharp18.lean`, `ConcreteQCertsK18.lean`, `CompositeTightK18.lean` |
| **19** (`18`) | **Ready** *(bounds + high-PP + cherries `{31,37,73}` closed; `{53,71}` queued)* | **`572.51`** (`G`) | `+12.92` / `+11.33` | `528.99` | Prime `k` · **`~18.5d`** hyb / `~50d` safe | `StagedCellsW15Sharp19.lean`, `GenumVerified.lean`, `PrimePowerGateHigh.lean` |
| **20** (`19`) | **Open frontier** *(bounds + high-PP + Concrete-`Q` `124/124` + tight-lift)* | **`658.43`** (`G`) | `+24.70` / `+3.61` | `610.85` | `Q₀ = 1901` · **`~10.5 mo`** hyb / `~2.4y` safe | `StagedCellsW15Sharp20.lean`, `ConcreteQCertsK20.lean`, `CompositeTightK20.lean` |
| **21** (`20`) | **Open frontier** *(bounds + high-PP + cherries `{37,41}` closed + tight-lift)* | **`751.63`** (`G`) | `+29.59` / `+7.32` | `695.45` | `Q₀ = 7141` · **`~7.0y`** hyb / `~19.1y` safe | `StagedCellsW15Sharp21.lean`, `CompositeTightK21.lean`, `PrimePowerGateHigh.lean` |

- **Pure-kernel `StagedCellsW15Sharp{12..21}` stack (`CubeSharpCore` + `Voronoi2DPooling` + `RelationCapsSpecConeV2` + `GenumCapsW15R6`):** Combines the `Mix(.60, 1/3)` cube-root speed-weight metric, exact 1-variable calculus `H_W`, sharp `k = n` `R++` (`M = 2048, Q = 1024`), `W`-coupled `PddWaste`/`Dmax`, 2D-block Voronoi (`ρ = 1` PAV) + `HKZ-3` pooling, Rank-2 Spectral-Cone algebraic caps, and accelerated `r = 6` enumeration — all pure-kernel (`0` `sorry`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), shaving **`-5.22` to `-6.16` analytic nats** post-Wave-12 across `k = 18..21` and **`-1.08` to `-3.23` nats** across `k = 12..17`.
- **Deployed GPU Solver Stack (`4095d41`, 3-PC Cluster `cafe-1` + `cafe-2` RTX 5060 Ti `sm_120` + `office-1` RTX 3070 Ti `sm_86`):**
  - **`lr-solver`** (`LogCDFS` + `S6-Algo-Core` + `S6-CUDA-SASS-Turbo`, `0 B` spills across `nw12`/`nw14`/`nw16`, `24w/SM` on `sm_120`): **`1.530×`** (`sm_120`), **`1.516×` ad / `1.647×` r9** (`sm_86`), and **`1.386×`** (`1.535×` `gpu_ms`, Apple M5 Max Metal) TRUE pure steady-state wall-clock speedup over `c8cc88d` (`4.71×` / `8.00×` / `2.97×` end-to-end vs `BUILTIN`), with `98/98` local + `72/72` CUDA unit tests PASS and `8/8` live deployed bit-exact 128-bit `l1_hash` `--parity` PASS.
  - **`lr_hybrid --gpu`** (`sm_120`/`sm_86`, two-kernel `cov2` + streaming census-lift, `100.000%` GPU Kernel-2 closure) + **Concrete-`Q`** lower the prime floor to `p ≥ 127/131` (`2.5×–3×` faster than `Safe p ≥ 211`).
  - **`lr_tree_pure`** (`9f0c176` Band-2 turbo, `177×–840×` faster Band-2 lifting) closed high-`k` cherries including **`k = 19 p = 73`** (`128/128`, `+4.29` nats) and **`k = 21 p = 37`** (`256/256`, `+3.61` nats).
- **Tamper-evident proof bundles (`lr-proof-bundle-v2`):** Complete audited bundles for **`proof_bundles/{k12..k17}`** plus **`12` `proof_bundles/pp_gates/`** bundles, each carrying 128-bit additive `total_l1_hash`, `SHA256SUMS`, `inputs/*`, standalone `repro/verify_bundle.py`, and scalar `--ref-cpu` replay verification.

---

## Architecture

- **`LonelyRunner/`** — Top-level `LonelyRunnerConjecture k` statements (`Basic.lean`, `Reductions.lean`, `SmallCases.lean`, `SixRunners.lean`–`SeventeenRunnersW.lean`).
- **`LonelyRunner/Sieve/` & `LonelyRunner/Genum/`** — Formalized Rosenfeld / `W`-sliced `R++` sieve stack:
  - Analytic geometry & pooling: `FlagGeometry.lean`, `GcdShiftGen.lean`, `LemmaWPlus.lean`, `FlagDispatch.lean`, `PddWaste.lean`, `RppWSlice.lean`, `SchurShapeW.lean`, `CubeSharpCore.lean`, `Voronoi2DPooling.lean`, `Hkz3Pooling.lean`.
  - Relation-rank caps & certified tables: `RelationCaps*.lean`, `RelationCapsSpecCone.lean`, `RelationCapsSpecConeV2.lean`, `GenumCaps*.lean`, `GenumCapsW15R6.lean`, `FastGenum*.lean`, `GenumVerified*.lean`, `StagedCellsW15Sharp{12..21}.lean`, `Twelve..TwentyOneWCerts.lean`.
  - Divisibility gates & tight-lift closures: `PrimeGate.lean`, `PrimePowerGate.lean`, `PrimePowerGateHigh.lean`, `TightOrbit*.lean`, `ConcreteQCertsK*.lean`, `CompositeTight{Orbit,Base,Low,RUP,K14,K15,K18,K20,K21,Bridge}.lean`.
- **`tools/solver/`** — High-performance Rust cover/lift sieve engines (`lr-solver`, `lr_hybrid`, `lr_tree_pure`) supporting primes up to `p ≤ 1281` (`640`-bit `BitSet10`), ARM64 NEON, x86-64 AVX2, Apple Metal (`metal/`), and NVIDIA CUDA `sm_120`/`sm_86` (`cuda/`, `LogCDFS` + `S6-Algo-Core` + `S6-CUDA-SASS-Turbo`, `hybrid_dfs.cu`), with orderly generation (`O3/O4/O5`), weighted-gain pruning, `LR_DOM3`, `LR_SAT_JOINT`, simultaneous CPU+GPU work-stealing, and order-independent 128-bit additive `l1_hash`.
- **`tools/wbounds/`** (`lr-wbounds`) — Pure-`std` Rust builder and exact-rational verifier for `W`-sliced `R++`, `SchurShapeW`, `RelationCaps` (`--spec-cone`), `pick-primes`, and Stage-2 `PB → PD` certificates.
- **`tools/genum/`** (`lr-genum-v2.1.0`) — Accelerated odd-ternary relation-lattice enumerator and Theorem K / deg-3 Putinar SOS refuter (`thmk_deg3.rs`) backing `GenumCaps*.lean`.
- **`tools/fleet/`** — SQLite + HTTP shard & `PrimePowerGate` queue (`server.py`), CPU+GPU worker (`worker.py`), minimal scalar `--ref-cpu` replay auditor (`audit.py`), `lr-proof-bundle-v2` exporter/verifier (`make_bundle.py`, `verify_bundle.py`), Windows setup guide (`WINDOWS_SETUP.md`), and cluster benchmarks & `k = 17..21` ETAs (`BENCHMARK.md`).
- **`proof_bundles/`** — Verified self-contained `lr-proof-bundle-v2` packages for `k = 12..17` and `12` `pp_gates/` bundles.

---

## Trust Boundaries & Axiom Hygiene

| Layer | Trust / Axiom Footprint | Scope |
|---|---|---|
| **Pure-kernel Lean 4** | Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) | All `W`-sliced geometry & pooling (`CubeSharpCore`, `Voronoi2DPooling`, `StagedCellsW15Sharp{12..21}`, `RelationCapsSpecCone*`, `FlagDispatch`, `LemmaWPlus`, `Twelve..TwentyOneWCerts`), all prime-power gates (`PrimePowerGate`, `PrimePowerGateHigh`), all `ConcreteQCertsK*`, and all composite tight-lift closures (`CompositeTight*`). |
| **Track `G` relation caps** | `GenumVerified*` (`Lean.ofReduceBool`) / `GenumCaps.HasRelationCellCaps` | `GenumVerified` (`32/32` `k=19 SetI`, `35/35` `k=20`, `39/39` `k=21`) and `GenumVerifiedLow` (`n = 11..16`); remaining `GenumCapsW15R6` cells audited via `lr-genum` + `rfl` table checks. |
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
# Campaign A pure-kernel StagedCellsW15Sharp bounds & high prime-power gates
lake build LonelyRunner.Sieve.CubeSharpCore LonelyRunner.Sieve.RelationCapsSpecConeV2 \
  LonelyRunner.Sieve.PrimePowerGateHigh \
  LonelyRunner.Sieve.StagedCellsW15Sharp18 LonelyRunner.Sieve.StagedCellsW15Sharp19 \
  LonelyRunner.Sieve.StagedCellsW15Sharp20 LonelyRunner.Sieve.StagedCellsW15Sharp21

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
- **Cluster benchmarks, deployed `4095d41` throughput, & Track `G` `k = 17..21` ETAs:** [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md)
- **Cherry & prime-power justification matrix (`k = 12..21`):** [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](ideas/CHERRY_AND_PP_MATRIX_k12_k21.md)
- **Campaign A pure-kernel certification reports:** [`ideas/RESULTS_w15_backport_k12_17.md`](ideas/RESULTS_w15_backport_k12_17.md), [`ideas/RESULTS_w16_cert_k18_19.md`](ideas/RESULTS_w16_cert_k18_19.md), [`ideas/RESULTS_w16_cert_k20_21.md`](ideas/RESULTS_w16_cert_k20_21.md)
- **Campaign B solver speedup closeout (`1.530×` `sm_120` / `1.516×` `sm_86` steady-state):** [`ideas/RESULTS_solver_speedup_1_5x.md`](ideas/RESULTS_solver_speedup_1_5x.md)
- **Engineering handoff & conventions:** [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md)
- **Windows CUDA/AVX2 fleet setup:** [`tools/fleet/WINDOWS_SETUP.md`](tools/fleet/WINDOWS_SETUP.md)

### Attribution
The prime-divisibility sieve framework builds on **Matthieu Rosenfeld (2025)** (*The Lonely Runner Conjecture holds for eight runners*, and subsequent extensions by **Allikvere** for `k = 16` and **Toner** for `k = 17`). The `W`-sliced `R++` geometry, `PddWaste` p-adic bonus, `SchurShapeW`, `RelationCaps` / Theorem K Bernstein refutation, `tools/genum` relation enumeration, and composite tight-lift `interval_model` framework are adapted from **David H. Silver's** MIT-licensed [`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner) (`k = 18`: Zenodo [`10.5281/zenodo.24662550`](https://doi.org/10.5281/zenodo.24662550); `k = 19`: Zenodo [`10.5281/zenodo.24822932`](https://doi.org/10.5281/zenodo.24822932)).
