# Lonely Runner Conjecture — Lean 4 & High-Performance Sieve Framework

A formal **Lean 4** (`v4.37.0-rc1`) and high-performance **Rust / SIMD / GPU** (ARM64 NEON, x86-64 AVX2, Apple Metal, NVIDIA CUDA `sm_120`) framework for proving instances of the **Lonely Runner Conjecture** and pushing the provable sieve frontier through `k = 21`.

> **Indexing convention:** Throughout this repository, `LonelyRunnerConjecture k` denotes **`k` total runners** (`n = k - 1` moving speeds, loneliness gap `≥ 1/k`). Papers that index by moving runners `k_paper` correspond to Lean `n = k - 1`.

---

## Proof Progress (`k ≤ 21`)

*(For complete historical tables, prime lists, and per-track benchmarks, see [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md), [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md), [`ideas/RESULTS_wbounds_M1024.md`](ideas/RESULTS_wbounds_M1024.md), and [`ideas/FLOOR_VALIDATED_k17_k21.md`](ideas/FLOOR_VALIDATED_k17_k21.md).)*

| `k` (`n`) | Status in This Repo | Sound `W`-Sliced `log B` (`Track P` / `Track G`, `baseLcm`) | Prime-Power Bonus (`q2_7c` / `5c_7c`) | Tight-Lift / Orbit Lean Closure | Primary Module / Proof Bundle |
|---:|---|---:|---:|---|---|
| **≤ 6** (`≤ 5`) | **Proved in Lean 4** *(pure kernel)* | — | — | — | `SmallCases.lean`, `SixRunners.lean` |
| **7–11** (`6–10`) | **Proved in Lean 4** *(`CoverChecker` / `FastSieve` shards)* | `33.37`–`137.51` (`P`) | — | — | `SevenRunners.lean`–`ElevenRunners.lean` |
| **12** (`11`) | **Proved in Lean 4 + v2 proof bundle** *(cluster `G` `33p`, `7.7s` wall; uncond. `P` `35p` in Lean)* | `177.40` / **`173.71`** | `+6.29` / `+9.51` | `Q₀ = 505` *(exact min)* | `TwelveRunnersStaged.lean`, [`proof_bundles/k12`](proof_bundles/k12), [`pp_gates/k12_121`](proof_bundles/pp_gates/k12_121), [`pp_gates/k12_125`](proof_bundles/pp_gates/k12_125) |
| **13** (`12`) | **Proved in Lean 4 + v2 proof bundle** *(cluster `G` `36p`, `22.5s` wall; uncond. `P` `38p` in Lean)* | `222.90` / **`214.55`** | `+8.85` / `+12.07` | Prime `k` (`TightOrbit`) | `ThirteenRunnersW.lean`, [`proof_bundles/k13`](proof_bundles/k13), [`pp_gates/k13_169`](proof_bundles/pp_gates/k13_169) |
| **14** (`13`) | **Uncond. MR Lean glue + v2 bundle** *(`46p`, `91/91` EMPTY, `2.15m` 2-node, 128-bit `l1_hash`)* | `274.53` / **`265.37`** | `+8.85` / `+12.07` | **`Q₀ = 771`** *(exact min)* | `FourteenRunnersW.lean`, `FourteenWCerts.lean`, [`proof_bundles/k14`](proof_bundles/k14) |
| **15** (`14`) | **Uncond. MR Lean glue + v2 bundle** *(`52p`, `203/203` EMPTY, `13.0m` 2-node, 128-bit `l1_hash`)* | `333.04` / **`314.36`** | `+8.85` / `+12.07` | **`Q₀ = 901`** *(exact min)* | `FifteenRunnersW.lean`, `FifteenWCerts.lean`, [`proof_bundles/k15`](proof_bundles/k15) |
| **16** (`15`) | **Uncond. MR Lean glue + v2 bundle** *(`62p`, `436/436` EMPTY, `2.31h` 2-node, 128-bit `l1_hash`)* | `386.26` / **`375.31`** | `+8.85` / `+12.07` | `Q₀ = 881` *(exact min)* | `SixteenRunnersW.lean`, `SixteenWCerts.lean`, [`proof_bundles/k16`](proof_bundles/k16) |
| **17** (`16`) | **Bounds (`M=2048,Q=256`) + Uncond. MR + Gates + Floor `[31]` ready** *(~31h on 2-node cluster)* | `446.80` / **`441.17`** | `+11.69` / `+14.91` | Prime `k` (`TightOrbit`) | `StagedCellsW17.lean`, `SeventeenWCerts.lean`, `PrimePowerGate.lean` |
| **18** (`17`) | **Bounds (`M=2048,Q=256`) + Uncond. MR + Gates + Tight-Lift ready** *(~18.5d on 2-node cluster)* | `522.75` / **`512.40`** | `+11.69` / `+14.91` | **`Q₀ = 1621`** *(exact min)* | `StagedCellsW18.lean`, `EighteenWCerts.lean`, `CompositeTightK18.lean` |
| **19** (`18`) | **Bounds (`M=2048,Q=256`) + Uncond. MR + Gates + Floor `[37]` + Lean `GenumVerified` Set I** *(beats Silver `606.20` by `-13.35` nats)* | `607.71` / **`592.85`** | `+14.63` / `+17.85` | Prime `k` (`TightOrbit`) | `StagedCellsW19.lean`, `NineteenWCerts.lean`, `GenumVerified.lean` |
| **20** (`19`) | **Open frontier — Bounds (`M=2048,Q=256`) + Uncond. MR + Gates + Tight-Lift closed** | `706.07` / **`680.97`** | `+14.63` | **`Q₀ = 1901`** *(exact min; `u19Base` `2081`)* | `StagedCellsW20.lean`, `TwentyWCerts.lean`, `CompositeTightK20.lean` |
| **21** (`20`) | **Open frontier — Bounds (`M=2048,Q=256`, gap closed `-1.00` nat) + Uncond. MR + Gates + Tight-Lift** | `815.28` / **`780.73`** | `+14.63` | **`Q₀ = 7141`** | `StagedCellsW21.lean`, `TwentyOneWCerts.lean`, `CompositeTightK21.lean` |

- **Wave 1 (`M = 2048, Q = 256` + dyadic `RppWSlice.rppPassTableFastWQD`):** Closed `k = 21`'s `+0.55` nat gap (`781.73 → 780.73`, `Δ = -1.0004` nats) so **every `k = 12..21` Track `G / baseLcm` bound now sits within `+0.01..+0.03` nats of its exact `R++` floor**, and combining Wave 1 + `PrimePowerGate` (`q2_7c`) drops `k = 21`'s safe `p_max` from **`1049 → 983`** (eliminating `nw20` completely).
- **Unconditional multi-rank `WIntervalChainRat` certificates (`Fourteen..TwentyOneWCerts.lean`, `Fourteen/Fifteen/SixteenRunnersW.lean`):** Zero `hcell₁`/`hcell₂`/`hcoloop` parameters across `k = 12..21`, strictly `[propext, Classical.choice, Quot.sound]`.
- **In-Lean Track `G` `GenumCaps` verification (`FastGenum*`, `GenumVerifiedLow`, `GenumVerified`):** Formally verified `193` rational Ternary-SOS orbit certificates (`21/21` `Orbits*` modules), `113/135` low/mid-`n` cells (`n = 11..16`), and **`32/32` full `genumCaps18_SetI`** (`31/32` `SetII`), while uncovering the `tools/genum` `thmk_cert_n_eq_a` bug on `19` low/mid-`n` cells.
- **Tamper-evident proof bundles (`lr-proof-bundle-v2`):** Complete Track `G` `proof_bundles/{k12,k13,k14,k15,k16}` + `proof_bundles/pp_gates/{k12_121,k12_125,k13_169,k14_169,k15_343}`, every one carrying 128-bit additive `total_l1_hash`, `SHA256SUMS`, `inputs/*`, bundled standalone `repro/verify_bundle.py`, and `--ref-cpu` scalar replay verification.

---

## Architecture

- **`LonelyRunner/`** — Top-level `LonelyRunnerConjecture k` statements (`Basic.lean`, `Reductions.lean`, `SmallCases.lean`, `SixRunners.lean`–`SixteenRunnersW.lean`).
- **`LonelyRunner/Sieve/` & `LonelyRunner/Genum/`** — Formalized Rosenfeld / `W`-sliced `R++` sieve stack:
  - Geometry & dispatch: `FlagGeometry.lean`, `GcdShiftGen.lean`, `LemmaWPlus.lean`, `FlagDispatch.lean`, `PddWaste.lean`, `RppWSlice.lean`, `SchurShapeW.lean`.
  - Relation-rank caps, unconditional multi-rank certs, & staged tables: `RelationCaps*.lean`, `GenumCaps*.lean`, `FastGenum*.lean`, `GenumVerified*.lean`, `BudgetTablesW*.lean`, `SchurShapeWCerts*.lean`, `StagedCellsW*.lean`, `Twelve..TwentyOneWCerts.lean`.
  - Divisibility gates & tight-lift closures: `PrimeGate.lean`, `PrimePowerGate.lean`, `TightOrbit*.lean`, `CompositeTight{Orbit,Base,Low,RUP,K14,K15,K18,K20,K21,Bridge}.lean`.
- **`tools/solver/`** (`lr-solver`) — High-performance Rust cover/lift sieve engine supporting primes up to `p ≤ 1281` (`640`-bit `BitSet10`), ARM64 NEON, x86-64 AVX2 (`x86-64-v3` + runtime AVX2 dispatch), Apple Metal GPU (`metal/`), and NVIDIA CUDA `sm_120` (`cuda/`, packed `FastSgScratch`, `nw20_u8`, `LR_GPU_DBUF_PACE`), with orderly generation (`O3/O4/O5`), weighted-gain pruning, `LR_DOM3` (`c = 3` domain-MRV lift), `LR_SAT_JOINT` (factored `mod-ℓ` CDCL SAT lift), `--cascade`, simultaneous CPU+GPU work-stealing, and order-independent 128-bit additive `l1_hash`.
- **`tools/wbounds/`** (`lr-wbounds`) — Pure-`std` Rust builder and exact-rational verifier for `W`-sliced `R++` (`M = 512..4096, Q = 128..256`), `SchurShapeW`, `RelationCaps`, and Stage-2 `PB → PD` certificates.
- **`tools/genum/`** (`lr-genum-v2.0.0`) — Exhaustive odd-ternary relation-lattice enumerator and Theorem K Bernstein refuter backing `GenumCaps*.lean` (verified inside Lean by `FastGenum*`).
- **`tools/fleet/`** — SQLite + HTTP shard & `PrimePowerGate` queue (`server.py`), multi-platform CPU+GPU worker (`worker.py`, `--util-pct`, `l1_hash`, `binary_sha256`, `git_sha`), minimal scalar `--ref-cpu` replay auditor (`audit.py`), tamper-evident `lr-proof-bundle-v2` exporter & standalone verifier (`make_bundle.py`, `verify_bundle.py`), Windows setup guide (`WINDOWS_SETUP.md`), and cluster benchmarks & `k = 17..21` projections (`BENCHMARK.md`).
- **`proof_bundles/`** — Verified self-contained `lr-proof-bundle-v2` packages for `k = 12..16` and `pp_gates/{k12_121,k13_169}`.
- **`scripts/`** — Certificate emitters, SAT/MILP prime-power gate screening (`pp_gate_sat.py`, `cdcl_sat.c`), sharded floor validator (`validate_floor_k17_k21.py`), and tight-lift tree/RUP builders (`build_tight_tree.py`, `build_u19_tight_certs.py`).

---

## Trust Boundaries & Axiom Hygiene

| Layer | Trust / Axiom Footprint | Scope |
|---|---|---|
| **Pure-kernel Lean 4** | Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) | All `W`-sliced geometry bounds (`StagedCellsW*`, `BudgetTablesW*` dyadic `M=2048,Q=256`, `RelationCaps*`, `FlagDispatch`, `LemmaWPlus`, `Twelve..TwentyOneWCerts`), all prime-power gates (`PrimePowerGate`, `135/135` theorems), all `FastGenum*` soundness proofs, and all composite tight-lift closures (`CompositeTight*`). |
| **Track `G` relation caps** | `GenumVerified*` (`Lean.ofReduceBool`) / `GenumCaps.HasRelationCellCaps` | `GenumVerified.hasRelationCellCaps_18_SetI` (`32/32`) and `GenumVerifiedLow` (`113/135`, `n = 11..16`) verified inside Lean via `FastGenum` `native_decide`; remaining `N17/N19/N20` shards emitted & ready. Track `P` has **zero** `GenumCaps` hypotheses. |
| **Lean `native_decide` shards** | `Lean.ofReduceBool` | `k = 7..11` (`CoverChecker` / `FastSieve` shards) and `LonelyRunner/Genum/{Orbits*,Shards*}`. |
| **External Rust sieve bridge** | `rustEmptyLog_sound` / `rustTightLog_sound` / `rustTightLiftLog_sound` | `k = 12..16` Lean endpoints & audited v2 cluster Track `G` proof bundles (`proof_bundles/{k12,k13,k14,k15,k16}`), independently verified via `SHA256SUMS` + 128-bit `l1_hash` + minimal scalar `--ref-cpu` replays (`tools/fleet/audit_k{12..16}_v2.json`). |

---

## Quick Start

### Verify Proof Bundles (`lr-proof-bundle-v2`)
```bash
# Offline integrity + 90-digit ln(D) >= B + shard partition + 128-bit l1_hash check
for b in k12 k13 k14 k15 k16 pp_gates/k12_121 pp_gates/k12_125 pp_gates/k13_169 pp_gates/k14_169 pp_gates/k15_343; do
  (cd "proof_bundles/$b" && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)
done

# Live minimal scalar CPU replay (--ref-cpu) against lr-solver
python3 tools/fleet/verify_bundle.py proof_bundles/k15 --replay 2 --ref-cpu
```

### Verify Lean 4 Modules
Target specific modules rather than bare `lake build LonelyRunner` (which rechecks `native_decide` shards in `EightRunners` / `ElevenRunners`):

```bash
# Unconditional W-sliced bounds (M=2048, Q=256), multi-rank certs, prime-power gates, & tight-lift closures
lake build LonelyRunner.Sieve.PrimePowerGate LonelyRunner.Sieve.RelationCaps \
  LonelyRunner.Sieve.StagedCellsW17 LonelyRunner.Sieve.StagedCellsW20 LonelyRunner.Sieve.StagedCellsW21 \
  LonelyRunner.FourteenRunnersW LonelyRunner.FifteenRunnersW LonelyRunner.SixteenRunnersW \
  LonelyRunner.Sieve.CompositeTightK15 LonelyRunner.Sieve.CompositeTightK18 \
  LonelyRunner.Sieve.CompositeTightK20 LonelyRunner.Sieve.CompositeTightBridge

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

# Relation-lattice enumerator (lr-genum-v2.0.0)
cargo test --release --manifest-path tools/genum/Cargo.toml
```

---

## Documentation & References

- **Detailed bounds, prime lists, and timings:** [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md)
- **Engineering handoff & conventions:** [`LonelyRunner/Sieve/HANDOFF.md`](LonelyRunner/Sieve/HANDOFF.md)
- **Cluster benchmarks, v2 `k = 12..16` audits, & recalibrated `k = 17..21` projections:** [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md)
- **Wave 1 `M = 2048, Q = 256` tightening & `k = 21` gap closure:** [`ideas/RESULTS_wbounds_M1024.md`](ideas/RESULTS_wbounds_M1024.md)
- **Sharded floor validation (`k = 17..21`, ready-to-run prime lists):** [`ideas/FLOOR_VALIDATED_k17_k21.md`](ideas/FLOOR_VALIDATED_k17_k21.md)
- **Stage 2 solver speed improvements (Tiers 1–3 Go/No-Go):** [`ideas/RESULTS_solver_improvements_2026_12_09.md`](ideas/RESULTS_solver_improvements_2026_12_09.md)
- **Windows CUDA/AVX2 fleet setup:** [`tools/fleet/WINDOWS_SETUP.md`](tools/fleet/WINDOWS_SETUP.md)

### Attribution
The prime-divisibility sieve framework builds on **Matthieu Rosenfeld (2025)** (*The Lonely Runner Conjecture holds for eight runners*, and subsequent extensions by **Allikvere** for `k = 16` and **Toner** for `k = 17`). The `W`-sliced `R++` geometry, `PddWaste` p-adic bonus, `SchurShapeW`, `RelationCaps` / Theorem K Bernstein refutation, `tools/genum` relation enumeration, and composite tight-lift `interval_model` framework are adapted from **David H. Silver's** MIT-licensed [`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner) (`k = 18`: Zenodo [`10.5281/zenodo.24662550`](https://doi.org/10.5281/zenodo.24662550); `k = 19`: Zenodo [`10.5281/zenodo.24822932`](https://doi.org/10.5281/zenodo.24822932)).
