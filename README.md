# Lonely Runner Conjecture — Lean 4 & High-Performance Sieve Framework

A formal **Lean 4** (`v4.37.0-rc1`) and high-performance **Rust / SIMD / GPU** (ARM64 NEON, x86-64 AVX2, Apple Metal, NVIDIA CUDA) framework for proving instances of the **Lonely Runner Conjecture** and pushing the provable sieve frontier through `k = 21`.

> **Indexing convention:** Throughout this repository, `LonelyRunnerConjecture k` denotes **`k` total runners** (`n = k - 1` moving speeds, loneliness gap `≥ 1/k`). Papers that index by moving runners `k_paper` correspond to Lean `n = k - 1`.

---

## Proof Progress (`k ≤ 21`)

*(For complete historical tables, prime lists, and per-track benchmarks, see [`LonelyRunner/Sieve/BOUNDS.md`](LonelyRunner/Sieve/BOUNDS.md) and [`ideas/SUMMARY_k12_k21_provable_improvements.md`](ideas/SUMMARY_k12_k21_provable_improvements.md).)*

| `k` (`n`) | Status in This Repo | Sound `W`-Sliced `log B` (`Track P` / `Track G`, `baseLcm`) | Prime-Power Bonus (`q2_7c` / `5c_7c`) | Tight-Lift / Orbit Lean Closure | Primary Module / Evidence |
|---:|---|---:|---:|---|---|
| **≤ 6** (`≤ 5`) | **Proved in Lean 4** *(pure kernel)* | — | — | — | `SmallCases.lean`, `SixRunners.lean` |
| **7–11** (`6–10`) | **Proved in Lean 4** *(`CoverChecker` / `FastSieve` shards)* | `33.37`–`137.54` (`P`) | — | — | `SevenRunners.lean`–`ElevenRunners.lean` |
| **12** (`11`) | **Proved in Lean 4** *(uncond. `W`-sliced `35p`, `4.59s` EMPTY)* | `177.40` / **`173.71`** | `+6.29` / `+9.51` | `Q₀ = 505` *(exact min)* | `TwelveRunnersStaged.lean`, `TwelveRunners.lean` |
| **13** (`12`) | **Proved in Lean 4** *(uncond. `W`-sliced `38p`, `47.49s` TIGHT)* | `222.90` / **`214.55`** | `+8.85` / `+12.07` | Prime `k` (`TightOrbit`) | `ThirteenRunnersW.lean`, `ThirteenRunners.lean` |
| **14** (`13`) | **Solver-verified + Lean glue** *(`45p` `474.7s` EMPTY; uncond. `52p < 300`)* | `274.53` / **`265.37`** | `+8.85` / `+12.07` | **`Q₀ = 771`** *(exact min)* | `FourteenRunnersW.lean`, `MultiRankWTest.lean`, `CompositeTightK14.lean` |
| **15** (`14`) | **Fleet-verified & audited** *(`52p`, `203/203` EMPTY, `316M` L1, `1.09B` lifts)* | `333.04` / **`314.36`** | `+8.85` / `+12.07` | **`Q₀ = 901`** *(exact min)* | `tools/fleet/audit_k15.json`, `CompositeTightK15.lean` |
| **16** (`15`) | **Fleet-verified & audited** *(`62p`, `436/436` EMPTY, `5.56B` L1, `37.75B` lifts)* | `386.26` / **`375.31`** | `+8.85` / `+12.07` | `Q₀ = 881` *(exact min)* | `tools/fleet/audit_k16.json`, `CompositeTightLow.lean` |
| **17** (`16`) | **Bounds + Gates + Tight-Orbit ready** *(Toner 2025 proved `k=17`)* | `447.04` / **`441.35`** | `+11.69` / `+14.91` | Prime `k` (`TightOrbit`) | `StagedCellsW17.lean`, `PrimePowerGate.lean` |
| **18** (`17`) | **Bounds + Gates + Tight-Lift closed** *(Silver 2026 proved `k=18`)* | `523.05` / **`512.66`** | `+11.69` / `+14.91` | **`Q₀ = 1621`** *(exact min)* | `StagedCellsW18.lean`, `CompositeTightK18.lean` |
| **19** (`18`) | **Bounds + Gates ready** *(beats Silver `606.20` by `-13.02` nats; Silver 2026 proved `k=19`)* | `607.91` / **`593.18`** | `+14.63` / `+17.85` | Prime `k` (`TightOrbit`) | `StagedCellsW19.lean`, `PrimePowerGate.lean` |
| **20** (`19`) | **Open frontier — Bounds + Gates + Tight-Lift closed** *(`-30–34%` list cost)* | `706.25` / **`681.05`** | `+14.63` | **`Q₀ = 1901`** *(exact min; `u19Base` `2081`)* | `StagedCellsW20.lean`, `CompositeTightK20.lean` |
| **21** (`20`) | **Open frontier — Bounds + Gates + Tight-Lift closed** *(`-27–31%` list cost)* | `815.32` / **`781.73`** | `+14.63` | **`Q₀ = 7141`** | `StagedCellsW21.lean`, `CompositeTightK21.lean` |

- Every `k = 12..20` Track `G / baseLcm` bound sits within **`+0.005..+0.030` nats** of its exact `R++` (`M = 512`) floor (`k = 21` within `+0.55` nats).
- Combining the latest `W`-sliced bounds (`StagedCellsW*`) with unobstructed prime-power gates (`PrimePowerGate.lean`: `5³ = 125`, `7³ = 343`, `11²..19²`) drops **2–4 top floor primes** across `k = 12..21` (`k = 20`: `119 → 115` primes, `p_max = 739 → 709`; `k = 21`: `135 → 131` primes, `p_max = 829 → 811`).
- Every composite `k ∈ {12, 14, 15, 16, 18, 20, 21}` (plus `u19Base`) has a pure-kernel Lean 4 tight-lift closure (`CompositeTight*`) wired to `CompositeTightBridge.lean`.

---

## Architecture

- **`LonelyRunner/`** — Top-level `LonelyRunnerConjecture k` statements (`Basic.lean`, `Reductions.lean`, `SmallCases.lean`, `SixRunners.lean`–`FourteenRunnersW.lean`).
- **`LonelyRunner/Sieve/`** — Formalized Rosenfeld / `W`-sliced `R++` sieve stack:
  - Geometry & dispatch: `FlagGeometry.lean`, `GcdShiftGen.lean`, `LemmaWPlus.lean`, `FlagDispatch.lean`, `PddWaste.lean`, `RppWSlice.lean`, `SchurShapeW.lean`.
  - Relation-rank caps & staged certificates: `RelationCaps*.lean`, `GenumCaps*.lean`, `BudgetTablesW*.lean`, `SchurShapeWCerts*.lean`, `StagedCellsW*.lean`.
  - Divisibility gates & tight-lift closures: `PrimeGate.lean`, `PrimePowerGate.lean`, `TightOrbit*.lean`, `CompositeTight{Orbit,Base,Low,RUP,K14,K15,K18,K20,K21,Bridge}.lean`.
- **`tools/solver/`** (`lr-solver`) — High-performance Rust cover/lift sieve engine supporting primes up to `p ≤ 1281` (`640`-bit `BitSet10`), ARM64 NEON, x86-64 AVX2 (`x86-64-v3`), Apple Metal GPU (`metal/`), and NVIDIA CUDA `sm_120` (`cuda/`), with orderly generation (`O3/O4/O5`), weighted-gain pruning, clique/HW bounds, and simultaneous CPU+GPU work-stealing.
- **`tools/wbounds/`** (`lr-wbounds`) — Pure-`std` Rust builder and exact-rational verifier for `W`-sliced `R++`, `SchurShapeW`, `RelationCaps`, and Stage-2 `PB → PD` certificates.
- **`tools/genum/`** (`lr-genum-v2.0.0`) — Exhaustive odd-ternary relation-lattice enumerator and Theorem K Bernstein refuter backing `GenumCaps*.lean`.
- **`tools/fleet/`** — SQLite + HTTP shard queue (`server.py`), multi-platform CPU+GPU worker with configurable utilization (`worker.py`, `--util-pct`), 1% independent replay auditor (`audit.py`), and Windows setup guide (`WINDOWS_SETUP.md`).
- **`scripts/`** — Certificate emitters, SAT/MILP prime-power gate screening (`pp_gate_sat.py`, `cdcl_sat.c`), and tight-lift tree/RUP builders (`build_tight_tree.py`, `build_u19_tight_certs.py`).

---

## Trust Boundaries & Axiom Hygiene

| Layer | Trust / Axiom Footprint | Scope |
|---|---|---|
| **Pure-kernel Lean 4** | Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) | All `W`-sliced geometry bounds (`StagedCellsW*`, `RelationCaps*`, `FlagDispatch`, `LemmaWPlus`), all prime-power gates (`PrimePowerGate`, `135/135` theorems), and all composite tight-lift closures (`CompositeTight*`). |
| **Track `G` relation caps** | Parameterized on `GenumCaps.HasRelationCellCaps` | Backed by exhaustive Rust `tools/genum` enumeration (`admitted_bases = 0`). Track `P` has **zero** `GenumCaps` hypotheses. |
| **Lean `native_decide` shards** | `Lean.ofReduceBool` | `k = 7..11` (`CoverChecker` / `FastSieve` shards). |
| **External Rust sieve bridge** | `rustEmptyLog_sound` / `rustTightLog_sound` / `rustTightLiftLog_sound` | `k = 12..14` Lean theorems (`TwelveRunnersStaged`, `ThirteenRunnersW`, `FourteenRunnersW`); `k = 15, 16` fleet runs independently audited via 1% Mac replay (`tools/fleet/audit_k{15,16}.json`). |

---

## Quick Start

### Verify Lean 4 Modules
Target specific modules rather than bare `lake build LonelyRunner` (which rechecks `native_decide` shards in `EightRunners` / `ElevenRunners`):

```bash
# Unconditional W-sliced bounds, prime-power gates, and composite tight-lift closures
lake build LonelyRunner.Sieve.PrimePowerGate LonelyRunner.Sieve.RelationCaps \
  LonelyRunner.Sieve.StagedCellsW20 LonelyRunner.Sieve.StagedCellsW21 \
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
- **Latest `k = 12..21` mathematical improvements summary:** [`ideas/SUMMARY_k12_k21_provable_improvements.md`](ideas/SUMMARY_k12_k21_provable_improvements.md)
- **Windows CUDA/AVX2 fleet setup:** [`tools/fleet/WINDOWS_SETUP.md`](tools/fleet/WINDOWS_SETUP.md)
- **Cluster benchmarks & `k = 17..21` runtime projections:** [`tools/fleet/BENCHMARK.md`](tools/fleet/BENCHMARK.md)

### Attribution
The prime-divisibility sieve framework builds on **Matthieu Rosenfeld (2025)** (*The Lonely Runner Conjecture holds for eight runners*, and subsequent extensions by **Allikvere** for `k = 16` and **Toner** for `k = 17`). The `W`-sliced `R++` geometry, `PddWaste` p-adic bonus, `SchurShapeW`, `RelationCaps` / Theorem K Bernstein refutation, `tools/genum` relation enumeration, and composite tight-lift `interval_model` framework are adapted from **David H. Silver's** MIT-licensed [`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner) (`k = 18`: Zenodo [`10.5281/zenodo.24662550`](https://doi.org/10.5281/zenodo.24662550); `k = 19`: Zenodo [`10.5281/zenodo.24822932`](https://doi.org/10.5281/zenodo.24822932)).
