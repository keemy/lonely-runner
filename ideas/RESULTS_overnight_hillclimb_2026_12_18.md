# Overnight Round 7 + Hill-Climb Results (`2026-12-18`)

Comprehensive closeout of the overnight native-Swarm campaign executing **Round 7** (`Tier 1` + `Tier 2`) and multi-track hill-climbing across **Analytic Nats (`k = 19..21`)**, **`lr_hybrid` (Algo + CUDA)**, and **`lr-solver` (Algo)**, with all winners verified, Lean-built, pushed to `origin/main`, and deployed live to the 5-PC GPU fleet (`cafe-1..4` RTX 5060 Ti `sm_120`, `office-1` RTX 3070 Ti `sm_86`).

---

## 1. Analytic Bounds & Pure-Kernel Lean Foundations

| Item | Result | Verification & Trust Footprint |
|---|---|---|
| **`k = 20 → 618.09`** (`61809 / 100`, **`-3.41` nats** vs `621.50`) | Swaps top prime `p = 739 → 23` via `529 = 23²` (`10.6×` cheaper, `~500` 1-GPU-h saved); `104p`, `p_max = 719`, `log = 618.091 > 618.09`. | `StagedCellsN2Delta20_618` (`81` chunks, `766.90 MB`, `30m 44s` Lean, `18,686` jobs) + `PlannedCerts.k20_planned_endpoint` PASS (`051604c`). |
| **`k = 21 → 708.88`** (`17722 / 25`, **`-6.62` nats** vs `715.50`, `-16.12` vs `725.00`) | Retires top prime **`p = 839` without `667 = 23 × 29`** (`116p`, `p_max = 829`, `log = 708.881 > 708.88`). | `StagedCellsN2Delta21_708` (`22` rounds, `110` chunks, `1,114.45 MB`, `39m 53s` Lean, `18,746` jobs) + `PlannedCerts.k21_708_planned_endpoint` PASS (`19,152` jobs). |
| **`SpecConeV5R6Hi.lean`** (`294` lines) | Pure-kernel `SpecConeV5` upgrades: `(19, 6, 18..19) → 35000` (from `47878 / 53510`) and `(20, 6, 19..20) → 30000` (from `53510 / 59806`). | Strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide` (`18,490` jobs, `9fad40b`). |
| **`GenumCapsN2_K21_R5_199.lean`** (`64` lines) | Exhaustive `lr-genum` verification of all 12 `n = 20, r = 5, a = 9..20` cells down to `maxg = 199` (`313` profiles, `1.28B` leaves, `0` admitted bases, `0` orbits; preserves `(5, 8) = 139`). | Pure-kernel `decide +kernel`, `0` `sorry`, `0` `native_decide` (`18,396` jobs, `d449c94`). |
| **`GenumCapsN2_K{20,21}_R5_329.lean`** + **`tools/genum` `Ratio` fix** (`#7`) | Fixed genuine `i128` overflow in `tools/genum/src/thmk.rs` `Ratio` (`14/14` tests PASS); independently verified 22 cells (`2.69B` leaves, `0` orbits). | Pure-kernel `decide +kernel`, `0` extra axioms (`18,400` jobs, `1c121cb`). |
| **`RelationCapsFifthRow.lean`** (`2,200` lines) | Pure-kernel 5th-row / rank-5 SOS refutation framework (Round 7 `#4`). | Strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide` (`18,354` jobs, `0a35020`). |
| **`tools/n2synth/` upgrades & `RppSubCache` fix** | Added `k = 21` `stage1_ge` default (`#12`), `K21_R5_199` / `K21_R5_329` / `K20_R5_329` presets + `SpecConeV5R6Hi` wiring, and fixed `RppSubCache.r2`/`s2` `ge_list` under-keying bug caught by Lean on `N18f` (`[1, 41/40]`, `j = 2, s = 0, k_g = 18`). | `14/14` `cargo test --release` PASS, `0` warnings; `TestRegion.lean` + full `StagedCellsN2Delta21_708` PASS. |

### Analytic Negative Results & Next-Wave Targets
- **`k = 19 → 529.45` (`#8`) — BLOCKED:** Support-8 `dKer = 3` orbits (`g = 418, 642, 645`) fail both `#4` (`RelationCapsFifthRow`) and `#11` because `u ∈ {1, 2}` has large `(-1/2)^u`; `[0.975, 1]` bounces back to `(5, 8) < 334`. `k = 19` stays at `535.90` (`p_max = 661`, retiring `{613, 683}`).
- **Pure `k = 20 → 614.95` (retiring `p = 739` without `529 = 23²`) — READY FOR NEXT WAVE:** All 6 sentinels passed with `(19, 6, 18..19) <= 45000` (already proved at `35000` in `SpecConeV5R6Hi.lean`!) + `(19, 5, 8..19) <= 199` (`(5, 10..19)` 0 orbits; `(5, 8)` 4 standard SOS orbits; `(5, 9)` 2 `RelationCapsFifthRow` orbits).
- **`k = 21 → 702.15` (retiring `p = 829`):** `703 → 702.15` passes `r = 5, 7, 8` alone and fails only `r = 6, a ≤ 18` caps in `Cells20.lean`.

---

## 2. `lr_hybrid` Algorithmic & CUDA Hill-Climb (3 Stacked Verified Wins — Live on All 5 GPU PCs)

| Wave / Commit | Improvements | Measured Speedup & Verification |
|---|---|---|
| **Wave 1 (`bfa7f8a`, Round 7 `#2`, `#5`, `#6` + OOM fix)** | `pair_covers_idx` (`#2`), recursive `f = 2` pair tail (`#5`), transposed `lift_two` (`#6`), plus streaming Phase 1 flushes + capped `local_next` + `dfs_close_node` spill fixing `k = 19 p = 199` OOM (`54.2 GB → 142.7 MB` max RSS). | **`8.10×` Phase 2** on `k = 19 p = 239`, **`13.57×` Phase 2** on `p = 233` (stacked on top of Round 6's `5.33×`!). `20/20` tests PASS, `0` warnings. |
| **Wave 2 (`d797514`, Algo Wave 2)** | Bit-parallel transposed SAT (`OddTimeColumns::run_bits::<4/8/16>`), exact `u = 1 + m` unit-orbit symmetry breaking at `e ≥ 2`, fixed `two_ok` `.min(14)` truncation, and `sync_channel(2)` GPU Phase 1 / CPU Phase 2 pipelining. | **`1.21×–1.97×` GPU E2E** (`1.76×–3.54×` Phase 2; `k = 20 p = 239` exposed Phase 2 cut to `62.4 ms` out of `9.99 s`). `20/20` tests PASS, bit-exact parity. |
| **Wave 3 (`7dd7d98`, CUDA Kernel Wave)** | Tight `nw5` (`28w/SM` vs `18w/SM` on `p = 263..317`) and `nw7` (`24w/SM`) CUDA kernels in `tools/solver/cuda/{hybrid_dfs.cu,hybrid_cuda_bridge.cu}`, SMEM `o45`/stats offload, `min_mask` + canonicality early-exit. | **`1.395×` net GPU Phase 1** (`1.410×–1.687×` on `p = 263..317`, `1.230×` `nw7`, `1.166×` `nw8`, `1.097×` `nw4`). `20/20` CUDA tests PASS, `9/9` shard parity PASS, `0` warnings. |

*Note on `k = 19 p = 199` (`k19_fs_hyb`):* OOM is completely fixed (`142.7 MB` RSS), and `p = 199` hits a genuine length-16 partial-node survivor at `max_e = 6`, so `p = 199` remains paused at `max_e = 6` (needs `--max-e 7` or `lr-solver` if ever required).

---

## 3. `lr-solver` Algorithmic Hill-Climb (Waves 1 & 2 — Live on All 5 GPU PCs)

| Wave / Commit | Hypothesis / Change | Measured `sm_120` Result |
|---|---|---|
| **Wave 1 (`d449c94`, `S1` — WINNER)** | `tools/solver/src/solver.rs:1485`: scoped `LR_C3_NW12_REM8` to `n <= 18` so heavy `k = 20` (`n = 19`) `nw12` primes offload cleanly at `rem = 9` instead of over-splitting on CPU to `rem = 8`. | **`1.448×` real `sm_120` wall-clock speedup** on heavy `k = 20 p = 739` (`11.02s → 7.61s`; `15.4×` fewer GPU items `23.15M → 1.50M`; `2.60×` fewer GPU nodes `123.19M → 47.47M`; `0` regressions on `k = 18..21`; `100%` `k = 12 p = 151` GPU parity). Deployed to all 5 GPU PCs (`sm_120` + `sm_86`). |
| **Wave 1 & 2 NO-GOs (cleanly reverted)** | Tested `H3+H7`, `H8/H4`, `H9`, `S2`, `S3`, `W2-A` (`gpu_rem=10`), `W2-B` (CPU prefix `rem>=10` dualinh/preprune/rounds), and `W2-C` (`rem=6..9` wgain rounds/early-stop/slack-gated lookahead) on `sm_120`. | All `≤ 1.006×` or regressions; `95–98%` of `cover_dfs_fastlog` nodes sit at `rem = 6..9` where `R = 9` + `P19(35, 3)` is a tight Pareto optimum. |
