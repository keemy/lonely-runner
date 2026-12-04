# `ideas/`: specs, solver patches, and research notes

Summary & disproved graveyard: [`../IDEAS.md`](../IDEAS.md). Lean claims / roadmap: [`../LonelyRunner/Sieve/HANDOFF.md`](../LonelyRunner/Sieve/HANDOFF.md). Bounds & prime sets: [`../LonelyRunner/Sieve/BOUNDS.md`](../LonelyRunner/Sieve/BOUNDS.md).

## Core Solver & Proof Specs (Landed in `tools/solver` and `LonelyRunner/Sieve/`)

| File | Scope & Status |
|---|---|
| [`PLAN_k18_k19.md`](PLAN_k18_k19.md) | Baseline sharded solver run plan (`lr-solver`), env vars, checkpointing, and pilot recipe. |
| [`A_capacity_pruning.md`](A_capacity_pruning.md) / [`.patch`](A_capacity_pruning.patch) | Capacity pruning + look-ahead (**LANDED**: `LR_CAP=2`, `CapPrune.lean`). |
| [`L_lift_prune.md`](L_lift_prune.md) / [`.patch`](L_lift_prune.patch) | Lift-subtree witness intersection prune (**LANDED**: `LR_LIFT_PRUNE=1`, `LiftPrune.lean`). |
| [`M_composite_moduli.md`](M_composite_moduli.md) / [`.patch`](M_composite_moduli.patch) | Composite modulus `ell_primes` fix (**LANDED** in `math.rs`; `361` usable at `k = 16`). |
| [`O_orderly_root_rule.md`](O_orderly_root_rule.md) / [`O_orderly_round8.patch`](O_orderly_round8.patch) / [`ALL_k18_k19.patch`](ALL_k18_k19.patch) | Orderly O4 + LEAF (`fix0` off) + sharding + `knuth`/`klift` (**LANDED** in `tools/solver`; `Orderly.lean` math core DONE; `FastSieve` wiring open). [`O_orb_check.py`](O_orb_check.py) verifies orbit equality; [`ORDERLY_PROGRESS.md`](ORDERLY_PROGRESS.md) tracks Lean O. |
| [`B_tight_orbit_kill.md`](B_tight_orbit_kill.md) / [`B_tightgen.c`](B_tightgen.c) | Polynomial-method tight-orbit kill at `Kp` (**LANDED** for `k = 19` `p ≥ 331`, `TightOrbitLrc1.lean` `p ≤ 1025`). |
| [`T_binary_lift_tight_orbit.md`](T_binary_lift_tight_orbit.md) / [`T_c2check.c`](T_c2check.c) / [`T_c2inc.py`](T_c2inc.py) | Toner Prop C.2 binary-lift tight orbit (**LANDED** in `WeightedShiftC2.lean` `c2Cert`). |
| [`W_weighted_shift.md`](W_weighted_shift.md) / [`.patch`](W_weighted_shift.patch) | Toner Lemma C.3 weighted shift for composite `d ∣ ell * p` (**LANDED** in `WeightedShiftC2.lean` and `LR_WSHIFT=1`). |
| [`R22_reduced_cost_fixing.md`](R22_reduced_cost_fixing.md) / [`R24_fast_lp_cut.md`](R24_fast_lp_cut.md) | RCF + R24 packing-dual simplex LP + warm start (**LANDED** in `lp.rs` / `lpw.rs` and upgraded by `lp_active.rs` `LR_LPACTIVE=1`). |
| [`R25_floor_screen.md`](R25_floor_screen.md) | Multi-`k` `LR_WSHIFT=1` floor screener (`scripts/screen_floor.py`) results for `k = 18, 19`. |
| [`S4_staged_bounds_k16_k21.md`](S4_staged_bounds_k16_k21.md) | **Wave 3–4 (`S4` LANDED):** KZ prefix-pooling + `R++` (`M = 16`) + honest `H₀`-free multi-stage T8 `PB → PD` optimization (`k = 16..21`) feeding `StagedCells.lean` (`30,708` lines). |
| [`S4_staged_bounds_k7_k15.md`](S4_staged_bounds_k7_k15.md) | **Lower-`k` (`S4` LANDED):** single-cell `r = 0` KZ-pooling + `R++` (`M = 16`, `s = 0`) + `H₀`-free multi-stage T8 `PB → PD` thresholds (`k = 7..15`) feeding `StagedCellsLow.lean` (`15,439` lines). |

## Archived Round Diaries, Prototypes & Historical Notes

- **Round 18–21 floor & cluster logs:** [`R18_tight_orbit_and_floor.md`](R18_tight_orbit_and_floor.md), [`R19_floor_screens.md`](R19_floor_screens.md), [`R20_floor_full_trees.md`](R20_floor_full_trees.md), [`R20_adaptive.sh`](R20_adaptive.sh), [`R20_shard.sh`](R20_shard.sh), [`R21_runs.md`](R21_runs.md) (empirical finding: 2-adic non-tight ladders need `ℓ = 64/96/192` below `p ≈ 149`; `c2Cert` closes `k = 19` tight orbits down to `p = 61`).
- **Round 22–24 solver prototypes & barrier notes:** [`R22_connections_survey.md`](R22_connections_survey.md), [`R22_rcf.patch`](R22_rcf.patch), [`R22_rcf_proto.py`](R22_rcf_proto.py), [`R22_rcf_root_check.py`](R22_rcf_root_check.py), [`R23_lp_bound_top_primes.md`](R23_lp_bound_top_primes.md), [`R23_uniform_lemma_track_A.md`](R23_uniform_lemma_track_A.md), [`R24_lpcut.patch`](R24_lpcut.patch), [`R24_lp_cold.rs`](R24_lp_cold.rs), [`R24_lpw.rs`](R24_lpw.rs), [`T_c2inc_nows.py`](T_c2inc_nows.py), [`LISTS_k14_k19.md`](LISTS_k14_k19.md).
- **Disproved / dead-end notes:** see [`../IDEAS.md` §3](../IDEAS.md) (Freeze-6 `ρ = 4/5`, `p²`, `O + fix0`, SAT/CP-SAT, Bohr small heights, uniform Track A, R25 `0-½` CG cuts on CPU).
