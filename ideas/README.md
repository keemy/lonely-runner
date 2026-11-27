# `ideas/`: self-contained specs & patches for validated sieve ideas

Summary & disproved graveyard: [`../IDEAS.md`](../IDEAS.md). Lean claims / roadmap: [`../LonelyRunner/Sieve/HANDOFF.md`](../LonelyRunner/Sieve/HANDOFF.md). Published bounds: [`../LonelyRunner/Sieve/BOUNDS.md`](../LonelyRunner/Sieve/BOUNDS.md). **Target is `k = 18 / 19`** (do not replay Allikvere/Toner `k = 16 / 17`).

**Current status:** `A`, `L`, `M`, AND `ALL_k18_k19.patch` (`O8 + LR_SHARD + knuth + klift`) are **all landed** in `tools/solver`, and `ZonotopeL4.lean` + `ZonotopeAssembly.lean` (`DualCap+V2` `k = 7..19`, unconditional `L₄` `k = 15..19`, dropping `p = 719` at `k = 18` and `p = 827` at `k = 19`) are **landed** in Lean.

**Next (ranked):**
1. **Lean O** (`exists_orderly_canonical_improper` without `fix0` + `FastSieve` soundness + `OP_ORDERLY_CUT` in LRC1).
2. **`k = 19` Idea B searches** with real `steps` (`p ≥ 331`; BitSet4 to `509`; LRC1 orbit-leaf replay for `p ≥ 513`; drop/replace `p ≤ 317`).
3. **`k = 18` cover search & GPU port** (direct `[2,3,3]` + L kills tight orbit at `p ≥ 307`; GPU port of cover DFS to make ~1.85e6 / ~3.7e7 M5-core-h tractable).

| file | status & what it covers |
|---|---|
| [`PLAN_k18_k19.md`](PLAN_k18_k19.md) | Run plan for `k = 18 / 19` with A, B, L, M, O: validation, env vars, sharding/checkpointing, core-hour model, pilot recipe, Lean to-do. |
| [`ALL_k18_k19.patch`](ALL_k18_k19.patch) | **LANDED in `tools/solver`** (`O8 + LR_SHARD + knuth + klift`). Kept as reference diff. |
| [`A_capacity_pruning.md`](A_capacity_pruning.md) / [`.patch`](A_capacity_pruning.patch) | Counting/look-ahead cuts in level-1 cover DFS (**LANDED** in `tools/solver` `LR_CAP=2` and Lean `FastSieve.capOK` / `CapPrune`). |
| [`L_lift_prune.md`](L_lift_prune.md) / [`.patch`](L_lift_prune.patch) | Sound subtree prune in lift DFS (**LANDED** in `tools/solver` `LR_LIFT_PRUNE=1` and Lean `LiftPrune`). |
| [`M_composite_moduli.md`](M_composite_moduli.md) / [`.patch`](M_composite_moduli.patch) | Composite modulus `d = q` fix (**LANDED** in `tools/solver/src/math.rs`). Only audited for `k = 16` (`361` clean; `81..343` withdrawn). |
| [`O_orderly_root_rule.md`](O_orderly_root_rule.md) / [`O_orderly_round8.patch`](O_orderly_round8.patch) | Unit-orbit dedupe O4 + LEAF with `fix0` forced off (**LANDED** via `ALL_k18_k19.patch`; Lean O open). Never set `LR_ORDERLY` when emitting Lean certs. *(Older `O_orderly_root_rule.patch` is superseded by round-8.)* |
| [`O_orb_check.py`](O_orb_check.py) | Orbit-equality verification script for orderly runs. |
| [`B_tight_orbit_kill.md`](B_tight_orbit_kill.md) / [`B_tightgen.c`](B_tightgen.c) | Kill lifts of `(1..n)` at level `(n+1)p`. **Mandatory for `k = 19`** (`K = 19` prime; Lean stage-1 landed). At `k = 18`, composite `K = 18` fails small primes and direct `[2,3,3]` + L replaces B at `p ≥ 307`. |

### Disproved / Dead Ends (removed from planning — see [`../IDEAS.md` §3](../IDEAS.md))
- **Freeze-6 18-point `ρ = 4/5` zonotope** (`ProductBoundRho` / `KannanCover`): **disproved** (replaced by landed `ZonotopeL4` + `ZonotopeAssembly`).
- **`p²` multiplicity (`C`)**: all tested sub-lemmas (`Kp`, `P*(2)`, composite-`K` tower, bounded BS families, fiberwise shifts, coarse `IT`) **disproved**, and all proof/compute routes **dead** at `k = 18 / 19`. Budget strictly without `p²`.
- **LP certificates, large-`p` rigidity (`R`), Fourier global product bounds, Beck–Everett mod-`p` sieves, `O + fix0`, `k = 16` composites `81..343`**: **disproved / dead**.
