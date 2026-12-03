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

### Round 17 (2026-12-01)
- [`T_binary_lift_tight_orbit.md`](T_binary_lift_tight_orbit.md) + [`T_c2check.c`](T_c2check.c): Toner Prop C.2. It closes the k = 19 tight orbit at every prime 163..317 with j ≤ 2, and Lean needs only CRT glue. **Ready.**
- [`W_weighted_shift.md`](W_weighted_shift.md) + [`W_weighted_shift.patch`](W_weighted_shift.patch): Toner Lemma C.3 for composite d | ℓ. With it, sampled shards at p = 211/233, ℓ = 16/32 show 0 non-tight survivors. Below about 200 it doesn't help.
- Budget warning: k = 19 is still 125–171 nats short with a usable floor of 163–211. See IDEAS.md Round 17.

### Round 18 (2026-12-01)
- [`R18_tight_orbit_and_floor.md`](R18_tight_orbit_and_floor.md): W is proven sound by brute force. C.2 closes the k = 19 tight orbit at every prime 61..317 (j ≤ 5). The non-tight floor is about 113–139 with W and ℓ = 32/64, from samples. The k = 19 gap is now a cost problem (3.5e8–1.05e9 box-core-h), not a nat gap. k = 18 costs about 1.1e7.
- [`T_c2inc.py`](T_c2inc.py): incremental C.2 checker. It supersedes `T_c2check.c` for j ≥ 3.
- The Round 17 claims "k = 19 125–171 nats short", "p < 157 j ≥ 3 times out" and "≤ 199 floods" are **superseded**.

### Round 19 (2026-12-01)
- [`R19_floor_screens.md`](R19_floor_screens.md): fixes the "0 non-tight" parser bug in the sample tables. Real non-tight survivors were found at k = 19 (149 and 127 at ℓ = 32) and at k = 18 (113 at ℓ = 64). ℓ = 64 or ×3 lifts clear them in the tested items. No floor prime is proven usable yet; the heuristic k = 19 floor is still 113. Lift cost was measured and is negligible for the totals (k = 19 3.5e8, k = 18 1.07e7 + 1.9e5 B).

### Round 20 (2026-12-01)
- [`R20_floor_full_trees.md`](R20_floor_full_trees.md): k = 19 p = 113 ℓ = 64 full tree is 205/223 items clean with 0 survivors (head still running). k = 19 p = 127 ℓ = 64 sample is clean. k = 18 p = 113 fails at ℓ = 64, and an adaptive ×3 (2⁵·3) clears the failing item. Includes the adaptive ×2/×3 rule from survivor 2-adic valuations, and the commands to finish on a cluster. Cost table unchanged.
- [`R20_adaptive.sh`](R20_adaptive.sh) + [`R20_shard.sh`](R20_shard.sh): per-item adaptive ladder and sharded runner (with the fixed `non_tight=` parse).

### Round 21 (2026-12-01)
- [`R21_runs.md`](R21_runs.md): p = 149 at ℓ = 96 has 0 survivors in 2.68e7 covers (timeout), so it is likely usable, not proven. 18:10 (UTC+8) check: k = 19 p = 113 is 209/223 EMPTY (items 0–3 now EMPTY; 4–17 left); p = 127 is 248/413 EMPTY; k = 18 p = 113 adaptive is 209/407 EMPTY at 2⁶; 101/107 probes are all TIMEOUT so far, 0 survivors. Cluster commands are in the doc.

### Round 22 (2026-12-01)
- [`R22_connections_survey.md`](R22_connections_survey.md): cross-field survey and tests: ILP reduced-cost fixing, SAT/CP-SAT, Bohr/Diophantine heights, k=18→k=19 coupling, mixed-radix C.2, additive combinatorics, large sieve, plus a cost-sensitivity table. Only reduced-cost fixing survives, and it is incremental.
- [`R22_reduced_cost_fixing.md`](R22_reduced_cost_fixing.md), [`R22_rcf.patch`](R22_rcf.patch) (`LR_RCF=1`, scratch r17 solver base), [`R22_rcf_proto.py`](R22_rcf_proto.py), [`R22_rcf_root_check.py`](R22_rcf_root_check.py): sound, with 1.4–1.75× fewer nodes but only 1.0–1.1× wall time with orderly at n ≤ 10. Benchmark at n=17/18 before landing.

### Round 23
- R23_lp_bound_top_primes.md — LP bound prunes all rem<=7/8 nodes at the top primes (266–293x fewer nodes); needs a fast custom LP to win in wall time. **Top lead.**
- R23_uniform_lemma_track_A.md — exact lemma for a uniform-in-p proof, where it is ineffective, p0scan data. Verdict: barrier.

### Round 24
- R24_fast_lp_cut.md: fast LP cut + LP-RCF + warm start. Sound (HiGHS-checked, covers identical), ~2.1–2.4x CPU at k=19 p=821, ~1.9–2.3x at k=18 p=701, 100–350x fewer nodes. **GO.** Patch R24_lpcut.patch (+ R24_lpw.rs, R24_lp_cold.rs).
