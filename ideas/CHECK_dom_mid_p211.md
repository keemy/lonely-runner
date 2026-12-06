
## 10. LR_DOM_MID sanity check (r29-silver SPEED_dom_mid.patch), k20 p=211 ℓ=140
- Build: a copy of r29-silver/solver_b (patch applied) built in r29-bench/dommid/solver with its own target. In the same binary, LR_DOM_MID=0 is the default and 1 is the patch.
- Note: the patch does not apply cleanly to the bench snapshot. Hunk 4 (the EOF append) fails, so apply it to solver_b's base.
- Run settings: O4 + DI10, LR_SPLIT_DEPTH=4 (3433 items), 1 thread. Caps: 120 s for mid=1, 150 s for default. Logs: dommid/shards.log and shards2.log.

| shard | DOM_MID=1 | default |
|---|---|---|
| 2600 | EMPTY 1.18 s | EMPTY 1.17 s (identical stats) |
| 3400 | EMPTY 1.17 s | EMPTY 1.16 s (identical) |
| 1716 | **EMPTY 3.6 s** (63 nodes, 490k lifts) | no result: killed at 180 s; ignores --timeout-ms |
| 0 | TIMEOUT 120 s, 968 cover nodes, 24M lifts | TIMEOUT 154 s, **14** cover nodes, 2.0e10 lift_prunes |
| 517 | TIMEOUT 120 s, 558 nodes | killed at 180 s, no output |
| 1201 | TIMEOUT 120 s, 9440 nodes | killed at 180 s, no output |

- Steps 2,5,7 (ℓ=70), same shards, 60 s:
  - DOM_MID: 1716 EMPTY 1.3 s; shard 0 SURVIVOR at the cap; 517 and 1201 TIMEOUT.
  - Default: no output in any of the four, killed at 70 s.
- Whole p=97 and p=113, steps 2,5,7: DOM_MID TIMEOUT at 90 s, enumeration-bound (20M lifts). Default killed at 100 s.

Verdict:
- No status disagreement anywhere both finished, but only trivial shards finished on both sides. Default can't finish the non-trivial shards.
- DOM_MID is 50-70× faster on the one non-trivial EMPTY shard. On stuck shards the bottleneck moves from lift_prunes (1e10) to lift enumeration (~2e5 lifts/s, thousands of l1 covers).
- The soundness evidence remains silver's small-n orbit-exact checks.
- Side finding: the default intermediate-step lift does not poll the deadline (--timeout-ms overrun by >30 s).
