# Round 21: p = 149 at ℓ = 96, the k = 19 p = 113 head, full k = 19 p = 127 and adaptive k = 18 p = 113 trees, and probes below 113

Raw logs are on the box under `/workspace/lr-ideas/work/r21/` and `r20/`.
- `sh_*.raw` has one line per split-4 work item: `item status time_ms l1_covers lifts collected non_tight [example]`.
- `mk.py` regenerates the table in §2. `notes.md` is the milestone log.

Solver: the round-17 scratch build (W + `LR_SKIP_TIGHT`). It was rebuilt after the box was replaced, and the rebuild reproduces k = 18 p = 113 item 9 exactly (SURVIVOR, 1768 covers, 84,553,136 lifts). Every run `unset`s and then sets `LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1`. **These are screening runs, not certificates.** n = 18 is k = 19 and n = 17 is k = 18.

## 1. p = 149, k = 19, ℓ = 96 = 2⁵·3: full tree TIMEOUT, 0 survivors
`TIMEOUT … p=149 steps=[2,2,2,2,2,3] ell=96 time=5400004 ms cover_nodes=10,968,202 l1_covers=26,762,752 lifts=13,836,435,877 threads=2`
- **0 non-tight survivors in 2.68e7 level-1 covers**, after 3 core-hours on the shared box.
- For comparison, the round-19 ℓ = 32 tree of the same prime hit SURVIVOR within its first 1.48e7 covers.
- So ×3 kills the 149 family in at least the first 1.8× of the ℓ = 32 tree's covers. The tree did not finish, so this is **not proven. 149 is likely usable at ℓ = 96.**
- To finish it, split it into 413-style shards (`LR_SPLIT_DEPTH=4 LR_SHARD=i/N`) on the M5 or a cluster.

## 2. Per-prime verdicts (exact counts at write time)
| k | p | ℓ | run | result |
|---|---|---|---|---|
| 19 | 113 | 64 | full tree, 223 items | 209/223 EMPTY, 0 SURVIVOR, non-tight collected 0, ≈4.14e+07 l1 covers summed over all attempts. Unfinished: [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] |
| 19 | 127 | 64 | full tree, 413 items (descending) | 248/413 EMPTY, 0 SURVIVOR, 0 TIMEOUT, non-tight 0, 521552 l1 covers. Remaining: 165 items (head) |
| 18 | 113 | adaptive (2⁶ first) | full tree, 407 items (descending) | at 2⁶: 209/407 EMPTY, 0 SURVIVOR (escalate to 2⁵·3), 0 TIMEOUT, 45866 l1 covers. Remaining: 198 items not yet run at 2⁶ |
| 19 | 101 | 64 | probe: head items 0–29 of 234, 300 s each | ran 11: {'CRASH': 1, 'TIMEOUT': 10}, non-tight 0, 238362 l1 covers |
| 19 | 107 | 64 | probe: head items 0–29 of 248, 300 s each | ran 11: {'TIMEOUT': 11}, non-tight 0, 381960 l1 covers |
| 18 | 113 | 64 → 2⁵·3 | R20 sample + item 9 | 2⁶ fails on item 9 (≥ 1000 non-tight in 1768 covers); 2⁵·3 and 2⁶·3 give 0 in the same covers (420 s timeouts). The adaptive full run will reach item 9 last (descending order) |

_Table generated at 18:10 (UTC+8) by `mk.py`._

Interpretation:
- `CRASH` in a row means the outer `timeout` killed the process because the solver overran its own `--timeout-ms` inside one long lift (101 item 0; a 5 s re-run of the same item works). Read it as TIMEOUT, which is inconclusive.
- Every tree here is front-loaded. The tail items (high index) have 0 to a few hundred covers each and are all EMPTY. The heavy head (items 0–~40) is where both the work and any survivors are. The k = 18 p = 113 survivors found so far are item 9 (split 4) and item 45 (split 5), both in the head.
- So "N/223 EMPTY" with the head unfinished is weak evidence. Only the head items decide a verdict.
- **k = 19 p = 113, 18:10 (UTC+8) check:** items 0–3 finished EMPTY on the 2 h relaunch, with 0 non-tight survivors:
  - item 1: EMPTY in 2,806,423 ms (~46.8 min), 7,166,704 covers, 3.57e9 lifts
  - item 0: EMPTY in 1,195,493 ms (~19.9 min), 5,085,889 covers
  - item 2: EMPTY in 1,186,646 ms (~19.8 min), 5,845,514 covers
  - item 3: EMPTY in 1,021,116 ms (~17.0 min), 3,840,525 covers
  Those four items alone are 21,938,632 covers with 0 survivors. Combined r20+r21: 209/223 EMPTY, 0 SURVIVOR, ≈4.14e7 l1 covers over all attempts. Still running at a 2 h cap, 3 threads: items 4, 5, 6 (about 38, 21, and 11 min elapsed at 18:10). Left: items 4–17. No survivor has been seen in any attempt. Earlier TIMEOUT/CRASH rows on these head items are superseded where a later EMPTY exists (items 0–3).
- **k = 19 p = 127:** 248/413 EMPTY, 0 SURVIVOR. Remaining 165 head items (0–163 and 167; 164–166 and almost all of the tail are done). Live at 18:10: item 167 (~28 min), item 163 (~4 min), 1 h cap, 2 threads. Heaviest finished so far include item 164 EMPTY (111,986 covers) and item 237 EMPTY in ~37 min (54,679 covers).
- **k = 18 p = 113 adaptive:** still 209/407 EMPTY at 2⁶; the post-replacement relaunch of remaining items 197 down to 0 is in progress (item 197 ~58 min at 18:10). Nothing has been escalated to 2⁵·3 yet. Item 9 (known 2⁶ survivor) is last in descending order.
- **k = 19 p = 101 / 107 probes:** no survivors so far; every finished item timed out (inconclusive), none EMPTY. Floor 101 is still open. p=101: item 0 treated as TIMEOUT; items 1–10 TIMEOUT. p=107: items 0–10 TIMEOUT (item 9 had 209,820 covers in 300 s). Live at 18:10: item 11 on each.

## 3. Operational note: box replacement
At about 15:45–15:50 (UTC+8) the box was replaced. Uptime reset, `target/` was wiped, and every running job was lost, including other agents' runs. The solver was rebuilt and checked against item 9 (see the header), and the jobs were relaunched with only the unfinished items.
**Long trees (items over 15 min) should go to the M5 or a cluster, not the shared box.** These commands are deterministic and exact under sharding:
```bash
unset LR_WSHIFT LR_SKIP_TIGHT LR_ORDERLY LR_ORDERLY_LEAF LR_SHARD LR_SPLIT_DEPTH
export LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_SPLIT_DEPTH=4
# k=19 p=113: remaining heavy items 4..17 (0–3 are EMPTY; each > 15 min, one thread)
for i in $(seq 4 17); do LR_SHARD=$i/223 lr-solver solve 18 113 2,2,2,2,2,2 --threads 1 --max-survivors 1000; done
# k=19 p=127: items 0..~40 are the head (413 items)
for i in $(seq 0 412); do LR_SHARD=$i/413 lr-solver solve 18 127 2,2,2,2,2,2 --threads 1 --max-survivors 1000; done
# k=19 p=149: chain 2,2,2,2,2,3, sharded (N from LR_SHARD_INFO=1)
# k=18 p=113: SPLIT=4 PAR=8 ideas/R20_adaptive.sh 17 113 407 "$(seq -s' ' 0 406)" 7200
```
A SURVIVOR's non-tight count is on the separate `total survivors collected: … non_tight=` line.

## 4. Floor and cost (box-core-h, ±2×): unchanged
- **k = 19:** 3.5e8 at floor 113. Working ℓ: 64 at 113 and 127, **96 at 149 (upgraded from "open" to "likely")**, 32 at ≥ 163.
- **k = 18:** 1.07e7 + 1.9e5 B checks, with p = 113 using adaptive ×3.
- Below 113: floor 101 would bring k = 19 to 2.73e8 (−0.8e8). See the 101/107 probe rows above. The tight orbit at 101/107 is already closed by C.2 (R18: j = 3 at 101, j ≤ 2 at 107).
