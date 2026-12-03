# Round 20: full-tree / sharded floor screens at 113 and 127, and an adaptive ×2/×3 lift chain

Raw logs are on the box under `/workspace/lr-ideas/work/r20/`:
- `sh_*.raw`: one line per work item: `item status time_ms l1_covers lifts collected non_tight [example survivor]`. Items come from `LR_SPLIT_DEPTH=4`, run as `LR_SHARD=item/N`, one thread each.
- `shard.sh`: the runner. It fixes the round-19 parser bug by reading `non_tight=` from the separate `total survivors collected:` line.
- `adaptive.sh`: per-item adaptive ladder.
- `summarize.py`: tallies everything and prints the full-tree verdict for k = 19, p = 113.
- `notes.md`: milestone log.

Solver: the round-17 scratch build (W + `LR_SKIP_TIGHT`). Every run `unset`s and then sets `LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1`. **These are screening runs, not certificates.**
n = 18 is k = 19 and n = 17 is k = 18. With `LR_SKIP_TIGHT=1`, every SURVIVOR is non-tight.

## 1. p = 149, k = 19, ℓ = 96 (2⁵·3) full tree from round 19
**No result yet: still running.** The process (`full.sh 18 149 2,2,2,2,2,3 2 5400`, 2 threads) had used about 64 CPU-min by 15:01 (UTC+8). The output file `r19/full_18_149_2,2,2,2,2,3.out` still holds only its header, because the solver prints nothing until it finishes. Its 90 min cap (monotonic clock) runs out at about 15:35 (UTC+8).
To read it: `cat /workspace/lr-ideas/work/r19/full_18_149_2,2,2,2,2,3.out`. The first line gives EMPTY, SURVIVOR or TIMEOUT. If it's a SURVIVOR, the non-tight count is on the separate `total survivors collected: … non_tight=N` line. The round-19 run at ℓ = 32 was a SURVIVOR.

## 2. Sizing: the Knuth estimator is unusable for this
`lr-solver knuth` (W, orderly 4) gives l1 = 1.0e10 at (18, 149). The real round-19 full tree at ℓ = 32 visited only 1.48e7 level-1 covers, so the estimate is about 700× too high.
At (18, 113) it predicts l1 = 3e8, about 4e5 after calibration. In fact the first six split-4 items alone each took over 30 s and more than 80k covers.
**Size trees empirically from item timings, not from `knuth`.** The tree is strongly front-loaded: at (18, 113, split 4), items 0–31 hold almost all the work, and items 81–222 have 0–100 covers each.

## 3. Per-prime verdicts (exact counts)
| k | p | ℓ | what was run | result |
|---|---|---|---|---|
| 19 | 113 | 64 | **full tree, 223 split-4 items** (completion still running) | **205 / 223 items EMPTY, 0 survivors anywhere**, about 1.2e7 level-1 covers visited. Unfinished: items 0–17 (the heavy head). Items 0 and 1 each passed 900 s / 2.26e6 covers with 0 survivors; they were re-launched with a 2 h cap (`sh_18_113_items01.raw`). Verdict: **likely usable at ℓ = 64; not yet proven** |
| 19 | 127 | 64 | random sample, 20 of 413 split-4 items, 60 s each | 11 EMPTY, 9 TIMEOUT, **0 survivors** in 426,146 level-1 covers. **Likely at ℓ = 64** (sample) |
| 18 | 113 | 64 | random sample, 20 of 407 split-4 items, 60 s each | 12 EMPTY, 7 TIMEOUT, **1 SURVIVOR** (item 9: ≥ 1000 non-tight, the cap) in 185,945 covers. Second independent failing item after R19's item 45 (split 5). **ℓ = 64 fails** |
| 18 | 113 | adaptive 2⁶ → 2⁵·3 | item 9 re-run | **0 survivors in the same 1768 covers** (420 s timeout). 2⁶·3 also gives 0, at 2× the lifts. **Likely usable with adaptive ×3** |
| 19 | 149 | 96 | full tree (R19) | pending, see §1 |

## 4. Adaptive lift chain (×2 vs ×3)
**Why ×2 stalls.** Every non-tight survivor we have seen has the same 2-adic "ladder" shape. Valuations v₂ run 0, 0, 1, 2, …, log₂ℓ − 1, and then the coordinates saturate at v₂ ≥ log₂ℓ:
- k = 18, p = 113, ℓ = 64 (item 9): v₂ = [0,0,1,2,3,4,5,6,6,6,6,6,7,7,8,8,11]. 10 of 17 coordinates are ≡ 0 mod 64.
- k = 19, p = 127, ℓ = 32: 13 of 18 coordinates have v₂ ≥ 4.
- k = 19, p = 199, ℓ = 16: 14 of 18 coordinates have v₂ ≥ 3.

For a coordinate x ≡ 0 mod ℓ, the time grid j/(ℓp) only sees x/ℓ mod p. So a large block of the speeds looks like a mod-p instance at every 2-power level, and one more ×2 lift splits each such coordinate in a way the ladder family survives.
An odd lift (×3) changes the residue of every saturated coordinate mod 3 at once, and that kills the family. This is a heuristic explanation, not a proof.

**Rule (proposed).** At a cover with current modulus ℓ = 2^a·3^b, if the surviving lift has s = #{i : v₂(xᵢ) ≥ a} ≥ n/2 saturated coordinates, the next step is ×3; otherwise it's ×2. The cheapest order found so far is 2⁵ → 2⁵·3, then 2⁶·3 only if that fails.

**Emulation (per work item, `adaptive.sh`).** Run every item with 2⁶. Re-run only the SURVIVOR items with 2⁵·3, then 2⁶·3, then 2⁶·3². The union over items is exactly the full tree, so this is a valid screening strategy at item granularity. A true per-cover version needs lift tables for both branches at every level, which this solver doesn't have yet.

**Measured, k = 18, p = 113, item 9/407:**
- ℓ = 64: SURVIVOR, 1000 non-tight survivors (the cap) within its 1768 level-1 covers, in 26 s.
- ℓ = 96 = 2⁵·3: 0 survivors in the same 1768 covers. TIMEOUT at 420 s, 1.0e9 lifts.
- ℓ = 192 = 2⁶·3: 0 survivors in the same 1768 covers. TIMEOUT at 420 s, 1.95e9 lifts.
- So 2⁵·3 is about 2× cheaper than 2⁶·3, and both are about 16× slower per cover than ℓ = 64 on this item.

The round-19 item (18, 127, #476 at split 5) behaved the same way: 2⁵·3 gave 0 survivors in 99,881 covers.

**Does it help?** Yes for small primes. Taking ×3 globally costs about 8–16× per cover. Adaptive costs about 1 + f·16, where f is the share of items that survive 2⁶: 1/20 in the k = 18, p = 113 sample, so about 1.8×. That is about 5–9× cheaper than a global ×3 at that prime.
**But it doesn't move the totals.** All primes below 307 together are ≤ 1e4 core-h (k = 19) and ≤ 2.4e3 (k = 18). The cost sits at p ≈ 600–1000, where lifting is about 1.0× (R19 §2). Adaptive lifting matters only if a floor prime's tree has to be run as a certificate, and for wall-clock time.

## 5. Floor and cost table (updated)
Box-core-h, from `plan.py l1_h` × measured lift slowdown (R19 `cost19.out`), ±2× from the level-1 model. RR Tier A needs 761.85 nats (k = 19) and 656.98 (k = 18).

| floor | k = 19 | k = 18 |
|---|---|---|
| 211 | 1.05e9 | 2.31e7 |
| 163 | 5.89e8 | 1.50e7 |
| 127 | 3.81e8 | 1.07e7 |
| **113 (current working floor)** | **3.50e8** | **1.07e7 + 1.9e5 B checks** |

- **Unchanged from R19.** The adaptive ×3 at p ≤ 157 adds at most about 2× to a part of the total that is ≤ 1e4 core-h.
- Floor verdicts:
  - **k = 19:** 113 at ℓ = 64 (205/223 of the full tree clean), 127 at ℓ = 64 (sample clean), 149 pending at ℓ = 96, ≥ 163 at ℓ = 32 (R19 samples).
  - **k = 18:** 113 needs the adaptive ×3 (ℓ = 64 fails in 2 of the items sampled). 109 is out because it fails B.
- The real decision is still running the bulk primes 600–1000 (k = 19, 3.5e8) on a cluster, or cutting log B (Tier B). Lowering the floor below 113 is worth at most about 0.8e8 (k = 19, floor 101: 2.73e8), and 101 is still open.

## 6. How to finish (M5 / cluster)
```bash
unset LR_WSHIFT LR_SKIP_TIGHT LR_ORDERLY LR_ORDERLY_LEAF LR_SHARD LR_SPLIT_DEPTH
export LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_SPLIT_DEPTH=4
# k=19 p=113: 223 items, the heavy ones are 0..21. On the box items 0 and 1 each exceed 900 s / 2.3e6 covers.
for i in $(seq 0 222); do LR_SHARD=$i/223 lr-solver solve 18 113 2,2,2,2,2,2 --threads 1 --max-survivors 1000; done
# k=19 p=127: 413 items, same command with 18 127. k=18 p=113: 407 items, run adaptively:
SPLIT=4 PAR=8 ./R20_adaptive.sh 17 113 407 "$(seq -s' ' 0 406)" 3600
```
Read a SURVIVOR's count from the `total survivors collected: … non_tight=` line, which the solver prints on its own line.
