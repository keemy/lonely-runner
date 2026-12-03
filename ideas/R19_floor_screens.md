# Round 19: lowest usable prime with W at ℓ = 32/64 (primes 101..199), and what lifting costs

Raw logs are on the box under `/workspace/lr-ideas/work/r19/`:
- `batch.out` and `s_*.raw`: uniform shard samples.
- `surv.out`: survivor items re-run with full output.
- `full_*.out` and `full149.out`: full trees.
- `liftcost.out`: lift-cost timings.
- `cost19.py` and `cost19.out`: cost table.
- `notes.md`: milestone log.

The solver is the round-17 scratch build (`W_weighted_shift.patch` + `LR_SKIP_TIGHT`). Every run explicitly `unset`s and then sets
`LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1`, so these are screening runs, not certificates.
Indexing: n = 18 is k = 19 and n = 17 is k = 18.

## 0. A correction to the round-18/19 sample tables (read this first)
- `samp.sh` parsed `non_tight=` from the status line, but the solver prints it on a separate line, so the **non-tight column was always 0**.
- With `LR_SKIP_TIGHT=1`, level-1 covers that are tight mod p are never lifted. So **every SURVIVOR is a non-tight survivor**.
- The sample rows with `surv_items > 0` are therefore real non-tight hits. They are not "tight-only", as the first round-19 draft said.

Re-runs (`surv.sh`, full output):

| k | p | ℓ | item | result |
|---|---|---|---|---|
| 19 | 199 | 16 | 1395/20910 | 24 non-tight in 70 s; at ℓ = 32 the same item has none in 60 s (timeout) |
| 19 | 127 | 32 | 476/1557 | **320 non-tight** in 49k covers |
| 19 | 127 | 64 | 476/1557 | 0 in 100,133 covers (300 s timeout) |
| 19 | 127 | 96 = 2⁵·3 | 476/1557 | 0 in 99,881 covers (300 s timeout) |
| 19 | 127 | 72 = 2³·3² | 476/1557 | 0 in 12,874 covers (×3 lifts are about 8× slower here) |
| 18 | 113 | 64 | 45/1566 | **≥1000 non-tight** in 8.7 s (368 level-1 covers) |
| 18 | 113 | 128 / 192 / 288 | 45/1566 | none in 60 s (timeouts). At ℓ = 192 = 2⁶·3: **0 survivors in 583 level-1 covers** (1500 s timeout, so the item isn't finished; about 2.6 s per cover). Those 583 include the 368 that gave ≥1000 survivors at ℓ = 64 |
| 19 | 149 | 32 | full tree (`full149.out`, about 1.1 core-h) | **SURVIVOR**: non-tight survivors exist at ℓ = 32 (count lost to the old grep) |
| 19 | 149 | 96 | full tree, 2 threads, started 09:43 (UTC+8) | still running when this was written (`full_18_149_2,2,2,2,2,3.out`, 90 min cap) |

What the survivors look like: most coordinates are divisible by 2⁵–2⁸. Example at k = 19, p = 127, mod 4064:
`[1, 527, 1152, 3840, 1024, 290, 1800, 412, 2944, 640, 1184, 2688, 3232, 1680, 3200, 1952, 3872, 2976]`.
These are 2-adic families. Another ×2 lift sometimes clears them (127 at ℓ = 64). An odd lift (×3) also clears them, at a higher cost per cover.

## 1. Lowest usable prime: verdict per prime
"Usable" means that at the stated ℓ, the full tree has no non-tight survivors. Tight survivors are killed by C.2 at k = 19.
**No prime in 101..199 is proven usable yet** (no full tree has come back EMPTY).

| p | k = 19 (n = 18) | k = 18 (n = 17) |
|---|---|---|
| 199, 181, 163 | ℓ = 32: 8 samples clean; R18 head clean. ℓ = 16 is not enough at 199. **Likely at ℓ = 32.** | ℓ = 32 samples clean. **Likely.** |
| 157 | ℓ = 32 head has 32 non-tight; ℓ = 64 head and samples clean. **Likely at ℓ = 64.** | not sampled |
| 149 | ℓ = 32 **fails** (full tree). ℓ = 96 full tree running. **Open; needs ℓ ≥ 64.** | ℓ = 32 samples clean |
| 139, 131 | ℓ = 32 samples and head clean. **Likely.** | 131: ℓ = 32 samples clean |
| 127 | ℓ = 32 **fails**; ℓ = 64 clears the failing item. **Likely at ℓ = 64.** | not sampled |
| 113 | ℓ = 64: samples and R18 head clean. **Likely.** | ℓ = 64 **fails** (item 45). ℓ = 192 clears the failing covers (0 in 583). **Likely at ℓ = 192**, but about 2.6 s per cover there |
| 101 | ℓ = 64 samples clean; head barely tested. **Open.** | ℓ = 64 samples clean; **open** |

Floor (heuristic): k = 19 floor 113 with ℓ = 64 at 113..157 and ℓ = 32 at ≥ 163; 149 may need ℓ = 96 (see §0).
k = 18: floor 113 still looks reachable, but p = 113 needs ℓ = 192 (or an adaptive ×3). 109 is out (it fails B).

**k = 18 tight orbit (reminder):** K = 18 is composite, so C.2 / Lemma 4.3 doesn't apply. Below 307, k = 18 relies on the per-prime B check (`B_tightgen.c`).
- The round-16 scan found no failure within 300 s at 113, 127, 131, 151, 173, 199, 223, 251 and 277.
- It **fails** at 109 (and at 73, 79 and 19..61).
- Full B runs cost about 1.9e5 core-h in total at floor 113 (`plan.py tight_h`, added to the k = 18 column below). Only a timeout-limited scan exists so far, so each prime that's used still needs a full B run.

## 2. Lift cost (measured)
Covers/s on one depth-5 work item, level-1 only (chain `1`) vs ℓ = 32 (`2,2,2,2,2`), W on, tight skipped, 40 s each (`liftcost.out`):

| k | p | level-1 only | ℓ = 32 | slowdown |
|---|---|---|---|---|
| 19 | 163 | 76.3k/s | 8.2k/s | 9.3× |
| 19 | 181 | 134k/s | 24.8k/s | 5.4× |
| 19 | 211 | 100.8k/s | 50.3k/s | 2.0× |
| 19 | 307 | 2,171/s | 2,246/s | 1.0× |
| 19 | 401 | 12/s | 12/s | 1.0× (cover DFS dominates) |
| 18 | 211 | 11.7k/s | 9.2k/s | 1.26× |
| 18 | 307 | 1,318/s | 1,406/s | 1.0× |
| 19/18 | 503, 601, 701 | tail items have 0 covers | | only +0.3–0.6 s fixed table setup per process |

At small primes the time per item is dominated by lifting (2e3–3e4 lifts per cover at 101..131). But the total cost of all primes below 307 is ≤ 1e4 core-h (k = 19) and ≤ 2.4e3 (k = 18), even after applying these slowdowns. Allowing the round-19 note that `l1_h` underestimates small primes by about 100× still gives ≤ 1e6 core-h, i.e. under 0.3 % (k = 19) and under 10 % (k = 18).

## 3. Cost table with lifting included (box-core-h; `cost19.py` = `plan.py l1_h` × slowdown(p); RR Tier A need 761.85 / 656.98 nats)

| floor | k = 19 p_max | k = 19 cost | k = 18 p_max | k = 18 cost |
|---|---|---|---|---|
| 211 | 997 | 1.05e9 | 881 | 2.31e7 |
| 163 | 947 | 5.89e8 | 829 | 1.50e7 |
| 149 | 937 | 4.97e8 | 823 | 1.32e7 |
| 139 | 929 | 4.55e8 | 821 | 1.23e7 |
| 127 | 911 | 3.81e8 | 809 | 1.07e7 |
| 113 | 907 | 3.50e8 | 809 | 1.07e7 (+1.9e5 B checks) |
| 101 | 881 | 2.73e8 | 773 | 8.7e6 |

- **Including lifting changes nothing to 3 significant figures.** The cost sits at p ≈ 600–1000, where lifting is about 1.0×.
- The uncertainty is in the extrapolated level-1 model (±2×), not in lifting. M5 is about 3.7× faster per core.
- Note: if a prime p < 163 is dropped, the floor table above is not affected much, because each small prime is only about 5 nats. What matters is how far down the floor reaches.

## 4. Next steps
1. Full trees at k = 19 for 113, 127, 157 (ℓ = 64) and 163..199 (ℓ = 32). Box cost per prime: at least 1–130 core-h, and the box is shared (load 9–12). Run them on the M5 or cluster with:
   ```bash
   LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 lr-solver solve 18 p 2,2,2,2,2[,2|,3] --threads N --max-survivors 1000
   ```
   EMPTY means p is usable.
2. k = 18: full B (`B_tightgen`) runs at the floor primes 113..307, about 1.9e5 core-h. Or try a C.2-style incremental check with chain 2^j·3², which would be much cheaper if it holds.
3. Solver tweak worth trying: on a SURVIVOR at ℓ = 2^j, retry only that cover with an extra ×3 (an adaptive chain), instead of lengthening the chain globally (×3 is about 8× slower per cover at 127).
