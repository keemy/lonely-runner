# Round 18: tight orbit closed down to p = 61; non-tight floor; W soundness; budget (k = 18 / 19)

Status: compute-validated. No Lean has been written. Scratch logs are on the box under `/workspace/lr-ideas/work/r18`.

## 1. W (Toner Lemma C.3, `W_weighted_shift.patch`) is SOUND
- **Brute force of the mechanism** (`wbrute2.c`):
  - Setup: artificial K, random u, d. For every d-good t0, it checks that the shifted time is a witness.
  - 2,000,000 trials: 755,212 applicable, 1.07e8 t0 tested, **0 failures**.
  - Sharpness control: relaxing `Σ g_i⌈2d/(Kg_i)⌉ < d` to `≤ d` gives 106,773 failures, so the test can fail.
  - The naive brute force (`wbrute.c`) is vacuous, because LRC is true for small n. Don't reuse it.
- **In the solver, W only removes survivors** (LR_WSHIFT off → on, same run):

  | off | on |
  |---|---|
  | 227 | 35 |
  | 14,483 | 12,403 |
  | 635 | 131 |
  | 104,956 | 98,926 |
  | 129,137 | 38,849 |
  | 84,328 | 23,344 |

  There were no new survivors and no lost ones.
- **Gotcha:** an exported `LR_WSHIFT=1` leaks into "off" runs. Use `env -u LR_WSHIFT`.
- **W is required at p ≈ 211:** without W, ℓ = 8 and ℓ = 16 flood. With W, ℓ = 8 leaves about 2,070 and ℓ = 16 leaves 0 (12 shards).

## 2. Tight orbit (1..18), k = 19: Toner C.2 closes it at EVERY prime 61 ≤ p ≤ 317
Checker: `T_c2inc.py`, an incremental replacement for `T_c2check.c`.
- The improper lifts at level 2^j are lifts of the improper, non-excluded lifts at level 2^(j−1).
  - A witness at level 2^(j−1) stays a witness for every lift.
  - The gcd and C.3 exclusions for d | 2^(j−1) are inherited.
- It reproduces Toner's k = 17 Table 1 at 149 and `c2check` at 157 j = 2.
- Conditions: C.2 holds at the first j where every improper non-excluded lift is b·(1..n) with b odd, and 2^j·p > 342 (Lemma C.1 / `linPatterns_of_mul_lt`). Every row below satisfies M > 342.

Minimal j for k = 19:

| j | primes | glue level |
|---|---|---|
| 1–2 | 163..317 (Round 17) | 38 or 76 |
| 2 | 107, 109, 113, 127, 131, 137, 149, 151 | 76 |
| 3 | 71, 73, 89, 101, 103, 139, 157 | 152 |
| 4 | 67, 83, 97 | 304 |
| 5 | 61, 79 | 608 |

- **p = 59 is DEAD for C.2:** at j = 2 there are already 643,532 non-unit improper lifts.
- **Primes ≤ 53 were not attempted.** They are exponentially worse.
- **Consequence:** the tight orbit is no longer what sets the floor. The floor is now set by non-tight survivors (§3).
- **Lean:** the same CRT glue as in `T_binary_lift_tight_orbit.md`, plus one finite check per (p, j). The j = 5 tables are 2^5 times larger, so emit them as certificates.

## 3. Non-tight survivors with W ("cover + free speeds"): heuristic floor ≈ 113–139
Runs use `LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1`, n = 18, 3 threads, 40–50 s, from the head of the tree. A timeout with no survivor counts as 0 in the covers scanned.
- **251, 263, 277, 293:** 0 at ℓ ≥ 8. **211, 233:** 0 at ℓ = 16/32.
- **163–199:** ℓ = 16 leaves a few (199: 112 in 7.0e6 covers; 181: 8; 163: 24). ℓ = 32 leaves 0 in 1.9e6–6.7e6 covers.
- **157:** ℓ = 32 leaves 32. ℓ = 48 (2,2,2,2,3), 64 and 96 leave 0 in 2.8e5–4.3e5 covers.
- **149, 139, 137, 131:** ℓ = 32 leaves 0 (8.8e5, 5.1e5, 1.3e5, 3.6e5 covers).
- **127:** ℓ = 32 FLOODS (1,000 non-tight after 6.6e3 covers). ℓ = 64 and ℓ = 96 (…,3) leave 0 in 1.7e4 covers.
- **113:** ℓ = 64 leaves 0 in 4.8e5 covers. **101:** ℓ = 64 leaves 0 in 3.6e3 covers (too small a sample to count).
- **Caveat:** these are samples from the head of the tree, not full trees. A full-tree ℓ = 32/64 screen of 113..199 is the next compute step. The ℓ = 32/64 lift cost is not in the budget model.

## 4. Budget (RR Tier A; k = 19 need 761.85 nats, k = 18 need 656.98; level-1 cost from `plan.py l1_h`, box-core-h, M5 ≈ 3.7× faster per core)
At a cap of 1025 there is no longer a nat gap. **Cost is the only problem.**

| floor | k=19 p_max | k=19 cost | k=19 Tier B −20 | k=19 Tier B −30 | k=18 p_max | k=18 cost |
|---|---|---|---|---|---|---|
| 211 | 997 | 1.05e9 | 8.3e8 | 7.0e8 | 881 | 2.3e7 |
| 163 | 947 | 5.9e8 | 4.6e8 | 3.8e8 | 829 | 1.5e7 |
| 139 | 929 | 4.6e8 | 3.5e8 | 3.2e8 | 821 | 1.2e7 |
| 113 | 907 | 3.5e8 | 2.7e8 | 2.5e8 | 809 | 1.1e7 |
| 61 (if non-tight were solved) | 853 | 1.8e8 | 1.4e8 | 1.3e8 | 743 | 6.2e6 |

- **Floor vs Tier B:** lowering the floor from 211 to 113 is worth about 7e8 core-h, roughly 3× what Tier B −30 nats is worth.
- **k = 18 costs about 50× less than k = 19.** k = 18 at floor 113 is about 1.1e7 box-core-h, which is about 3e6 M5-core-h. That is the realistic target.

## 5. Tier B (rank-4/5 relation classification)
**NOT done this round. Verdict: deferred.**
- Toner gets −19.3 nats at k = 17 from it. Scaling linearly would give roughly −25 to −30 at k = 19, worth about 2.5–3.5e8 core-h.
- A rigorous reproduction means re-deriving Toner's rank-4/5 case split for n = 18. That is a multi-round project and is worth less than the floor work above.

## Next steps (ordered)
1. Full-tree `LR_WSHIFT=1` screens: ℓ = 32 for 131..199 and ℓ = 64 for 101..127. This decides the floor.
2. Port `T_c2inc.py` into the solver or Lean certificate emitter. Land the C.2 glue (j ≤ 5).
3. Land W in `tools/solver` and Lean, using the C.3 statement for d | ℓ.
4. Commit to k = 18 first (about 1e7 box-core-h at floor 113).
