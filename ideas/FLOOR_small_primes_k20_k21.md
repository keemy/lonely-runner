# FLOOR: small primes for k=20/21 (r29-floor, 2026-12-06)

All compute ran on the box with at most 4 threads, using a solver snapshot (Mac HEAD 3f59557 plus the dirty tree; box-only `is_multiple_of` → `%` patch).
Indexing: k20 has n=19 speeds and N=20; k21 has n=20 and N=21.

## 1. Why ladders survive at small primes (structural explanation)

**Absorption Proposition.**
- Let R be a set of coordinates whose residues mod q cover Z_q^* at "level 1": every nonzero time r/q has some R-runner within the forbidden zone.
- Lift R so that every coordinate is ≡ 0 mod ℓ.
- Let E be any set of minE(ℓ) coordinates that defeats the W rule at every d | ℓ (a "dyadic ladder", e.g. profile 0,1,2,…).
- Then v = R ∪ E is witness-free on the whole 1/(ℓq) grid and passes W and few_except.

Proof:
- Grid time t = s/ℓ + r/q.
  - If r ≠ 0, the R positions are independent of s, so R covers.
  - If r = 0, t = s/ℓ and every R-runner sits at an integer. The only remaining job is to defeat the d | ℓ checks, which E does by definition of minE.
- Variants exist with h = 1 or 2 uncovered "hole" columns of R, where the ladder also tiles the holes. Use mc_h(q) to count these.
- Constructed vectors were verified with `absorb_check.py`.

**Consequences.**
1. A family survives at level ℓq whenever mc_h(q) + minE(ℓ) ≤ n.
2. minE grows only logarithmically along powers of two: 2,3,4,5,6,7,8,8,9,9,10 for ℓ = 2…2048, the same for N = 19, 20, 21.
   - That is the whole reason ladders survive at small q. A cheap cover (mc ≈ 12–13) plus a 6–7-element ladder fits into 19–20 coordinates.
3. No grid-only rule can kill these families. They are genuinely grid-witness-free, so only real-time lemmas (W, few_except, tight thresholds) or a larger level can kill them.
4. **Predictor:** ℓ\*_h(q) = min{ℓ : mc_h(q) + minE(ℓ) > n}. Every observation lies between ℓ\*_1 and ℓ\*_2 (table below), including Silver's K=18 exceptions: 139 has mc=12 at N=19, versus 13–15 for its neighbours.

**Few_except-rich levels beat dyadic ones.**
- An odd prime c < N/2 contributes minE(c) = c, because few_except needs at least c exceptional coordinates.
- minE at N=20: 7→7, 14→7, 28→8, 49→9, 140→9, 20→6, 40→7.
- minE at N=21: 21→8, 63→9, 147→10.
- So ℓ = 28 already matches ℓ = 128, and ℓ = 140, 63 or 147 match ℓ = 512–2048.
- Choosing N | ℓ (20 | ℓ for k20, 21 | ℓ for k21) also kills the tight and u\* orbits. Verified: tight and u\* die once 20 | ℓ (k20) or 21 | ℓ (k21).

**Redundancy criterion for a final ×c lift** (c prime, c < N/2, c ∤ ℓq).
- Each coordinate blocks at most one of the c shifts per grid point, and few_except forces at least c "moved" coordinates.
- Survival direction is proved: an h0 parent survives ×c if c ≤ n − mc0(q).
- Exact SAT checker `oddlift_sat.py` (self-test 1500/1500 vs direct grid):
  - k20 p127 ℓ32 parent: survives ×3 and ×5, dies at ×7.
  - k20 p139: survives ×7 (n − mc0 = 7).
  - k21 p211: dies at ×7.
  - k21 p167: dies at ×5 and ×7.
  - 80/80 sampled real h≥1 parents from p127 ℓ32/64 die under ×3, ×5 and ×7.
- **Caveat:** the kill direction is empirical. Patched non-absorption survivors can appear at odd levels (the level-7q ILP is feasible for q=127 at size 18). So odd-level schedules must be validated by a full tree, not by the formula alone.

**Small-E lemma (proved).**
- Setup: R = {i : d | v_i} ≠ ∅, E = the rest.
- If max_E v_i ≤ 2d(1/(|E|+1) − 1/N), then v has a witness. The E-lonely interval around an LRC(|E|) time has length ≥ 1/d, so it contains a full period of the 1/d-periodic nonempty lonely set of R.
- This is a height condition, so it is not directly a sieve rule. It does explain why ladders must use large E-heights.

**W\* conjecture:** for d | v_i for some i and |E_d| < N/2 there is always a witness.
- This would kill every absorption family at once. It holds by a measure heuristic.
- The proof fails on correlations between E and R (low-height relations), which is the same obstacle as general relation analysis.
- Treat it as open. Do not use it in certificates.

## 2. Validation runs (sharded, 90–240 s caps, survivors capped at 400)
| config | result | predictor |
|---|---|---|
| k20 p127 ℓ32 | 400 non-tight survivors in several items | alive (h0/h1) |
| k20 p127 ℓ64 | item 37: h1 survivors (\|R\|=12 + hole pair) | alive at h1 |
| k20 p127 ℓ128 | 0 survivors (TIMEOUT) | dead (ℓ\*=128) |
| k20 p151 ℓ16 / 32 | alive / dead (5 EMPTY, 3 TIMEOUT-0) | ℓ\*_1 = 32 |
| k20 p113 ℓ32 / 64 | h2 survivors / 0 | ℓ\*_2 = 64 |
| k20 p131 ℓ32 / 64 | alive / none | ℓ\*_1 = 64 |
| k20 p137 ℓ32 | none | ℓ\*_1 = 32 |
| k21 p167 ℓ8 / 16 | alive / none | ℓ\*_0 = 16 |
| k21 p211 ℓ48 | the constructed h0 vector survives, so the "ℓ48 clean" claim in FLOOR_K20_K21.md is incomplete | — |
| k21 p131 ℓ64/128 | 0 in 8 items | — |

TIMEOUT-0 means incomplete. These runs are consistent with the predictor, not proofs.

## 3. Silver's methods versus the blockers
- **Horn rule:** this is the Band-1 (N < q < 2N) first-lift characterization. It is irrelevant to ladders.
- **Tight18:** uses an F_19 polynomial and needs N prime. It does not port to N = 20 or 21. Replace it with the composite tight-lift or with N | ℓ.
- **Census:** an organisational partition. Its closing rules are a subset of ours.
- **Verdict:** Silver's rules do not kill ladders. Silver also handles small q by going deeper. The K=18 exception set matches the mc picture.

## 4. Cost (Σp⁶ model, `scen2.py`; schedule options are per-prime levels, q > 179/229 assumed fine)
| track | doc list | ℓ with minE 8 (28/128), h≤2 | minE 9 (140 / 63), h≤2 | minE 10 (147, k21) | ideal |
|---|---|---|---|---|---|
| k20 P | p≥347, 2.86e19 | 7.5× | 9.0× (excludes 23, 41, 43, 61) | — | 10.2× |
| k20 G | 2.61e19 | 7.7× | 9.3× | — | 10.5× |
| k21 P | p≥401, 7.96e19, 27 primes >1025 | 6.8× | 9.35× | 10.4× (excludes 23, 43) | 11.0× |
| k21 G | 6.73e19 | 7.1× | 9.8× | 11.0× | 11.6× |

- None of these schedules uses a prime above 1025.
- Floor: k20 starts at p = 29. k21 starts at 29 (with 147) or 29/31 (with dyadic).
- The cost model counts only the Σp⁶ base. Larger ℓ multiplies per-prime tree work, but small primes are tiny in p⁶, so the effect is negligible.

## 5. Next steps
1. Implement a fast final ×c lift (SAT/DFS, like `oddlift_sat.py`) in the solver. dom_lift for chain "7" is about 5 covers per 150 s, which is far too slow.
2. Per-prime level schedule: pick the smallest ℓ from {32, 64, 128, 28, 140 (k20) / 63, 147 (k21)} with minE(ℓ) > n − mc_2(q), then run a full tree to confirm. This is mandatory for odd levels.
3. Try to prove W\* in the restricted "R covers level 1" case. That would make the whole family disappear analytically.

## 6. Step-by-step implementation instructions
1. **Compute mc_h(q, N) for h = 0..2** for every prime N < q ≤ 300 (MILP: the minimum number of unit classes covering Z_q^* at level 1 with ≤ h folded holes). The box scripts are `mincover.py` and `mch.py`; the tables are `mch_N20.txt` and `mch_N21.txt`. Commit these as data.
2. **Compute minE(ℓ, N)** with `minE2.py` (ILP) for candidate levels {16, 32, 64, 128, 256, 28, 56, 140, 280} (k20) and {32, 64, 128, 21, 42, 63, 84, 147} (k21).
3. **Schedule:** for each prime q, choose the cheapest ℓ with minE(ℓ) > n − mc_2(q). Among equal minE, prefer ℓ divisible by N, which also removes the tight and u\* orbits.
4. **Solver:** add a fast final odd-prime lift. Solve the c shift-assignments per grid point with SAT/exact cover, as in `oddlift_sat.py`, instead of dom_lift. Use few_except (|E_c| ≥ c) as the first filter.
5. **Validate each scheduled prime** with a full sharded tree (SPLIT 4), requiring every shard to be EMPTY. Re-run anything that hits TIMEOUT with no cap. Spot-check survivors with the grid checker.
6. **Prime list:** rebuild it with `scen2.py` (the target sum of log p comes from the doc). k20 P is about 122 primes in [29, 757]; k21 P is about 139 primes in [29, 859].
7. **Caveats:** the ×c kill direction is empirical, and patched survivors exist at odd levels (the level-7q ILP is feasible for q=127). The W\* conjecture is unproved.
