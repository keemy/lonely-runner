# Screened prime lists for k = 14..19 (WORK IN PROGRESS — Orderly-Lists claim)

Goal: avoid the k = 13 surprise (greedy `primesTwelveDual` 17..283 was unusable; live list became 167..439)
by screening every candidate prime *before* a proof run, per `k`, for the method that will actually be used.

## Progress log
- 2026-11-28 05:10 — claim added in HANDOFF.md. Plan + hard constraints below written.
- 2026-11-28 13:30 — resumed after quota stop. Lean O subagent had not started (quota); restarting.

## Hard constraints (computed, exact)
Tight orbit `(1..n)` is improper at every level `ℓp` with `K ∤ ℓ` (`K = n+1`). So per prime either
- **E-mode** (`rustEmptyLog`): chain with `K | ℓ` must print `EMPTY`; or
- **B-mode** (`rustTightLog`, prime `K` only): chain coprime to `K` must be tight-only, AND Lean needs
  `linPatterns p K = true` (Lemma 4.3 / Prop 4.4).

`linPatterns p K` evaluated exactly (Python mirror of `LinPatterns.lean`) for every prime ≤ 1025:

| K | proved threshold `p > K(K-1)` | extra passes below threshold | fails |
|---|---|---|---|
| 13 | 156 | 149, 151 | every prime ≤ 139 |
| 17 | 272 | 257, 263, 269, 271 | every prime ≤ 251 |
| 19 | 342 | 331, 337 (already shards) | every prime ≤ 317 |

No prime above the threshold fails. So B-mode is impossible below 257 (k = 17) / 331 (k = 19), and E-mode there
needs a ×17 / ×19 lift (17^15 / 19^17 — infeasible). Only alternative for small primes at prime `K`: the exact
criterion C(n,p) (`ideas/B_tightgen.c`, ~1e3 core-h per mid prime, no Lean theorem yet).

**Consequence for k = 19:** with only `p ≥ 331` usable, reaching `need = log B − ln baseLcm` requires
`p_max ≈ 1103` at `log B = 788.84` — above the solver's hard limit `p ≤ 1025`. Recompute at RR `781.12` below.

Composite `K` (k = 14: 14, k = 15: 15, k = 16: 16, k = 18: 18): E-mode chains must contain the factors of `K`
(`[2,7]`, `[3,5]`, `[2,2,2,2]`, `[2,3,3]` + extras).

## Best proved bounds to screen against (2026-11-28)
| k | n | log B | source | baseLcm ln | need Σ ln p |
|---|---|---|---|---|---|
| 14 | 13 | 337.84 | DualCap+V2 (`ZonotopeAssembly`) | 12.80 | 325.04 |
| 15 | 14 | 411.05 | L₄ (`ZonotopeAssembly`) | 12.80 | 398.26 |
| 16 | 15 | 492.50 | L₄ | 13.49 | 479.01 |
| 17 | 16 | 574.44 | RelRank Tier A (`RelationRank`) | 16.32 | 558.12 |
| 18 | 17 | 673.30 | RelRank Tier A | 16.32 | 656.98 |
| 19 | 18 | 781.12 | RelRank Tier A | 19.27 | 761.85 |

## Screening method
`lr-solver klift <n> <p> <steps> <probes> <threads>` (importance-sampled; any probe hitting a survivor is a
*definitive* FAIL for that chain since survivors are concrete improper tuples) + `knuth` for level-1 cost,
plus short `solve --timeout-ms` runs at small `p` where survivors are abundant. Driver: `scripts/screen_lists.py`,
raw output: `ideas/lists/`.

## Results
(pending)
