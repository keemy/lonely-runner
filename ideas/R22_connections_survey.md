# R22 — Connections to other areas of math: survey, tests, verdicts (2026-12-01)

Scratch work, code and raw output are on the box in `/workspace/lr-ideas/work/r22/` (`notes.md`, `*.py`, `rust_rcf.out`).
Earlier rounds already killed many ideas (see §3 of IDEAS.md and the box log). This round only tested ideas that were new,
or new ways of applying old ones.

## Where a breakthrough has to come from (cost-sensitivity table, `r22/levers.py`, round-19 `l1_h` model, box-core-h)
| k | floor | nats saved by the bound | p_max | cost | vs today |
|---|---|---:|---:|---:|---:|
| 19 | 113 | 0 | 907 | 3.5e8 | 1× |
| 19 | 113 | 30 (≈ Tier B) | 877 | 2.5e8 | 1.39× |
| 19 | 113 | 100 | 809 | 9.4e7 | 3.7× |
| 19 | 61 (hypothetical: all primes 61..109 usable) | 0 | 853 | 1.8e8 | 1.95× |
| 19 | 61 | 100 | 743 | 4.7e7 | 7.5× |
| 18 | 113 | 0 | 809 | 1.07e7 | 1× |
| 18 | 113 | 30 | 761 | 7.6e6 | 1.41× |

The top 10 primes carry 50–60% of the cost. **Even a lower floor plus 100 nats from the bound is only 7.5×.** A real
breakthrough has to be p-uniform (one argument that replaces the level-1 search at p ≈ 600–900, such as the L3 lemma), or a
large per-node speedup at those primes.

## Ideas tested this round
| # | Connection | Test | Result | Verdict |
|---|---|---|---|---|
| 1 | **ILP branch-and-bound: reduced-cost fixing** with the cap2 dual (`R22_reduced_cost_fixing.md`) | Python model plus Rust prototype | Covers identical in every test. Nodes fell 1.4–2.1× in Python, and 1.4–1.75× in Rust with orderly on. Wall time with orderly fell only 1.0–1.1× (n=10 p=307: 63.9 → 58.6 s); with orderly off it fell 1.5–2.8×. | **Validated, incremental.** Re-benchmark at n=17/18 and with full RCF before landing. |
| 2 | Exact LP dual at rem=5, then RCF (LP duality) | `rcf.py`, HiGHS | 1.67× nodes at rem=5. At rem=6 the slack is about 1.0 and it gives 1.01×. | Superseded by #1: the cheap cap2 dual does as well and needs no LP solve. |
| 3 | **SAT / CP-SAT** with clause learning and symmetry breaking (fix class 1) | OR-tools 9.15 CP-SAT, 1 worker, enumerating all covers at n=9 p=251 | Found 2 of 117 covers in 600 s (17.6M branches). Our DFS does the full enumeration in 33.7 s plain and 7.3 s with orderly. | **Dead** (at least 80× slower). The instance looks random to the solver, so clause learning gets no leverage. |
| 4 | **Diophantine approximation / Bohr sets**: are level-1 covers reductions of small integer vectors? If so, one p-independent enumeration of low-height tuples could replace the top-prime searches. | `height.py`: minimum over units s of max\|s·u_i\| for every non-tight cover orbit | Heights reach 87 at n=10 p=251 (0.35p) and 90 at p=307, e.g. `[3,18,42,46,48,55,74,78,81,90]`. Only part of the covers are arithmetic. | **Dead**: covers are not low-height, which matches the dead Bohr-inverse-theorem route. |
| 5 | Coupling k=18 into k=19 through the LRC(n−1) slack ("strong private time": each speed of a k=19 cover owns a time where all others are outside the wider k=18 zone) | `spt.py`, 60 rem=5 subtrees at n=10 p=307 | 41,075 → 41,075 nodes; it only fires at leaves (34 times). | **Dead**, like irredundancy (<0.01%). |
| 6 | Mixed-radix Toner C.2 (×3 lifts for the k=19 tight orbit at p ≤ 61) | `c2mix.py`, checked against p=107 (j=2 reproduced) | Non-unit lifts blow up: p=59 L=3 gives 91,258; p=47 L=4 gives 386,688; the Python runs timed out at 900 s. | **Low.** It would need a C port, and non-tight survivors already flood p < 100. |
| 7 | **Additive combinatorics**. A cover means T·I = G in G = Z_p^*/±1: an additive complement of log(I) in Z_{(p−1)/2}, at covering density about 1.9. | Argument only | Kneser and Cauchy–Davenport bound sumsets, not unions of translates. Character sums are useless at this size: the Pólya–Vinogradov bound √p·log p ≈ 190 is bigger than m ≈ 42. | **Dead.** |
| 8 | Large sieve / counting in place of the product argument | Argument only | It loses ln N ≈ 2.9 nats per prime compared with ∏p ≤ ∏v. | **Dead.** |
| 9 | Several short integer relations (a rank-r relation sublattice) used as a mod-p filter | Counting | The number of candidate sublattices, about D^18, is far more than p^r for any useful D. | **Dead** (extends the earlier Beck–Everett verdict). |

## Literature check (2026-12-01)
- Allikvere, arXiv 2609.02604 (14–15 runners). It uses a two-branch covering search and a private-time bound; we already
  measured those as giving no gain. Its KZ partial-sum bound is on par with ours.
- Trakulthongchai, arXiv 2611.38398 (28 Nov 2026), on the structure of Lonely Runner spectra. Near-tight loneliness values
  form reciprocal arithmetic progressions. That is structural only and gives no algorithm. An *effective* version is still
  the most plausible route to a p-uniform L3 or rigidity lemma.
- Nobody has claimed k ≥ 18. Cairn Commons (27 Nov) still lists the verified range as ≤ 13 runners, plus Allikvere's
  unverified 14–15 claim.

## Bottom line
No new idea this round is a breakthrough on its own. The one positive result, reduced-cost fixing, is sound but adds little
on top of orderly at small n. The highest-value open items are unchanged:
1. A uniform proof of L3, the p-adic one-zero lemma (round 12, worth about 450× at k=19).
2. A lower floor (r21 screens; worth about 2× at most).
3. Tier B (about 1.4×).
4. Hardware.
