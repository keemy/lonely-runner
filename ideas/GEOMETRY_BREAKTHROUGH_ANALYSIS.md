# Is there a geometry breakthrough that cuts compute by orders of magnitude? (analysis, 2026-12-05)

Reasoning plus back-of-envelope numbers only; **no experiments run.**

## 1. Cost model: what a "nat" of `log B` is worth
- Level-1 cost per prime grows like `p^6`. Knuth O4 at n = 17 from 307 to 701: `1.15e12 → 1.6e14` nodes, so the exponent is ≈ 6.0.
- The list is roughly every prime up to `P`, and `θ(P) ≈ P`, so `P ≈ need = log B − ln baseLcm`. Total cost then scales like `∫ p^6 ≈ P^7`.
- `d ln(cost) / d(nat) ≈ 7 / P` ≈ **0.9 % per nat** at k = 19 (`P ≈ 787`).
- So Tier B's −38 nats bought about 30 %. A 10× saving needs about **−260 nats** (k = 19: 755 → ~500), and 100× needs about −520.
  Successive geometry tiers deliver 30–40 nats each and are saturating (estimated remaining Tier B is −10..−20).
  **Improving `B` within the current method cannot give an order of magnitude.**

## 2. Where the slack actually is
- `log B ≈ n · ln‖v‖_eff`. The relation lattice `v^⊥ ∩ Z^n` has det `‖v‖`, and its successive minima come out around 12
  (≈ 2.5 nats each) under worst-case Hermite/KZ reasoning. That gives `ln‖v‖ ≈ 43` per speed, times n speeds, ≈ 755.
- Real near-counterexamples (near-tight vectors) have small speeds: `ln 18! ≈ 36`. The truth is probably `log B ~ 10²`, so the
  slack is ~7×. It sits in the worst-case lattice reasoning, and closing it is the R23 "inverse theorem" (covers mod large p
  ⇒ bounded height). That is research-level (Freiman/Bilu/flatness type, and quantitatively vacuous at n = 17 to 20).

## 3. The structural `n`-fold waste
The sieve learns only "some coordinate ≡ 0 mod p", i.e. one factor `p` of the *product*, while geometry naturally bounds a single
speed. That costs a factor n in the nats needed. Order-of-magnitude levers have to recover this:

| lever | gain if it worked | status |
|---|---|---|
| multiplicity (`p²` per prime) | needed nats halve → `P ≈ 400` → cost × `0.0088·(1+X)`, where X = cost of the extra search relative to the main one | banned in HANDOFF after 16 rounds |
| uniform large-p ("only tight covers for p > P0") | large primes free | R23 barrier (inverse theorem) |
| forcing primes onto the same coordinate | up to n× fewer nats | same obstruction as multiplicity |

### Why multiplicity keeps dying (root cause, re-derived)
Case: exactly one coordinate divisible by p, `v_1 = p·w`. To use it we need times where runner 1 is lonely.
- **Modulo p (level 1):** runner 1 sits at 0 all the time. There is no level-1 pruning, so the search starts at a higher level.
- **Level `ℓp` with small ℓ coprime to p (CRT-separable, cheap):** runner 1's angle is `τ·w/ℓ`. It works iff `ℓ ∤ w`, which leaves an
  unbounded **tail** (`w ≡ 0 mod lcm(ladder)`). Closing the tail needs a max-speed bound
  (e.g. Malikiosis–Santos–Schymura, `ln M ≈ 85` at n = 18), so ladder moduli up to about 90, which is too expensive.
- **Level `p²`:** the tail is free (`p² | v_1` already gives `p²`). But it is a 2-D cover problem over `p²` times, costing about
  `(p²)^6 = p^12`. That's the "p^16" in IDEAS.
- **Arbitrary real `t0` on the progression `t0 + Z/p`:** runner 1's angle is constant along it, which is neat and tail-free. But the residual
  "n−1 shifted dilates cover `Z_p`" problem is trivially satisfiable when residues repeat (equal `d_i` with spread shifts), so it can't certify.
- **Break-even:** even the cheapest case (w odd: odd times mod 2p covered by n−1 runners) likely costs `X ≈ 2^{depth}` ≈ 10–60× the main
  search. With X = 64 the net gain is only about 1.7×. It is only a breakthrough if X ≲ 10 **and** the tail is solved.

## 4. Realistic big multipliers (not geometry)
- **GPU cover DFS:** 10²–10³×. Still the biggest lever.
- **Floor primes 61..163 at k = 19:** ≈ 100 nats → about 15 fewer top primes → ~2.5×. The blocker is survivors (2-adic ladders), not geometry.
- **Screened prime powers** (289, 343, 361, …): cheap extra nats.

## 5. If someone wants to test multiplicity cheaply (needs user OK; IDEAS bans Idea C)
Measure X and emptiness for the "w odd" case at one top prime (e.g. k = 19, p = 787). The test: do n−1 residues mod 2p, all nonzero mod p,
cover every odd time mod 2p at threshold `1/(n+1)`? About 1–2 h to prototype on top of `lr-solver`. Only worth pursuing further if X ≲ 10.

## 6. Round 2 (2026-12-05, after Silver closed k = 19; frontier k = 20/21)

### 6a. Case-coupled sieve: checked against the cell data, and it doesn't pay
Idea: the product bound is a max over relation-rank cells `(r, a_supp)`. If the binding cells were *structured* (few explicit
small relations), those residues would lie on a codim-r subspace mod p. They could be sieved far more cheaply, and the global max would drop.
Data (`scripts/staged_cells_data.json`, Stage-1 AllOK per-cell bounds, n = 20): max by rank is
`r=4: 867.3, r=5: 864.1, r=6: 853.5, r=7: 842.9, r=8: 829.9`, and r ≤ 3 is empty. The cells are **flat**, about 13 nats per rank step.
Carving out every r ≤ 7 cell gains only about 37 nats, and the relation types at higher rank/support are far too many to enumerate.
Not a breakthrough.

### 6b. Uniform large-p ("top primes free") is the same geometry, and vacuous at p ~ 10³
A level-1 cover mod p means the order-p subgroup `⟨a/p⟩ ⊂ T^n` misses the lonely box Q (side `(n−1)/(n+1)`). Flatness / KL / Minkowski then
force short relations `h·a ≡ 0 (mod p)` only once `p ≫ (2/s)^n ≈ 3·10^6` (n = 19). Below that, random tuples already have relations of
ℓ1 ≈ 5, so there's no constraint. Making it effective is exactly the flag product bound (`ln‖v‖ ≈ 42` per coordinate), so it adds nothing.

### 6c. The floor is the biggest *math* lever left (k = 21, best bound 839.37, `D_forced` for n = 20)
| usable floor | p_max | relative level-1 cost (Σ p^6) |
|---|---|---|
| 23 | 863 | 1.00 |
| 61 | 907 | 1.30 |
| 113 | 953 | 1.88 |
| 163 | 997 | 2.55 |
| 211 | **1039 (> 1025 solver limit)** | 3.55 |
| 263 | 1091 | 4.83 |

So the floor decides both a ~2–5× cost factor and whether k = 21 fits in the solver at all. Small-prime survivors are **not** small-height
vectors. Example: R19's k = 19 p = 127 survivor has min-height unit scaling 53 ≈ 0.42p, i.e. generic. They are **2-adic families**: most
coordinates ≡ 0 mod 2^5..2^8. They are near-misses of Toner's W (Lemma C.3): for that example, `Σ g_i⌈2d/(K g_i)⌉ = 40` vs `d = 32`.
A family-level lemma for these (a sharper W, or a C.2-style criterion for "few low-valuation coordinates") is the concrete math target.

### 6d. Bottom line
No order-of-magnitude math lever is visible with current tools. Realistic math gains at k = 21 are: floor (~2.5–3.5×; this is what makes
k = 21 fit), plus more geometry (~1.5× per 50 nats). After that, GPU.
