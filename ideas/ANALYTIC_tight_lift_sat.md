# ANALYTIC: the composite tight-lift "d = 5 / d = 7 wall" is only a certificate-format wall

Author: math helper (r29-analytic), 2026-12-06. Scripts are on the box in `/workspace/lr-ideas/work/r29-analytic/scratch/`:
`tight_bad.py` builds the boxes, `tight_sat.py` runs the SAT check (needs `pip install python-sat`), `tight_tree.py` builds trees.

## Statement
`HypTightH K Q` (CompositeTightOrbit.lean) asks, for each prime power d ∥ N = K+1:
"every m ∈ Z_d^K with `WitnessFreeLift K Q d m` is `DiagLift`".

By `interval_model`, each constant-floor interval (α,β) of τ ↦ (⌊Nτu_i⌋)_i, together with a shift s ∈ Z_d, gives a
"box". m is witnessed by that box iff (A_i + s·(N/d)·m_i) mod N ∉ {0, N−1} for every i.
So the claim is a pure finite covering statement:

> Z_d^K \ {diagonals j·u} ⊆ ∪_{(A,s)} Box(A,s).

Each box only constrains the coordinates with A_i ≡ 0 or −1 mod N/d, and it forbids one value of m_i on each of them.

The box counts reproduce the repo's rule counts exactly: 2920 for std19 at d=5, and 3205 for u19Base
(FLOOR_K20_K21.md §u*). So this is the same model that `checkTightCertTree` uses.

## Result: single-thread SAT (CaDiCaL via pysat)
Encoding: one-hot variables, one clause per box ("m hits a forbidden value of the box"), and every diagonal excluded.

| case | boxes | non-diagonal bad m | time |
|---|---|---|---|
| K=19 std (k=20), d=4 | 1461 | **0 (UNSAT)** | 0.2 s |
| K=19 std, d=5 | 2920 | **0 (UNSAT)** | 0.3 s |
| K=19 u* = (1..17,19,36), d=2 / 4 / 5 | 353 / 1567 / 3205 | **0 / 0 / 0** | ≤ 0.3 s |
| K=20 std (k=21), d=3 | 944 | **0** | 0.2 s |
| K=20 std, d=7 | 5586 | **0** | 22 s |
| sanity: (K,d) = (4,5),(6,7),(7,8),(8,3),(8,9),(10,11),(15,4),(15,16) | — | 0 | ≤ 97 s |

The pure Python DFS (`tight_bad.py`) agrees on every case it could finish:
- K=9 with d=2,5;
- K=11 with d=2,3,4;
- K=14 with d=3,5;
- K=19 with d=4.

So `HypTightH 19 Q`, `HypTightH 20 Q` and the u* analogue at d=4,5 are TRUE for all Q ≥ Q0, with the repo's Q0 = 10000/20000.
"min_fail = 6/19" only says that no box is decided by 5 or fewer coordinates. It does not mean a tree needs 5^19 leaves.

**Control.** The "obvious" boxes, i.e. the intervals next to the points c/N, are NOT enough. With only those there are
many bad m, e.g. a single change at coordinate 18. For K=19, the coordinates ≡ 2 mod 4 cannot be seen at the points c/20.

What the point family does give is a clean F_d structure (CRT, N = d·e). The witness condition becomes:
- the graph of m on the class e | i must avoid a line through 0;
- the graph of m on the class i ≡ r (mod e) must miss some nonzero intercept of a line of the same slope.

Diagonals fail both conditions at once. The off-lattice intervals are what cover the other residue classes.

## Certificate sizes
Greedy decision tree: branch on an unassigned coordinate of the open box with the fewest unassigned coordinates.

| case | leaves (with m_1 = 0 normalisation) |
|---|---|
| K=19 d=4 | 6,468 (24,378 without symmetry) |
| K=19 d=5 | 755,840 (about 3.8M without symmetry) |
| K=20 d=3 | 312 |
| K=20 d=7 | not finished: a 25-min run was cut off by the box restart. Expect it to be larger than d=5. |

## Two symmetry lemmas cut every tree by a factor d(d−1)
1. **Diagonal shift.** m ↦ m + j·u maps Box(A,s) to Box(A',s), where A' is the floor vector at τ + sj/d.
   This works because N(τ + sj/d)u_i = Nτu_i + sj(N/d)u_i is an integer shift.
   So `WitnessFreeLift` is invariant, and we can normalise m_1 = 0.
2. **Unit scaling.** m ↦ c·m with c ∈ Z_d^* maps Box(A,s) to Box(A, s·c^{-1}).
   So we can normalise the first nonzero m_i to 1.

Both maps preserve diagonality. With both, d=5 needs about 755,840 / 4 ≈ 1.9e5 greedy leaves.

## Implementation (Lean / solver)
Do not try `by decide` on raw trees for d=5 or d=7. The options, cheapest first:

a. **Symmetry lemmas plus a normalised tree.** Prove `witnessFreeLift_diag_shift` and `witnessFreeLift_unit_smul` in Lean.
   Then check a normalised tree by `native_decide` or through the existing external-replay trust axiom.
   That is about 2e5 leaves × ~20 bytes, i.e. a few MB, and it checks in seconds natively.
b. **Box-index leaves.** Each leaf stores the index of a box (A,s), and the checker confirms the leaf's partial assignment
   satisfies that box. This is the existing TightCertTree with fewest-open-box branching, which is what fixes the
   10k-node aborts.
c. **SAT-proof fallback.** Export the CNF and check an LRAT UNSAT proof with a verified checker (cake_lpr).
   The CNF has about 100 variables and 3000–5600 clauses.

What this closes:
- `hypTightH_19_of_trees` (d=4 was already fine; d=5 now needs a or b);
- `hypTightH_20_of_trees` (d=3 is trivial at 312 leaves; d=7 needs a or b);
- `hypTightH_u19_of_d5Tree`.

So the "u* blocks tight-lift-only at every k=20 prime" obstruction is false as mathematics. What is left is engineering.

**Scope:** this kills NON-diagonal lifts only. Diagonal lifts of u* still need the floor job's argument: they die once 20 | ℓ
through the real-time W / few_except rules.

## Caveats
- This is a computer check, not a human proof.
- I did not independently re-derive the shortest-interval Q0. The matching rule counts make it very likely this is the same model.
