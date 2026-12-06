# SPEED: weighted-overlap clique bound — the second-order bound for the razor-thin rem-9 nodes

Author: math helper (r29-silver), 2026-12-06.
- Prototypes: `overlap_proto/*.py`; box log at `/workspace/lr-ideas/work/r29-silver/notes.md`.
- Data: r29-bench `runs/didump_20_1193_53.txt`. These are 60 borderline rem-9 DI10 survivors at k21 p=1193 seed 53 (the heavy subtree), each |U| ≈ 190 × ≈ 400 allowed speeds.
- Context: r29-bench results §8d–e. LP z* ∈ (rem−0.25, rem+0.1] at these nodes, and a bound 0.25 stronger than LP would kill a whole level where the time is.

## 1. What does NOT work (proved on the dumps, so don't build these)
Each of these is an upper bound on |∪S| that must be maximised over r-subsets S. A local-search value of that max is a valid lower bound on the max, so a heuristic max ≥ |U| proves the bound can never prune the node.

| bound (maximise over 9-subsets) | heuristic max | \|U\| | verdict |
|---|---|---|---|
| Bonferroni-3, S1 − S2 + S3 | 415–447 | 186–196 | dead. Clustered selections (a time in all 9 sets, m=9) make C(m,3) explode, and any polynomial f ≥ [m≥1] that is tight at m = 1, 2, 3 must grow for large m |
| quadratic, S1 − (2/r)·S2 (tight only at m = 1 and m = r) | 210–220 | | dead |
| unweighted Hunter tree, S1 − maxST(overlap) | 198–209 | | dead |
| y-weighted Hunter, uniform y | 9.25–9.71 vs Y = 8.9–9.1 | | dead |
| **y-weighted Hunter with y = exact LP dual** | **8.15–8.21 vs Y = 8.90–9.06** | | **margin ≈ 0.7: alive** |

Also measured:
- Batched child bounds using the parent's y: kill 203/400 children. Every child dies by its own exact LP.
- Sibling-inherited child duals: worse, 136/334.

## 2. The bound (sound for any y ≥ 0)
**Notation.**
- Node: U = uncovered times, r = rem, allowed speeds V.
- Weights y_t ≥ 0 on U. Y = Σ_U y_t.
- l_i = y(A_i ∩ U) is the load of speed i; W_ij = y(A_i ∩ A_j ∩ U) is the weighted overlap.
- T_k = sum of the k largest loads in V.

**Lemma.** If S ⊆ V covers U, then
  Σ_{i∈S} l_i − Y = Σ_t y_t (m_t − 1) ≥ maxST_S(W),
where m_t = #{i∈S : t∈A_i} ≥ 1.
- Proof: for each t, the tree edges among the m_t sets containing t form a forest, so there are ≤ m_t − 1 such edges. Sum over t. (This is Hunter's inequality, y-weighted.)

**Consequences for a cover S with |S| ≤ r.**
1. Node condition (this is DI fixing): l_i + T_{r−1} ≥ Y for every i ∈ S.
2. Pair condition: W_ij ≤ l_i + l_j + T_{r−2} − Y for every pair i, j ∈ S. A single edge is a spanning tree of the pair, and Σ_S l ≤ l_i + l_j + T_{r−2}.
3. Hence S is a clique of size |S| in the compatibility graph G: allowed nodes from 1, edges from 2.
4. |S| ≥ LB := ⌈Y / max_i l_i⌉, the LP-type cover-size bound with the same y.

**Prune if ω(G) < LB.** Optional strengthenings inside the clique search:
- the triangle (path) tree condition W_ij + W_ik ≤ l_i + l_j + l_k + T_{r−3} − Y;
- the full maxST check on the final r-cliques.

## 3. Measured on the 30 first dumped nodes (k21 p=1193 seed 53, rem 9)

| dual y used | nodes pruned |
|---|---|
| exact LP dual (HiGHS) | **29/30**. LP alone (z* > 9): 9/30. Max clique is 4–8 where LB = 9; the one failure has z* = 8.863 |
| LP dual × U(0.97, 1.03) noise | 12/30 |
| × U(0.95, 1.05) | 6/30 |
| × U(0.9, 1.1) | 1/30 |
| ±20%, ±60%, InvDeg, uniform, ½(LP+uniform) | 0/30 |

- Graph sizes: 160–215 nodes, density 0.15–0.41.
- networkx exact clique: 0.01–0.9 s. A native bitset B&B will be orders of magnitude faster; see §4.

**Why it is so sensitive.**
- At an optimal dual, ~155 columns have load exactly 1, and the slack s = T_r − Y = r − z* is only 0.0–0.1.
- A typical pair overlap is W_ij ≈ 3 points × y ≈ 0.047 ≈ 0.15 > s, so most edges die.
- Any dual that is off by a few percent inflates T_{r−2} by more than 0.15 and the graph becomes complete.
- So this bound **complements an exact (or warm, near-exact) LP solve**. It cannot replace one.
- This is complementary slackness made combinatorial: an optimal fractional design with ~0.06 everywhere is consistent with first moments, but any 9 integral columns must overlap in y-weight by more than the LP slack.

## 4. Implementation plan
**Where.** At the decisive level only (r29-bench §8b: rem 8 for k20 p≈1031, rem 9 for k21), and only at DI10 survivors where the repaired dual leaves LB ≤ rem.
- Ideally gate on "z* ∈ (rem − 0.3, rem]". These are exactly the nodes where the LP fails today.

**Steps.**
1. Get a near-exact dual.
   - Use the existing LP (R24/R25 `LR_LPACTIVE`), warm-started from the parent's basis (dual simplex).
   - Accept y once primal-dual gap < 0.005 (scale-invariant test: r − Y/max l < s_target).
   - The bench's cold LP is ~3.6 ms per node, which is too expensive. A warm dual simplex from the parent basis should be 5–20× cheaper. Measure this first; it decides the lever.
2. Build loads and overlaps.
   - With bitsets of A_i ∩ U (3 words for |U| ≤ 192) and y quantised to 16-bit fixed point, compute l_i directly.
   - For W_ij, use bit-plane popcounts: 8–10 planes × 3 words × (#allowed nodes)²/2 ≈ 20k pairs × 30 popcnt ≈ 0.6M ops ≈ 150–250 µs.
   - Cheaper: compute W only for node pairs that pass the node condition (~200 of 400, so 20k pairs).
   - Or compute exact weighted sums over the ≤ 26 common times by AND-and-iterate (average overlap ≈ 3 bits, so ~5 ops per pair): ≈ 100k ops ≈ 30 µs.
3. Clique test: bitset B&B max-clique (Tomita/MCS style, greedy-colouring bound) with target LB.
   - Stop as soon as a clique of size LB is found (not prunable) or the colouring bound proves ω < LB.
   - Graph ≤ 256 nodes means 4-word adjacency rows. Expect 10–200 µs; cap at ~50k B&B nodes and fall through on cap.
4. Soundness: all inequalities hold for any y ≥ 0 and any cover of size ≤ r.
   - Use exact integer arithmetic on quantised y: floor l and W when used as upper bounds, and ceil when used as lower bounds.
   - With fixed-point, prune only if the inequalities hold with integer rounding toward "keep".

**Expected payoff.**
- A heavy rem-9 node costs ≈ 2.1–2.5 ms today: ~140 entered rem-8 children × 15 µs (r29-bench §8d).
- The LP alone kills 30–65% of them; LP + clique killed 97% on the dumps.
- If warm LP + overlap + clique cost ≤ 0.5 ms, the heavy subtrees run ≈ 3–4× faster. Those subtrees carry 10–30% of weighted time per prime, so the end-to-end gain is about 1.3–2× at the top primes.
- If the warm LP costs more than ~1.5 ms, the lever is a wash. That is the go/no-go measurement.

**Validation before building the full version.**
- Have r29-bench re-dump these nodes with the DI10 repaired dual alongside the cols, and rerun `clique3.py` with that y.
- Prediction from the noise test: the repaired dual alone will NOT be good enough. You need a few dual-simplex pivots or an LP solve.
