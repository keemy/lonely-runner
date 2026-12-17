# Five more ways to shorten the k = 19–21 proofs

**Round 3 · 17 December 2026**

## What changed

I used the [Round 2 implementation review](K20_VALIDATED_ROADMAP_ROUND_2.md#implementation-review--feedback-post-execution) and the working tree at `d650ccf`. The induction now reaches 18. The current conditional analytic targets are [542.00 for 19](../LonelyRunner/Sieve/StagedCellsN2Delta19.lean), [625.60 for 20](../LonelyRunner/Sieve/StagedCellsN2Delta20_625.lean) and [720.00 for 21](../LonelyRunner/Sieve/StagedCellsN2Delta21_720.lean).

I count 31 as closed for 20. The cache fix, LeafGates, extended search and W subdivision, GPU width weights, fleet preflight, cost-box clauses, coset shifts and units-only disjunctions are already available. I keep D fixed and price new factors in Q. I exclude overlapping factors, give no further credit for the completed 18 work, and distinguish a solver pilot from a completed gate. Each idea below has its own test and a condition for acting on it.

