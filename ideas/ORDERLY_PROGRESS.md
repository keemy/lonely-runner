# Orderly.lean progress log (Lean O)

File: `LonelyRunner/Sieve/Orderly.lean` (~425 lines). Spec: `ideas/LISTS_k14_k19.md` §5.
Build: `~/.elan/bin/lake build LonelyRunner.Sieve.Orderly` (~10 s incremental). Not imported by `Sieve.lean` or `LonelyRunner.lean`.

## Status: DONE (math level), 2026-12-03 02:20
0 sorry, 0 native_decide, 0 warnings. Every exported theorem uses only `[propext, Classical.choice, Quot.sound]`.

- `foldP` (rust `fold_mod`), `modInvP` (rust `inv`), `copyAt` (rust `ratio`), `KeyMinimal`.
- `copyAt_copyAt` (orbit closure) and `copyAt_self`.
- `exists_orderly_canonical_of_invariant`: for any key into a linear order, a nonempty unit/sign-invariant set of `B(ℓ,p)`
  tuples has a member whose folded residues contain 1 and are key-minimal among their copies. No condition mod ℓ (fix0 off).
- `exists_orderly_canonical_{extImproper,improper}` and the interface forms `no_{ext,}Improper_of_canonical_empty`.
- Rust key `orderlyKey = (rhoK, sigmaK, tail)`. `orderly_O1`, `orderly_O3`, `orderly_O4`: each cut never fires on a key-minimal cover.
  `leafCanonical_iff_keyMinimal` covers LEAF.

## Not done / trust boundary
- DFS invariants: ρ = rootRank(acc[1]), σ = rank1 ρ (acc[2]) at split depth ≥ 2, and sibling-forbid completeness. Also the Rust code itself.
- No `FastSieve` / LRC1 `OP_ORDERLY_CUT` integration. Lean still cannot *replay* an O-pruned search. That needs edits to
  `FastSieve.lean`, which `.cursor/rules` forbids without user approval.
- What this buys now: the k = 13 `--orderly` tight log (and future O runs) depend only on the Rust implementation plus those
  DFS invariants, not on an unproved math claim.
