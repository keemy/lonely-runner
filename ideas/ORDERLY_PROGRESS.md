# Orderly.lean progress log (Lean O)

File: `LonelyRunner/Sieve/Orderly.lean`. Spec: `ideas/LISTS_k14_k19.md` §5.
Build: `~/.elan/bin/lake build LonelyRunner.Sieve.Orderly` (~10 s incremental).

## Status
- 2026-12-03 02:15: **Core DONE.** Builds clean: 0 sorry, 0 warnings. Axioms are
  `[propext, Classical.choice, Quot.sound]` for `exists_orderly_canonical_extImproper`, `exists_orderly_canonical_improper`,
  `no_extImproper_of_canonical_empty`, and `copyAt_copyAt`.
  Proved: `foldP`/`modInvP`/`copyAt` defs, `foldP_cast`, `foldP_eq_foldP_of_cast`, `modInvP_cast`, `copyAt_copyAt`
  (orbit closure), `copyAt_self`, `signFlip_fold_mod`, `exists_orderly_canonical_of_invariant` (generic key),
  ext/improper specializations, and the interface theorems `no_{ext,}improper_of_canonical_empty`.

## Remaining (part 3, optional but planned)
- Rust key `(ρ, σ, sorted)`; lemmas showing the O1/O3/O4 cuts never fire on a key-minimal cover and LEAF accepts it.
- HANDOFF/IDEAS notes once done.
