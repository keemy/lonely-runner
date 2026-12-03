# W — Toner Lemma C.3 (weighted shift) as a lift-time prune for composite d | ℓ

Lemma C.3 (Allikvere for 16 speeds; Toner's App. C): let d ≥ 2, E = {i : d ∤ u_i}, g_i = gcd(u_i, d).
If |E| ≥ 2 and Σ_{i∈E} g_i·⌈2d/(K g_i)⌉ < d, then u has a witness.
- It needs LRC for at most n−2 distinct speeds (the speeds divisible by d).
- E and g_i depend only on u mod d, so for d | ℓ it applies to a whole residue class mod ℓp.
- `hasFewExceptionPrime` (Allikvere 4.6) is the special case d = q prime.

`W_weighted_shift.patch` changes only `tools/solver/src/math.rs`, which is byte-identical between the box copy
and the Mac. The patch:
- adds `wshift_d`, the composite divisors of ℓ, enabled by `LR_WSHIFT=1`;
- adds the check to `check_div_obstruction`, counted as `few_ext`.

Validation (n = 18, ℓ = 4..16, p = 41..199):
- It fires: `few_ext` went 0 → 1e2..2e7.
- Soundness rests on the lemma; it was not cross-checked against a brute-force witness search this round.
- On its own it does **not** close p ≤ 199 at n = 18 (see T). Its value is at p ≥ 211 with ℓ = 16/32,
  where sampled shards show 0 non-tight survivors.

Lean: generalize `CompositeElim.hasFewExceptionPrime` from prime q to any d | ℓ with the g_i weights.
Toner's proof is 6 lines: shifted times t0 + j/d, and LRC(m ≤ n−2) for t0.
Do not use it for certificates until that lemma exists.


> **Round 18 update:** soundness is validated. The mechanism brute force found 0 failures in 1.07e8 cases, and the relaxed control found 106,773 failures. In the solver, W only removes survivors. W is required at p ≈ 211 (ℓ = 16 floods without it). See `R18_tight_orbit_and_floor.md` §1.
