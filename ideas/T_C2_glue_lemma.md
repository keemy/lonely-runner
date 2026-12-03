# T-glue: Lean plan for Toner Prop C.2 (tight orbit killed at level 2^j·19·p, j ≤ 5), k = 19

Status: proof sketch against the current repo API. It was checked by reading `TightOrbit.lean`, `CompositeElim.lean`, `Symmetry.lean`, `Lifting.lean` and `LinPatternsBound.lean`. No Lean has been written.

Compute side: `T_c2inc.py` and `R18_tight_orbit_and_floor.md` §2. The minimal j per prime and the W-dependence are in the table at the end of this doc.

## Goal
For n = 18, K = 19, and each prime p in P_C2 (= 61..317 minus 59) with its j = j(p), prove:

```lean
theorem c2_tight_orbit_kill {p j : ℕ} (hp : p.Prime) (hp19 : 19 < p) (hj : 342 < 2^j * p)
    (hcert : c2Cert p j = true)                       -- per-prime finite check (below)
    {c} (hc : Nat.Coprime c p) {σ ε} {u : Fin 18 → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val+1) (ε i)) :
    ¬ isExtImproper (2^j * 19) p u
```

The solver then uses the chain [2,…,2,19] (ℓ = 2^j·19) for every tight-orbit cover at p. This replaces the `B_tightgen` per-prime check and its Knuth cost.

## Proof (5 steps)
1. **Normalize to htight : u i % p = i+1.**
   - Copy the body of `not_isExtImproper_of_tightOrbit`, with `ell := 2^j*19` in place of `K`.
   - `exists_unit_mul_mod_eq_one` needs `Nat.Coprime (2^j*19) p`, which holds because p ∉ {2, 19}.
   - `isExtImproper_unitScale`, `isExtImproper_signFlip` and `isExtImproper_comp_perm` are already generic in ell.
   - `sub_mod_prime` only needs `inB`.
   - New code: about 0. It's a generalization of the existing lemma (or a copy) with ell as a parameter.
2. **Descend to level 2^j.**
   - `isExtImproper_of_dvd_level (f := 2^j) (ell := 2^j*19)` gives that `v := u mod 2^j p` is `isExtImproper (2^j) p v`, with `v i % p = i+1`.
3. **Finite certificate `c2Cert p j`** (decide / native_decide, one shard per p). It is a Bool that walks levels 2^1..2^j.
   - At level 2^m, it keeps the list S_m of tuples w mod 2^m p that satisfy all of the following:
     - w i ≡ i+1 (mod p);
     - w is a lift (w_i ∈ {x_i, x_i + 2^(m−1)p}) of some x ∈ S_(m−1);
     - w is not ext-proper at level 2^m p, meaning no grid time witness, no gcd obstruction, and no `hasFewExceptionPrime`.
   - At m = j it checks that every w ∈ S_j has the form w i = (B·(i+1)) mod 2^j p for some B ≡ 1 (mod p) with B odd.
   - **Soundness lemma** (by induction on m): every ext-improper tuple at level 2^m with the tight residues mod p reduces mod 2^(m−1)p to an element of S_(m−1). This uses `isExtImproper_of_dvd_level` with f = 2^(m−1), ell = 2^m, plus the fact that the lift set is exactly the two choices per coordinate.
   - So `v ∈ S_j`, and v = B·(1..18) mod 2^j p.
   - Size: the lists have at most a few thousand entries per level for p ≥ 61. The worst is p = 61 at j = 5.
4. **Rescale to the identity.**
   - B is odd and B ≡ 1 (mod p), so `Nat.Coprime B (2^j p)`.
   - Use CRT to pick a with a·B ≡ 1 (mod 2^j p) and a ≡ 1 (mod 19), so `Nat.Coprime a (2^j*19*p)`. Generalize `exists_unit_mul_mod_eq_one` to a composite modulus: there is a with `Nat.Coprime a (ell*p)` and `(a*x) % M = 1` whenever M | ell·p, gcd(ell·p/M, M) = 1 and gcd(x, M) = 1.
   - Then u' := `unitScale (2^j*19) p a u` is `isExtImproper (2^j*19) p` (by `isExtImproper_unitScale`), and u' i % (2^j p) = i+1. That follows from a variant of `unitScale_mod_p` with modulus 2^j p, using that 2^j p divides the level.
5. **Change level and apply Lemma 4.3.**
   - New lemma `isExtProper_congr_level (h : ell*p = ell'*p') : isExtProper ell p v ↔ isExtProper ell' p' v`. It's true because `isProper` (via `gcdExcept … (ell*p)` and `hasTimeWitness` on `ell*p`) and `hasFewExceptionPrime` (d ∣ ell*p) depend only on the product. `inB` is NOT product-invariant (¬p ∣ x), but `tight_lifts_extProper` doesn't need it.
   - Then `tight_lifts_extProper (K := 19) (p := 2^j*p) (hp : 0 < 2^j p) (linPatterns_of_mul_lt (by omega) hj) (htight := …)` gives `isExtProper 19 (2^j p) u'`.
   - Transport that to `isExtProper (2^j*19) p u'` and contradict step 4.

**New Lean total:**
- the ell-generic step 1;
- the composite-modulus unit lemma;
- `isExtProper_congr_level`;
- `c2Cert` and its soundness induction;
- a per-prime `native_decide`.

All of it is mechanical, with no new mathematics. The one exception is the W exclusion below.

## W-dependence (important)
`T_c2inc.py` also discards lifts killed by Toner C.3 (weighted shift for composite d = 4, 8, …, 2^(j−1)). That rule is NOT in `isExtProper`.
- If `c2Cert` can't use W, a prime needs either a larger j or W landed in Lean as a third disjunct of `isExtProper`. The Lean statement of W is in `W_weighted_shift.md`.
- `nows.out` (Round 19) re-ran the check with W off. The result per prime is in the table at the end.
- Use `NOWS=1 python3 T_c2inc_nows.py 18 p J` to reproduce. That's the same checker with the C.3 exclusion disabled.
