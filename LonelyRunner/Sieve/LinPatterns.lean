module

@[expose] public section

/-!
# Linear-pattern Bool (zero-Mathlib)

`linPatterns p K` asks that every residue `a < K` appears as the discrete slope
`π_r(i) = K · ((r · (i+1)) % p) / p` for some `r < p`.

The inclusion `p > (K-1) K` is `linPatterns_of_mul_lt` in `LinPatternsBound.lean`.
Sub-threshold primes are `native_decide` shards under `LinPatterns/`.
-/

namespace LonelyRunner

/-- Linear patterns `a · (1,…,n) (mod K)` appear as discrete slopes
`π_r(i) = K · ((r · (i+1)) % p) / p`. -/
def linPatterns (p K : Nat) : Bool :=
  (List.range K).all fun a =>
    (List.range p).any fun r =>
      (List.range (K - 1)).all fun i =>
        decide (K * ((r * (i + 1)) % p) / p = (a * (i + 1)) % K)

end LonelyRunner
