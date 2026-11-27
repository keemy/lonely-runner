module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.RustTrustLog
public import LonelyRunner.Sieve.RustTightLog
public import LonelyRunner.Sieve.TightOrbitAssembly

@[expose] public section

/-!
# Trust boundary for rust-emptied `I_ext`

`k ≤ 11` is kernel-checked (`native_decide` of FastSieve / CoverChecker).
New `k` proofs use this module instead of re-running that search in Lean.

`rustEmptyLog_sound` is an **extra axiom**: it asserts every `(n, ell, p)` in
`rustEmptyLog` has empty `I_ext`. The log is written only by
`tools/emit_rust_trust.py`, which refuses to emit unless `lr-solver` printed
`EMPTY` for that triple.

`rustTightLog_sound` is the idea-B companion: every ext-improper tuple at
`(n, ell, p)` in `rustTightLog` lies in the tight orbit. Used when `K = n+1`
is prime and a completed rust search is tight-only (`--mode tight`). Combined
with `dvd_speedProd_of_tight_stage` this skips the `K^{n-1}` lift.

Do not import this module from `LonelyRunner.lean` unless the user asked for a
`k` that uses rust-trust.
-/

namespace LonelyRunner

open scoped BigOperators

/-- **TRUSTED rust emptiness.** If `(n, ell, p)` is in `rustEmptyLog`, then
`I_ext(n, ell, p) = ∅`. Not on `[propext, Classical.choice, Quot.sound]` alone. -/
public axiom rustEmptyLog_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ rustEmptyLog) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper ell p u

/-- Prime gate from a rust-log entry. Same conclusion as a FastSieve shard. -/
theorem dvd_speedProd_of_rustEmpty {n ell p : ℕ}
    (hlog : (n, ell, p) ∈ rustEmptyLog)
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev hn hell hp hprev
    (rustEmptyLog_sound hlog) hinj hpos hce

/-- **TRUSTED rust tight-only search.** If `(n, ell, p)` is in `rustTightLog`,
every `I_ext(n, ell, p)` tuple is in the signed unit-orbit of `(1,…,n)`. -/
public axiom rustTightLog_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ rustTightLog) :
    ∀ u : Fin n → ℕ, isExtImproper ell p u → inTightOrbitOf p u

end LonelyRunner
