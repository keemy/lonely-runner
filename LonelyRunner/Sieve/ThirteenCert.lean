module

public import LonelyRunner.Sieve.RustTrust
public import LonelyRunner.Sieve.LinPatternsBound

@[expose] public section

/-!
# `k = 13` idea-B glue (`K = 13` prime, `n = 12`)

Stage-1 `[2,2,2,2]` (`ell = 16`, coprime to 13). `p > 156` has `linPatterns`.
Tight-only rust search (`rustTightLog`) plus `dvd_speedProd_of_tight_stage`
skips the `13^{11}` lift.
-/

namespace LonelyRunner

open scoped BigOperators

instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem linPatterns_thirteen_of_gt {p : ℕ} (hp : 12 * 13 < p) :
    linPatterns p 13 = true :=
  linPatterns_of_mul_lt (by omega) (by omega)

/-- k=13 prime gate from a rust tight-only log entry at `ell = 16`. -/
theorem dvd_speedProd_thirteen_of_rustTight {p : ℕ}
    (hp : Nat.Prime p) (hpgt : 12 * 13 < p)
    (hlog : (12, 16, p) ∈ rustTightLog)
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 12 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage (K := 13) (by omega) hp
    (Nat.lt_trans (by omega : 13 < 156) hpgt) (by omega) (by decide)
    (linPatterns_thirteen_of_gt hpgt) hprev
    (fun u hu => rustTightLog_sound hlog u hu) hinj hpos hce

end LonelyRunner
