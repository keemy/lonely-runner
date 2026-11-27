module

public import LonelyRunner.TwelveRunners
public import LonelyRunner.Sieve.ExtAssemblyThirteen
public import LonelyRunner.Sieve.ThirteenCert
public meta import LonelyRunner.Sieve.ExtAssemblyThirteen
public meta import LonelyRunner.Sieve.RustTightLog

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 13` runners (`n = 12` moving, gap `1/13`)

`primesTwelveTrust` is the rust tight-only `[2,2,2,2]` (`ell = 16`) DualCap
list. Per-prime tight-orbit is the `rustTightLog_sound` axiom (log written
by `tools/emit_rust_trust.py --mode tight` after a completed `lr-solver`
search). Glue is proved. Idea B skips the `13^{11}` lift.
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_twelve : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_eleven m hlt
  · exact lonelyRunnerPosInt_eleven

theorem prime_of_mem_primesTwelveTrust {p : ℕ} (hp : p ∈ primesTwelveTrust) :
    Nat.Prime p := by
  have h : ∀ q ∈ primesTwelveTrust, Nat.Prime q := by native_decide
  exact h p hp

theorem hpgt_of_mem_primesTwelveTrust {p : ℕ} (hp : p ∈ primesTwelveTrust) :
    12 * 13 < p := by
  have h : ∀ q ∈ primesTwelveTrust, 12 * 13 < q := by native_decide
  exact h p hp

theorem mem_rustTightLog_of_mem_primesTwelveTrust {p : ℕ}
    (hp : p ∈ primesTwelveTrust) : (12, 16, p) ∈ rustTightLog := by
  have h : ∀ q ∈ primesTwelveTrust, (12, 16, q) ∈ rustTightLog := by native_decide
  exact h p hp

theorem dvd_speedProd_of_mem_primesTwelveTrust {p : ℕ} (hp : p ∈ primesTwelveTrust)
    (v : Fin 12 → ℕ) (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_thirteen_of_rustTight
    (prime_of_mem_primesTwelveTrust hp) (hpgt_of_mem_primesTwelveTrust hp)
    (mem_rustTightLog_of_mem_primesTwelveTrust hp) posInt_lt_twelve hinj hpos hce

/-- **Twelve moving runners, integer speeds, gap `1/13`.** -/
theorem lonelyRunnerPosInt_twelve : LonelyRunnerPosInt 12 ((1 : ℝ) / ((12 : ℕ) + 1)) :=
  posInt_twelve_of_primeDivs_trust posInt_lt_twelve fun _ hp =>
    dvd_speedProd_of_mem_primesTwelveTrust hp

/-- **Lonely Runner Conjecture for `k = 13` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_thirteen : LonelyRunnerConjecture 13 := by
  apply lonelyRunnerConjecture_of_posInt 12
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_twelve m hlt
  · exact lonelyRunnerPosInt_twelve

theorem lonelyRunnerConjecture_le_thirteen {k : ℕ} (hk : k ≤ 13) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_twelve (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_thirteen

end LonelyRunner
