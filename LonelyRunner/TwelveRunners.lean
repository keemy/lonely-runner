module

public import LonelyRunner.ElevenRunners
public import LonelyRunner.Sieve.ExtAssemblyTwelve
public import LonelyRunner.Sieve.RustTrust

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 12` runners (`n = 11` moving, gap `1/12`)

`primesElevenTrust` is the lift-hog-free `41`-prime DualCap+V2 list
`[47..277] \ {53, 59, 61, 73}` (`ln D ≈ 216.73 > 215.23`).
Every prime clears uniformly at `[2,2,3]` (`ell = 12`) in `RustTrustLog` (`lr-solver`
`EMPTY` + `LR_WSHIFT=1`). Glue and DualCap+V2 threshold are proved cleanly.
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_eleven : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_ten m hlt
  · exact lonelyRunnerPosInt_ten

theorem mem_rustEmptyLog_of_mem_primesElevenTrust {p : ℕ}
    (hp : p ∈ primesElevenTrust) : (11, 12, p) ∈ rustEmptyLog := by
  have hall : ∀ q ∈ primesElevenTrust, (11, 12, q) ∈ rustEmptyLog := by decide
  exact hall p hp

theorem dvd_speedProd_of_mem_primesElevenTrust {p : ℕ} (hp : p ∈ primesElevenTrust)
    (v : Fin 11 → ℕ) (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hppos : 0 < p := by
    have hall : ∀ q ∈ primesElevenTrust, 0 < q := by decide
    exact hall p hp
  exact dvd_speedProd_of_rustEmpty (mem_rustEmptyLog_of_mem_primesElevenTrust hp)
    (by omega) (by omega) hppos posInt_lt_eleven hinj hpos hce

/-- **Eleven moving runners, integer speeds, gap `1/12`.** -/
theorem lonelyRunnerPosInt_eleven : LonelyRunnerPosInt 11 ((1 : ℝ) / ((11 : ℕ) + 1)) :=
  posInt_eleven_of_primeDivs_trust posInt_lt_eleven fun _ hp =>
    dvd_speedProd_of_mem_primesElevenTrust hp

/-- **Lonely Runner Conjecture for `k = 12` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_twelve : LonelyRunnerConjecture 12 := by
  apply lonelyRunnerConjecture_of_posInt 11
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_eleven m hlt
  · exact lonelyRunnerPosInt_eleven

theorem lonelyRunnerConjecture_le_twelve {k : ℕ} (hk : k ≤ 12) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_eleven (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_twelve

end LonelyRunner
