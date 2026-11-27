module

public meta import FastSieve
public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.FastCertChecker

@[expose] public section

/-!
# `k = 11` stage-1 orbit certificates

`stepsTen = [(2,true)×4]` gives `ell = 16`, coprime to `K = 11`. Combined with
`dvd_speedProd_eleven_of_tight_stage` this skips the `×11` lift for every prime
`p > 110`.
-/

namespace LonelyRunner

open scoped BigOperators

theorem stepsProd_ten : stepsProd stepsTen = 16 := by decide

theorem validFixSteps_ten : validFixSteps (2 ^ 4) 1 stepsTen := by
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  exact ⟨by decide, fun _ => by decide, trivial⟩

/-- `fastTightOrbitChainSearch 10 p stepsTen = true` ⇒ every ext-improper tuple at
level `16` lies in the tight orbit modulo `p`. -/
theorem fastTightOrbitChainSearch_sound_ten {p : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcheck : fastTightOrbitChainSearch 10 p stepsTen = true) :
    ∀ u : Fin 10 → ℕ, isExtImproper 16 p u → inTightOrbitOf p u := by
  have hcop_16p : Nat.Coprime (2 ^ 4) p := by
    refine Nat.Coprime.pow_left 4 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega : 0 < 2) h
      omega).symm
  have h := fastTightOrbitChainSearch_sound (n := 10) (p := p) (q := 2) (k := 4)
      (ell_rem := 1) (by omega) Nat.prime_two (by omega) hp hp2
      hcop_16p (Nat.coprime_one_left _) stepsProd_ten validFixSteps_ten hcheck
  simpa using h

/-- k=11 prime gate from a stage-1 `[2,2,2,2]` orbit certificate (`110 < p ≤ 509`). -/
theorem dvd_speedProd_eleven_of_tight_search_ten {p : ℕ}
    (hp : Nat.Prime p) (hpgt : 10 * 11 < p)
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch 10 p stepsTen = true)
    {v : Fin 10 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_eleven_of_tight_stage hp hpgt (by decide) (by decide) hprev
    (fun u hu => fastTightOrbitChainSearch_sound_ten hp
      (Nat.lt_trans (by omega : 2 < 110) hpgt) hcheck u hu)
    hinj hpos hce

/-! ### Emptiness chain `[2,2,2,2,11]` (`ell = 176`) for `p ≤ 110` -/

/-- Stage-1 `[2,2,2,2]` plus the `×11` lift. Used when `linPatterns` does not apply. -/
def stepsTenEleven : List (ℕ × Bool) :=
  [(2, true), (2, true), (2, true), (2, true), (11, false)]

theorem stepsProd_tenEleven : stepsProd stepsTenEleven = 176 := by decide

theorem validFixSteps_tenEleven : validFixSteps (2 ^ 4) 1 stepsTenEleven := by
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, ?_, trivial⟩
  intro h
  cases h

/-- `fastCoverChainSearch 10 p stepsTenEleven = true` ⇒ `I_ext(10, 176, p) = ∅`. -/
theorem fastCoverChainSearch_sound_tenEleven {p : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hp11 : p ≠ 11)
    (hcheck : fastCoverChainSearch 10 p stepsTenEleven = true) :
    ∀ u : Fin 10 → ℕ, ¬ isExtImproper 176 p u := by
  have hcop_16p : Nat.Coprime (2 ^ 4) p := by
    refine Nat.Coprime.pow_left 4 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega : 0 < 2) h
      omega).symm
  have hcop_11 : Nat.Coprime 11 (2 ^ 4 * p) := by
    refine Nat.Coprime.mul_right (by decide) ?_
    exact ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr fun hdvd =>
      hp11 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd).symm)
  have h := fastCoverChainSearch_sound (n := 10) (p := p) (q := 2) (k := 4)
      (ell_rem := 11) (by omega) Nat.prime_two (by omega) hp hp2
      hcop_16p hcop_11 stepsProd_tenEleven validFixSteps_tenEleven hcheck
  simpa using h

theorem dvd_speedProd_eleven_of_cover_tenEleven {p : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hp11 : p ≠ 11)
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastCoverChainSearch 10 p stepsTenEleven = true)
    {v : Fin 10 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev (n := 10) (ell := 176) (p := p)
    (by omega) (by omega) hp.pos hprev
    (fastCoverChainSearch_sound_tenEleven hp hp2 hp11 hcheck) hinj hpos hce

end LonelyRunner

