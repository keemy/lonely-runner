import LonelyRunner.Sieve.LinearMetricW
import LonelyRunner.Sieve.StagedClosure

/- Arithmetic screens only. No assumption about successful prime runs. -/
namespace K20Review

open LonelyRunner.LinearMetricW LonelyRunner.Staged

def base : ℕ := 232792560
def small : List ℕ := [37, 59, 73, 79]

def through (hi : ℕ) : List ℕ :=
  small ++ ((List.range (hi + 1)).drop 127).filter isPrimeFast

def screen (ps : List ℕ) : Bool :=
  checkPrimeCert base 628 ps 628 0 0 1 (base * ps.prod)

def ranked (p : ℕ) : List ℕ :=
  ((through 739).filter (fun q => !([701, 727, 733].contains q))) ++
    (if p < 757 then [p, 757] else [757, p])

def shortList : List ℕ :=
  ((through 733).filter (fun q => !([701, 727].contains q))) ++ [739, 757]

def withExtra (p : ℕ) : List ℕ := p :: shortList

example : screen (through 733) = false := by native_decide
example : screen (through 739) = true := by native_decide
example : screen ((through 739).erase 661) = true := by native_decide
example : screen ((through 739).erase 673) = false := by native_decide
example : screen (ranked 751) = true := by native_decide
example : screen (ranked 797) = true := by native_decide
example : screen (23 :: through 733) = true := by native_decide
example : screen (29 :: through 733) = true := by native_decide
example : screen (withExtra 23) = true := by native_decide
example : screen (withExtra 29) = true := by native_decide

-- The hypothetical smaller target still needs an analytic certificate.
example : checkPrimeCert base (3128/5) (through 733) 626 400 1 1000
    (base * (through 733).prod) = true := by native_decide

example : screen shortList = false := by native_decide
example : checkPrimeCert base (62796/100) shortList 628 40 1 1000
    (base * shortList.prod) = true := by native_decide
example : 2229 * 10^261 ≤ shortList.prod := by native_decide

-- Raw screens for possible future choices of D. They do not prove divisibility.
def four : ℕ := base * 32 * 19 * 529 * 125
def six : ℕ := four * 27 * 49
example : checkPrimeCert four (3128/5) (through 709) 626 400 1 1000
    (four * (through 709).prod) = true := by native_decide
example : checkPrimeCert six 628 (through 701) 628 0 0 1
    (six * (through 701).prod) = false := by native_decide
example : checkPrimeCert six 628 (through 709) 628 0 0 1
    (six * (through 709).prod) = true := by native_decide

-- Floor certificates used in the two new round experiments.
example : checkRatLogCert 2 ((base * (2229 * 10^261) : ℕ) : ℚ)
    (62796/100) ⟨1255, 18, 23/25⟩ = true := by native_decide
example : checkRatLogCert 2 ((base * (2022 * 10^260) : ℕ) : ℚ)
    (3128/5) ⟨1251, 18, 1/5⟩ = true := by native_decide

end K20Review
