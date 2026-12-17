import LonelyRunner.Sieve.QuarticN2Kernel

namespace LonelyRunner.RoundFour

/-- x and y are the two lengths following z. C bounds the tail starting at y. -/
theorem twoStep {z x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 3*x ≤ 4*y) (htriple : z^2 ≤ 2*x*y) (hC : 4/3 ≤ C) :
    (102/125 + (153/250)*C)*z ≤ x + C*y := by
  have h1 : 153/250*z ≤ y := by
    by_contra! h
    have hsq := mul_self_lt_mul_self hy h
    nlinarith [mul_le_mul_of_nonneg_right hxy hy, sq_nonneg z]
  have h2 : 204/125*z ≤ x + 4/3*y := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (by linarith) h
    nlinarith [sq_nonneg (x - 4/3*y), sq_nonneg z]
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr h1)]

#print axioms twoStep
end LonelyRunner.RoundFour
