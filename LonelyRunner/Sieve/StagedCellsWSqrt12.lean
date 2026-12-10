module

public import Mathlib
public import LonelyRunner.Sieve.SqrtMetricW
public import LonelyRunner.Sieve.GenumCapsLow

@[expose] public section

/-!
# Pure-Kernel Stacked `Mix(.70, .50)` (`q(u) = 1 + (3/7)√u`) + `HKZ-3 (γ₃³ = 2)` Certificates (`k = 12`, `n = 11`)

Generated deterministically by `scripts/emit_wsqrt_low.py --n 11`.
Stacks sharp sqrt-metric Breakthrough #2 (`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`,
exact `t = √u` two-sided `λ < 0` `H_W` dual, `W_lo`/`u₀ = 1` `R++` split), Breakthrough #3
(`Hkz3Pooling` `γ₃³ = 2` DP `checkPoolHKZ3Nat`), and `Q_max = 10/7` `PddWaste` / `Dmax` Stage-2 closure.
Track `G` uses the 100% sound `mOut > 0` cap table `GenumCapsLow.genumCaps11_clean` (with exact `rfl` audits),
and Track `P` uses zero `GenumCaps` dependency.
All proofs are purely kernel-checked (`decide +kernel`), with zero `sorry`, zero `native_decide`,
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.StagedCellsWSqrt12

open scoped BigOperators Matrix
open LonelyRunner.Staged
open LonelyRunner.PddWaste
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCapsExtra
open LonelyRunner.SqrtMetricW
open LonelyRunner.GenumCapsLow

set_option exponentiation.threshold 8192

/-! ## §1  Exact Rational `M_11` Bound for `q_sqrt(u) = 1 + (3/7)√u` (`sup = (7/10)^11`) -/

def sharpMSqrt_11 : ℚ := (307 : ℚ) / 15526

theorem sharpMSqrt_11_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeightSqrt x) ^ 11 ≤ (sharpMSqrt_11 : ℝ) := by
  intro x hx0 hx1
  set t : ℝ := Real.sqrt x
  have ht0 : 0 < t := Real.sqrt_pos.mpr hx0
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hx1
  have htsq : t ^ 2 = x := Real.sq_sqrt hx0.le
  have hq_pos : 0 < speedWeightSqrt x := by
    unfold speedWeightSqrt; positivity
  have ham : t ^ ((4 : ℝ) / (11 : ℝ)) * (1 : ℝ) ^ (((11 : ℝ) - 4) / (11 : ℝ)) ≤ ((4 : ℝ) / (11 : ℝ)) * t + (((11 : ℝ) - 4) / (11 : ℝ)) * 1 := by
    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num) ht0.le (by norm_num) (by norm_num : (4 : ℝ) / (11 : ℝ) + ((11 : ℝ) - 4) / (11 : ℝ) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at ham
  have hlin : ((4 : ℝ) / (11 : ℝ)) * t + ((11 : ℝ) - 4) / (11 : ℝ) ≤ (7 / 10 : ℝ) * speedWeightSqrt x := by
    unfold speedWeightSqrt; have hst : Real.sqrt x = t := rfl; rw [hst]; linarith
  have hstep : t ^ ((4 : ℝ) / (11 : ℝ)) ≤ (7 / 10 : ℝ) * speedWeightSqrt x := ham.trans hlin
  have hpow : (t ^ ((4 : ℝ) / (11 : ℝ))) ^ 11 ≤ ((7 / 10 : ℝ) * speedWeightSqrt x) ^ 11 := by
    exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hstep _
  have hlhs : (t ^ ((4 : ℝ) / (11 : ℝ))) ^ 11 = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, show ((4 : ℝ) / (11 : ℝ)) * ((11 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [htsq]
  rw [hlhs, mul_pow] at hpow
  have h1 : x ^ 2 / (speedWeightSqrt x) ^ 11 ≤ (7 / 10 : ℝ) ^ 11 := (div_le_iff₀ (pow_pos hq_pos 11)).mpr hpow
  have h2 : (7 / 10 : ℝ) ^ 11 ≤ (sharpMSqrt_11 : ℝ) := by unfold sharpMSqrt_11; norm_num
  exact h1.trans h2

def dmaxTabSqrt_11 : List ℕ := [1, 1, 2, 6, 48, 1200]

/-! ## §2  Two-Sided (`λ ≥ 0` and `λ < 0`) `t = √u` Exponential Grids -/

section Grids

def sqrtGrid_11_n115 : List SqrtGridPt := [
  ⟨41, 128, 37, 4000, 3129, 3125⟩,
  ⟨469, 1024, 147, 4000, 50257, 50000⟩,
  ⟨2179, 4096, 13, 200, 6307, 6250⟩,
  ⟨2367, 4096, 357, 4000, 50627, 50000⟩,
  ⟨39, 64, 437, 4000, 50769, 50000⟩,
  ⟨1295, 2048, 503, 4000, 25443, 25000⟩,
  ⟨2663, 4096, 279, 2000, 6373, 6250⟩,
  ⟨1361, 2048, 607, 4000, 51071, 50000⟩,
  ⟨2771, 4096, 649, 4000, 25573, 25000⟩,
  ⟨2813, 4096, 687, 4000, 25607, 25000⟩,
  ⟨1425, 2048, 361, 2000, 51277, 50000⟩,
  ⟨2883, 4096, 377, 2000, 25667, 25000⟩,
  ⟨2913, 4096, 49, 250, 12847, 12500⟩,
  ⟨2941, 4096, 203, 1000, 25719, 25000⟩,
  ⟨2967, 4096, 21, 100, 51489, 50000⟩,
  ⟨187, 256, 867, 4000, 51537, 50000⟩,
  ⟨377, 512, 893, 4000, 3224, 3125⟩,
  ⟨95, 128, 23, 100, 51633, 50000⟩,
  ⟨383, 512, 237, 1000, 51683, 50000⟩,
  ⟨193, 256, 61, 250, 25867, 25000⟩,
  ⟨3113, 4096, 503, 2000, 12947, 12500⟩,
  ⟨3139, 4096, 519, 2000, 25923, 25000⟩,
  ⟨1583, 2048, 67, 250, 12977, 12500⟩,
  ⟨3195, 4096, 1109, 4000, 2079, 2000⟩,
  ⟨3227, 4096, 36, 125, 52053, 50000⟩,
  ⟨1631, 2048, 1199, 4000, 52139, 50000⟩,
  ⟨1651, 2048, 251, 800, 52241, 50000⟩,
  ⟨837, 1024, 661, 2000, 52363, 50000⟩,
  ⟨3403, 4096, 281, 800, 10503, 10000⟩,
  ⟨3471, 4096, 1513, 4000, 26357, 25000⟩,
  ⟨1779, 2048, 1659, 4000, 52983, 50000⟩,
  ⟨3675, 4096, 117, 250, 53379, 50000⟩,
  ⟨59, 64, 207, 400, 43, 40⟩,
  ⟨3849, 4096, 2223, 4000, 27019, 25000⟩,
  ⟨1953, 2048, 587, 1000, 27137, 25000⟩,
  ⟨3953, 4096, 1227, 2000, 13619, 12500⟩,
  ⟨3993, 4096, 637, 1000, 10931, 10000⟩,
  ⟨2015, 2048, 659, 1000, 54823, 50000⟩,
  ⟨127, 128, 2719, 4000, 54983, 50000⟩,
  ⟨1, 1, 7, 10, 27569, 25000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n115 : checkBotGridOkSqrtNeg 11 23 20 75627 50000 2199 2000 sqrtGrid_11_n115 = true := by
  decide +kernel

def sqrtGrid_11_n130 : List SqrtGridPt := [
  ⟨619, 2048, 29, 4000, 10019, 10000⟩,
  ⟨1739, 4096, 109, 4000, 25179, 25000⟩,
  ⟨1999, 4096, 187, 4000, 50617, 50000⟩,
  ⟨1079, 2048, 251, 4000, 50829, 50000⟩,
  ⟨2267, 4096, 303, 4000, 51003, 50000⟩,
  ⟨2347, 4096, 173, 2000, 51147, 50000⟩,
  ⟨1205, 2048, 191, 2000, 12817, 12500⟩,
  ⟨2461, 4096, 207, 2000, 3211, 3125⟩,
  ⟨313, 512, 221, 2000, 5147, 5000⟩,
  ⟨1271, 2048, 117, 1000, 25779, 25000⟩,
  ⟨161, 256, 123, 1000, 51639, 50000⟩,
  ⟨2607, 4096, 103, 800, 51717, 50000⟩,
  ⟨2637, 4096, 269, 2000, 10359, 10000⟩,
  ⟨1333, 2048, 561, 4000, 25937, 25000⟩,
  ⟨1347, 2048, 583, 4000, 51949, 50000⟩,
  ⟨1361, 2048, 607, 4000, 5203, 5000⟩,
  ⟨2751, 4096, 79, 500, 13029, 12500⟩,
  ⟨1391, 2048, 659, 4000, 3263, 3125⟩,
  ⟨1407, 2048, 43, 250, 13077, 12500⟩,
  ⟨1425, 2048, 361, 2000, 6553, 6250⟩,
  ⟨1445, 2048, 761, 4000, 52559, 50000⟩,
  ⟨367, 512, 807, 4000, 52717, 50000⟩,
  ⟨2991, 4096, 433, 2000, 26461, 25000⟩,
  ⟨765, 1024, 943, 4000, 5319, 5000⟩,
  ⟨1575, 2048, 263, 1000, 53571, 50000⟩,
  ⟨807, 1024, 1153, 4000, 53927, 50000⟩,
  ⟨3287, 4096, 617, 2000, 10843, 10000⟩,
  ⟨417, 512, 163, 500, 3404, 3125⟩,
  ⟨1689, 2048, 1367, 4000, 5469, 5000⟩,
  ⟨3417, 4096, 1427, 4000, 10981, 10000⟩,
  ⟨1727, 2048, 297, 800, 11023, 10000⟩,
  ⟨1745, 2048, 193, 500, 3458, 3125⟩,
  ⟨3527, 4096, 803, 2000, 27777, 25000⟩,
  ⟨3567, 4096, 67, 160, 27903, 25000⟩,
  ⟨903, 1024, 351, 800, 56099, 50000⟩,
  ⟨229, 256, 1851, 4000, 28227, 25000⟩,
  ⟨233, 256, 987, 2000, 56911, 50000⟩,
  ⟨953, 1024, 429, 800, 57553, 50000⟩,
  ⟨983, 1024, 1203, 2000, 58547, 50000⟩,
  ⟨1, 1, 7, 10, 751, 625⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n130 : checkBotGridOkSqrtNeg 11 13 10 309 200 58411 50000 sqrtGrid_11_n130 = true := by
  decide +kernel

def sqrtGrid_11_n150 : List SqrtGridPt := [
  ⟨295, 1024, 3, 500, 50121, 50000⟩,
  ⟨409, 1024, 43, 2000, 50437, 50000⟩,
  ⟨933, 2048, 9, 250, 10147, 10000⟩,
  ⟨2005, 4096, 189, 4000, 50967, 50000⟩,
  ⟨2099, 4096, 113, 2000, 25579, 25000⟩,
  ⟨2169, 4096, 8, 125, 25657, 25000⟩,
  ⟨139, 256, 141, 2000, 51449, 50000⟩,
  ⟨2269, 4096, 19, 250, 12891, 12500⟩,
  ⟨2307, 4096, 81, 1000, 51669, 50000⟩,
  ⟨585, 1024, 171, 2000, 51763, 50000⟩,
  ⟨1185, 2048, 359, 4000, 51853, 50000⟩,
  ⟨1199, 2048, 3, 32, 51937, 50000⟩,
  ⟨303, 512, 391, 4000, 52021, 50000⟩,
  ⟨1225, 2048, 407, 4000, 10421, 10000⟩,
  ⟨2475, 4096, 423, 4000, 5219, 5000⟩,
  ⟨2501, 4096, 11, 100, 1307, 1250⟩,
  ⟨2527, 4096, 229, 2000, 6547, 6250⟩,
  ⟨2555, 4096, 477, 4000, 13119, 12500⟩,
  ⟨2585, 4096, 499, 4000, 26297, 25000⟩,
  ⟨2619, 4096, 131, 1000, 52727, 50000⟩,
  ⟨2657, 4096, 277, 2000, 6611, 6250⟩,
  ⟨2703, 4096, 591, 4000, 26543, 25000⟩,
  ⟨2759, 4096, 319, 2000, 2667, 2500⟩,
  ⟨2831, 4096, 22, 125, 26849, 25000⟩,
  ⟨723, 1024, 763, 4000, 2701, 2500⟩,
  ⟨735, 1024, 811, 4000, 13571, 12500⟩,
  ⟨745, 1024, 427, 2000, 54521, 50000⟩,
  ⟨377, 512, 893, 4000, 54737, 50000⟩,
  ⟨3049, 4096, 931, 4000, 13737, 12500⟩,
  ⟨3081, 4096, 121, 500, 27577, 25000⟩,
  ⟨3113, 4096, 503, 2000, 55367, 50000⟩,
  ⟨1573, 2048, 1047, 4000, 27799, 25000⟩,
  ⟨1591, 2048, 273, 1000, 13963, 12500⟩,
  ⟨3223, 4096, 573, 2000, 56159, 50000⟩,
  ⟨3271, 4096, 303, 1000, 7067, 6250⟩,
  ⟨833, 1024, 649, 2000, 57031, 50000⟩,
  ⟨3413, 4096, 71, 200, 2887, 2500⟩,
  ⟨3531, 4096, 1613, 4000, 58881, 50000⟩,
  ⟨1863, 2048, 197, 400, 61051, 50000⟩,
  ⟨1, 1, 7, 10, 6641, 5000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n150 : checkBotGridOkSqrtNeg 11 3 2 78611 50000 12187 10000 sqrtGrid_11_n150 = true := by
  decide +kernel

def sqrtGrid_11_n170 : List SqrtGridPt := [
  ⟨571, 2048, 21, 4000, 50139, 50000⟩,
  ⟨785, 2048, 37, 2000, 50493, 50000⟩,
  ⟨1783, 4096, 121, 4000, 50809, 50000⟩,
  ⟨1911, 4096, 157, 4000, 12763, 12500⟩,
  ⟨1997, 4096, 93, 2000, 51249, 50000⟩,
  ⟨515, 1024, 21, 400, 12853, 12500⟩,
  ⟨1055, 2048, 23, 400, 51549, 50000⟩,
  ⟨2151, 4096, 31, 500, 6459, 6250⟩,
  ⟨1093, 2048, 33, 500, 25891, 25000⟩,
  ⟨2217, 4096, 139, 2000, 25939, 25000⟩,
  ⟨561, 1024, 291, 4000, 51967, 50000⟩,
  ⟨2269, 4096, 19, 250, 52057, 50000⟩,
  ⟨2293, 4096, 79, 1000, 2607, 2500⟩,
  ⟨579, 1024, 329, 4000, 5223, 5000⟩,
  ⟨585, 1024, 171, 2000, 654, 625⟩,
  ⟨591, 1024, 71, 800, 5241, 5000⟩,
  ⟨597, 1024, 369, 4000, 13127, 12500⟩,
  ⟨1207, 2048, 77, 800, 52619, 50000⟩,
  ⟨1221, 2048, 201, 2000, 26369, 25000⟩,
  ⟨2473, 4096, 211, 2000, 26439, 25000⟩,
  ⟨2509, 4096, 223, 2000, 53047, 50000⟩,
  ⟨319, 512, 19, 160, 53251, 50000⟩,
  ⟨2605, 4096, 257, 2000, 6691, 6250⟩,
  ⟨2669, 4096, 563, 4000, 53877, 50000⟩,
  ⟨2717, 4096, 603, 4000, 54163, 50000⟩,
  ⟨2757, 4096, 637, 4000, 6801, 6250⟩,
  ⟨2791, 4096, 667, 4000, 437, 400⟩,
  ⟨1411, 2048, 139, 800, 54829, 50000⟩,
  ⟨2851, 4096, 723, 4000, 55033, 50000⟩,
  ⟨45, 64, 751, 4000, 55237, 50000⟩,
  ⟨1455, 2048, 781, 4000, 27729, 25000⟩,
  ⟨1471, 2048, 407, 2000, 55701, 50000⟩,
  ⟨2977, 4096, 851, 4000, 2239, 2000⟩,
  ⟨1509, 2048, 28, 125, 5631, 5000⟩,
  ⟨767, 1024, 953, 4000, 28369, 25000⟩,
  ⟨783, 1024, 1029, 4000, 3582, 3125⟩,
  ⟨805, 1024, 571, 2000, 29089, 25000⟩,
  ⟨839, 1024, 667, 2000, 59679, 50000⟩,
  ⟨3599, 4096, 433, 1000, 12583, 10000⟩,
  ⟨1, 1, 7, 10, 72491, 50000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n170 : checkBotGridOkSqrtNeg 11 17 10 79533 50000 12509 10000 sqrtGrid_11_n170 = true := by
  decide +kernel

def sqrtGrid_11_n195 : List SqrtGridPt := [
  ⟨555, 2048, 19, 4000, 25079, 25000⟩,
  ⟨1515, 4096, 2, 125, 50537, 50000⟩,
  ⟨1713, 4096, 103, 4000, 50867, 50000⟩,
  ⟨229, 512, 67, 2000, 51131, 50000⟩,
  ⟨239, 512, 79, 2000, 6417, 6250⟩,
  ⟨1971, 4096, 177, 4000, 51499, 50000⟩,
  ⟨2017, 4096, 97, 2000, 10329, 10000⟩,
  ⟨2055, 4096, 13, 250, 25883, 25000⟩,
  ⟨2087, 4096, 221, 4000, 51879, 50000⟩,
  ⟨2115, 4096, 29, 500, 25987, 25000⟩,
  ⟨535, 1024, 243, 4000, 5207, 5000⟩,
  ⟨541, 1024, 127, 2000, 10433, 10000⟩,
  ⟨2187, 4096, 33, 500, 52253, 50000⟩,
  ⟨2209, 4096, 137, 2000, 2617, 2500⟩,
  ⟨1115, 2048, 71, 1000, 52427, 50000⟩,
  ⟨563, 1024, 59, 800, 13131, 12500⟩,
  ⟨2275, 4096, 307, 4000, 52629, 50000⟩,
  ⟨2299, 4096, 2, 25, 52743, 50000⟩,
  ⟨1163, 2048, 167, 2000, 52867, 50000⟩,
  ⟨589, 1024, 351, 4000, 53017, 50000⟩,
  ⟨2391, 4096, 371, 4000, 26597, 25000⟩,
  ⟨19, 32, 99, 1000, 53417, 50000⟩,
  ⟨621, 1024, 429, 4000, 3357, 3125⟩,
  ⟨1267, 2048, 463, 4000, 27009, 25000⟩,
  ⟨1287, 2048, 491, 4000, 54271, 50000⟩,
  ⟨163, 256, 129, 1000, 27249, 25000⟩,
  ⟨1319, 2048, 539, 4000, 13677, 12500⟩,
  ⟨1333, 2048, 561, 4000, 54909, 50000⟩,
  ⟨2693, 4096, 583, 4000, 55111, 50000⟩,
  ⟨85, 128, 121, 800, 27657, 25000⟩,
  ⟨687, 1024, 629, 4000, 3471, 3125⟩,
  ⟨1389, 2048, 131, 800, 27889, 25000⟩,
  ⟨703, 1024, 343, 2000, 56067, 50000⟩,
  ⟨713, 1024, 181, 1000, 7053, 6250⟩,
  ⟨1451, 2048, 773, 4000, 56887, 50000⟩,
  ⟨371, 512, 841, 4000, 57537, 50000⟩,
  ⟨1531, 2048, 473, 2000, 29277, 25000⟩,
  ⟨3213, 4096, 1133, 4000, 60411, 50000⟩,
  ⟨1751, 2048, 391, 1000, 64919, 50000⟩,
  ⟨1, 1, 7, 10, 39899, 25000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n195 : checkBotGridOkSqrtNeg 11 39 20 80367 50000 63949 50000 sqrtGrid_11_n195 = true := by
  decide +kernel

def sqrtGrid_11_n225 : List SqrtGridPt := [
  ⟨541, 2048, 17, 4000, 12543, 12500⟩,
  ⟨367, 1024, 57, 4000, 50581, 50000⟩,
  ⟨1655, 4096, 9, 400, 1273, 1250⟩,
  ⟨883, 2048, 29, 1000, 51189, 50000⟩,
  ⟨1841, 4096, 17, 500, 51397, 50000⟩,
  ⟨237, 512, 153, 4000, 2063, 2000⟩,
  ⟨1939, 4096, 83, 2000, 51711, 50000⟩,
  ⟨987, 2048, 89, 2000, 51837, 50000⟩,
  ⟨501, 1024, 189, 4000, 3247, 3125⟩,
  ⟨1015, 2048, 199, 4000, 26029, 25000⟩,
  ⟨1027, 2048, 13, 250, 52153, 50000⟩,
  ⟨519, 1024, 27, 500, 26119, 25000⟩,
  ⟨2097, 4096, 9, 160, 52333, 50000⟩,
  ⟨1059, 2048, 117, 2000, 52429, 50000⟩,
  ⟨2139, 4096, 243, 4000, 13131, 12500⟩,
  ⟨135, 256, 63, 1000, 2631, 2500⟩,
  ⟨1091, 2048, 131, 2000, 52727, 50000⟩,
  ⟨2205, 4096, 17, 250, 26417, 25000⟩,
  ⟨1115, 2048, 71, 1000, 52963, 50000⟩,
  ⟨1129, 2048, 149, 2000, 53113, 50000⟩,
  ⟨1145, 2048, 63, 800, 53297, 50000⟩,
  ⟨1165, 2048, 21, 250, 13381, 12500⟩,
  ⟨2379, 4096, 91, 1000, 53829, 50000⟩,
  ⟨1211, 2048, 39, 400, 54113, 50000⟩,
  ⟨2457, 4096, 411, 4000, 6793, 6250⟩,
  ⟨1243, 2048, 43, 400, 27277, 25000⟩,
  ⟨157, 256, 14, 125, 54753, 50000⟩,
  ⟨1269, 2048, 93, 800, 27471, 25000⟩,
  ⟨1281, 2048, 241, 2000, 13783, 12500⟩,
  ⟨1293, 2048, 1, 8, 27667, 25000⟩,
  ⟨2613, 4096, 13, 100, 27779, 25000⟩,
  ⟨1321, 2048, 271, 2000, 55807, 50000⟩,
  ⟨1337, 2048, 567, 4000, 5609, 5000⟩,
  ⟨339, 512, 299, 2000, 14111, 12500⟩,
  ⟨2759, 4096, 319, 2000, 7113, 6250⟩,
  ⟨2821, 4096, 347, 2000, 57553, 50000⟩,
  ⟨2911, 4096, 391, 2000, 58589, 50000⟩,
  ⟨3057, 4096, 47, 200, 3781, 3125⟩,
  ⟨3339, 4096, 1309, 4000, 16299, 12500⟩,
  ⟨1, 1, 7, 10, 17641, 10000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n225 : checkBotGridOkSqrtNeg 11 9 4 40553 25000 16289 12500 sqrtGrid_11_n225 = true := by
  decide +kernel

def sqrtGrid_11_n265 : List SqrtGridPt := [
  ⟨33, 128, 3, 800, 50183, 50000⟩,
  ⟨1423, 4096, 1, 80, 12653, 12500⟩,
  ⟨25, 64, 79, 4000, 50971, 50000⟩,
  ⟨213, 512, 101, 4000, 10249, 10000⟩,
  ⟨887, 2048, 59, 2000, 25729, 25000⟩,
  ⟨913, 2048, 33, 1000, 25817, 25000⟩,
  ⟨933, 2048, 9, 250, 10357, 10000⟩,
  ⟨475, 1024, 77, 2000, 51911, 50000⟩,
  ⟨241, 512, 163, 4000, 2081, 2000⟩,
  ⟨1953, 4096, 171, 4000, 52127, 50000⟩,
  ⟨1975, 4096, 179, 4000, 13057, 12500⟩,
  ⟨499, 1024, 93, 2000, 52317, 50000⟩,
  ⟨63, 128, 193, 4000, 52407, 50000⟩,
  ⟨2035, 4096, 1, 20, 3281, 3125⟩,
  ⟨1027, 2048, 13, 250, 52599, 50000⟩,
  ⟨1037, 2048, 27, 500, 52701, 50000⟩,
  ⟨2095, 4096, 7, 125, 13201, 12500⟩,
  ⟨2117, 4096, 233, 4000, 1323, 1250⟩,
  ⟨2141, 4096, 243, 4000, 53049, 50000⟩,
  ⟨2167, 4096, 51, 800, 13301, 12500⟩,
  ⟨1099, 2048, 269, 4000, 26693, 25000⟩,
  ⟨2235, 4096, 287, 4000, 53621, 50000⟩,
  ⟨1141, 2048, 311, 4000, 10787, 10000⟩,
  ⟨2319, 4096, 33, 400, 27093, 25000⟩,
  ⟨2349, 4096, 347, 4000, 5441, 5000⟩,
  ⟨297, 512, 181, 2000, 5461, 5000⟩,
  ⟨75, 128, 47, 500, 13699, 12500⟩,
  ⟨2423, 4096, 39, 400, 6873, 6250⟩,
  ⟨1223, 2048, 81, 800, 11037, 10000⟩,
  ⟨1235, 2048, 21, 200, 55387, 50000⟩,
  ⟨2495, 4096, 109, 1000, 55603, 50000⟩,
  ⟨1261, 2048, 227, 2000, 6981, 6250⟩,
  ⟨2553, 4096, 119, 1000, 14037, 12500⟩,
  ⟨2591, 4096, 503, 4000, 28259, 25000⟩,
  ⟨1319, 2048, 539, 4000, 7127, 6250⟩,
  ⟨1351, 2048, 59, 400, 57729, 50000⟩,
  ⟨699, 1024, 671, 4000, 736, 625⟩,
  ⟨369, 512, 103, 500, 15279, 12500⟩,
  ⟨3271, 4096, 303, 1000, 2687, 2000⟩,
  ⟨1, 1, 7, 10, 9891, 5000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n265 : checkBotGridOkSqrtNeg 11 53 20 16367 10000 33159 25000 sqrtGrid_11_n265 = true := by
  decide +kernel

def sqrtGrid_11_n320 : List SqrtGridPt := [
  ⟨1031, 4096, 7, 2000, 50203, 50000⟩,
  ⟨1381, 4096, 9, 800, 25329, 25000⟩,
  ⟨1549, 4096, 7, 400, 12757, 12500⟩,
  ⟨103, 256, 89, 4000, 5131, 5000⟩,
  ⟨857, 2048, 103, 4000, 644, 625⟩,
  ⟨881, 2048, 23, 800, 517, 500⟩,
  ⟨225, 512, 1, 32, 1037, 1000⟩,
  ⟨1831, 4096, 67, 2000, 25993, 25000⟩,
  ⟨929, 2048, 141, 4000, 13023, 12500⟩,
  ⟨1881, 4096, 37, 1000, 26099, 25000⟩,
  ⟨951, 2048, 31, 800, 10461, 10000⟩,
  ⟨961, 2048, 161, 4000, 13099, 12500⟩,
  ⟨1941, 4096, 167, 4000, 52487, 50000⟩,
  ⟨1959, 4096, 173, 4000, 52579, 50000⟩,
  ⟨1977, 4096, 179, 4000, 52671, 50000⟩,
  ⟨1995, 4096, 93, 2000, 26389, 25000⟩,
  ⟨1007, 2048, 193, 4000, 26443, 25000⟩,
  ⟨2035, 4096, 1, 20, 26497, 25000⟩,
  ⟨2057, 4096, 209, 4000, 13283, 12500⟩,
  ⟨1041, 2048, 219, 4000, 53287, 50000⟩,
  ⟨33, 64, 231, 4000, 53473, 50000⟩,
  ⟨2147, 4096, 123, 2000, 53707, 50000⟩,
  ⟨547, 1024, 53, 800, 10801, 10000⟩,
  ⟨2221, 4096, 7, 100, 54241, 50000⟩,
  ⟨281, 512, 293, 4000, 27223, 25000⟩,
  ⟨71, 128, 61, 800, 54637, 50000⟩,
  ⟨1147, 2048, 317, 4000, 13707, 12500⟩,
  ⟨579, 1024, 329, 4000, 55019, 50000⟩,
  ⟨1169, 2048, 341, 4000, 13803, 12500⟩,
  ⟨2361, 4096, 177, 2000, 55421, 50000⟩,
  ⟨2385, 4096, 367, 4000, 55631, 50000⟩,
  ⟨1205, 2048, 191, 2000, 27937, 25000⟩,
  ⟨2439, 4096, 1, 10, 56167, 50000⟩,
  ⟨2475, 4096, 423, 4000, 3534, 3125⟩,
  ⟨2521, 4096, 227, 2000, 3566, 3125⟩,
  ⟨323, 512, 249, 2000, 57791, 50000⟩,
  ⟨669, 1024, 569, 4000, 14749, 12500⟩,
  ⟨2833, 4096, 353, 2000, 30697, 25000⟩,
  ⟨3161, 4096, 533, 2000, 68169, 50000⟩,
  ⟨1, 1, 7, 10, 112869, 50000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n320 : checkBotGridOkSqrtNeg 11 16 5 20641 12500 67453 50000 sqrtGrid_11_n320 = true := by
  decide +kernel

def sqrtGrid_11_n400 : List SqrtGridPt := [
  ⟨1005, 4096, 13, 4000, 2009, 2000⟩,
  ⟨335, 1024, 1, 100, 50697, 50000⟩,
  ⟨749, 2048, 61, 4000, 12767, 12500⟩,
  ⟨1591, 4096, 39, 2000, 5137, 5000⟩,
  ⟨827, 2048, 9, 400, 3224, 3125⟩,
  ⟨1699, 4096, 1, 40, 51763, 50000⟩,
  ⟨1735, 4096, 27, 1000, 25953, 25000⟩,
  ⟨1763, 4096, 23, 800, 52033, 50000⟩,
  ⟨1787, 4096, 61, 2000, 52159, 50000⟩,
  ⟨905, 2048, 4, 125, 13067, 12500⟩,
  ⟨915, 2048, 133, 4000, 26179, 25000⟩,
  ⟨231, 512, 69, 2000, 52449, 50000⟩,
  ⟨1865, 4096, 143, 4000, 2627, 2500⟩,
  ⟨941, 2048, 37, 1000, 52631, 50000⟩,
  ⟨949, 2048, 153, 4000, 26361, 25000⟩,
  ⟨1915, 4096, 159, 4000, 3302, 3125⟩,
  ⟨967, 2048, 33, 800, 26471, 25000⟩,
  ⟨1953, 4096, 171, 4000, 13263, 12500⟩,
  ⟨987, 2048, 89, 2000, 53181, 50000⟩,
  ⟨1997, 4096, 93, 2000, 53329, 50000⟩,
  ⟨2023, 4096, 49, 1000, 26757, 25000⟩,
  ⟨2055, 4096, 13, 250, 53737, 50000⟩,
  ⟨523, 1024, 223, 4000, 54017, 50000⟩,
  ⟨2123, 4096, 59, 1000, 54261, 50000⟩,
  ⟨2149, 4096, 247, 4000, 13617, 12500⟩,
  ⟨543, 1024, 257, 4000, 54657, 50000⟩,
  ⟨2193, 4096, 267, 4000, 54847, 50000⟩,
  ⟨1107, 2048, 277, 4000, 27519, 25000⟩,
  ⟨2235, 4096, 287, 4000, 55229, 50000⟩,
  ⟨141, 256, 297, 4000, 2771, 2500⟩,
  ⟨1139, 2048, 309, 4000, 55651, 50000⟩,
  ⟨9, 16, 161, 2000, 55903, 50000⟩,
  ⟨2333, 4096, 169, 2000, 56213, 50000⟩,
  ⟨2369, 4096, 179, 2000, 14151, 12500⟩,
  ⟨1207, 2048, 77, 800, 57137, 50000⟩,
  ⟨2477, 4096, 53, 500, 28957, 25000⟩,
  ⟨2571, 4096, 489, 4000, 29617, 25000⟩,
  ⟨2735, 4096, 309, 2000, 30971, 25000⟩,
  ⟨3093, 4096, 491, 2000, 7027, 5000⟩,
  ⟨1, 1, 7, 10, 2639, 1000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n400 : checkBotGridOkSqrtNeg 11 4 1 8331 5000 68593 50000 sqrtGrid_11_n400 = true := by
  decide +kernel

def sqrtGrid_11_n550 : List SqrtGridPt := [
  ⟨61, 256, 11, 4000, 25117, 25000⟩,
  ⟨1291, 4096, 17, 2000, 50729, 50000⟩,
  ⟨1439, 4096, 13, 1000, 639, 625⟩,
  ⟨1525, 4096, 33, 2000, 25713, 25000⟩,
  ⟨99, 256, 19, 1000, 25823, 25000⟩,
  ⟨813, 2048, 21, 1000, 25911, 25000⟩,
  ⟨1659, 4096, 91, 4000, 51977, 50000⟩,
  ⟨843, 2048, 97, 4000, 5211, 5000⟩,
  ⟨1709, 4096, 51, 2000, 52221, 50000⟩,
  ⟨1729, 4096, 107, 4000, 13083, 12500⟩,
  ⟨1747, 4096, 111, 4000, 26211, 25000⟩,
  ⟨1763, 4096, 23, 800, 52511, 50000⟩,
  ⟨1779, 4096, 3, 100, 52623, 50000⟩,
  ⟨449, 1024, 31, 1000, 52713, 50000⟩,
  ⟨453, 1024, 4, 125, 52803, 50000⟩,
  ⟨457, 1024, 133, 4000, 13229, 12500⟩,
  ⟨1845, 4096, 69, 2000, 13257, 12500⟩,
  ⟨233, 512, 143, 4000, 26571, 25000⟩,
  ⟨1883, 4096, 149, 4000, 26639, 25000⟩,
  ⟨1905, 4096, 39, 1000, 53437, 50000⟩,
  ⟨1931, 4096, 41, 1000, 53619, 50000⟩,
  ⟨981, 2048, 87, 2000, 6731, 6250⟩,
  ⟨1993, 4096, 37, 800, 54101, 50000⟩,
  ⟨2019, 4096, 97, 2000, 54309, 50000⟩,
  ⟨255, 512, 101, 2000, 10899, 10000⟩,
  ⟨515, 1024, 21, 400, 54681, 50000⟩,
  ⟨2079, 4096, 109, 2000, 13717, 12500⟩,
  ⟨2099, 4096, 113, 2000, 11011, 10000⟩,
  ⟨1059, 2048, 117, 2000, 55243, 50000⟩,
  ⟨1069, 2048, 121, 2000, 6929, 6250⟩,
  ⟨2159, 4096, 251, 4000, 11129, 10000⟩,
  ⟨1091, 2048, 131, 2000, 27953, 25000⟩,
  ⟨1105, 2048, 11, 160, 56217, 50000⟩,
  ⟨561, 1024, 291, 4000, 56601, 50000⟩,
  ⟨1143, 2048, 313, 4000, 11427, 10000⟩,
  ⟨1173, 2048, 69, 800, 57919, 50000⟩,
  ⟨609, 1024, 199, 2000, 29621, 25000⟩,
  ⟨81, 128, 63, 500, 3099, 2500⟩,
  ⟨2935, 4096, 403, 2000, 35247, 25000⟩,
  ⟨1, 1, 7, 10, 164901, 50000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n550 : checkBotGridOkSqrtNeg 11 11 2 3369 2000 69961 50000 sqrtGrid_11_n550 = true := by
  decide +kernel

def sqrtGrid_11_n800 : List SqrtGridPt := [
  ⟨947, 4096, 1, 400, 2513, 2500⟩,
  ⟨623, 2048, 3, 400, 10157, 10000⟩,
  ⟨1385, 4096, 9, 800, 51183, 50000⟩,
  ⟨1465, 4096, 7, 500, 51477, 50000⟩,
  ⟨1519, 4096, 13, 800, 25859, 25000⟩,
  ⟨1559, 4096, 9, 500, 25953, 25000⟩,
  ⟨1591, 4096, 39, 2000, 52069, 50000⟩,
  ⟨1617, 4096, 83, 4000, 13051, 12500⟩,
  ⟨1639, 4096, 87, 4000, 52313, 50000⟩,
  ⟨829, 2048, 91, 4000, 26211, 25000⟩,
  ⟨1675, 4096, 19, 800, 52531, 50000⟩,
  ⟨423, 1024, 49, 2000, 52613, 50000⟩,
  ⟨853, 2048, 51, 2000, 26361, 25000⟩,
  ⟨861, 2048, 21, 800, 10561, 10000⟩,
  ⟨217, 512, 109, 4000, 10583, 10000⟩,
  ⟨219, 512, 113, 4000, 2121, 2000⟩,
  ⟨1769, 4096, 117, 4000, 10627, 10000⟩,
  ⟨893, 2048, 121, 4000, 26623, 25000⟩,
  ⟨451, 1024, 63, 2000, 6673, 6250⟩,
  ⟨1825, 4096, 33, 1000, 53551, 50000⟩,
  ⟨925, 2048, 139, 4000, 26873, 25000⟩,
  ⟨235, 512, 37, 1000, 26999, 25000⟩,
  ⟨953, 2048, 39, 1000, 54223, 50000⟩,
  ⟨241, 512, 163, 4000, 54421, 50000⟩,
  ⟨487, 1024, 169, 4000, 54591, 50000⟩,
  ⟨1965, 4096, 7, 160, 27381, 25000⟩,
  ⟨991, 2048, 181, 4000, 54933, 50000⟩,
  ⟨1999, 4096, 187, 4000, 3444, 3125⟩,
  ⟨63, 128, 193, 4000, 13819, 12500⟩,
  ⟨2033, 4096, 1, 20, 27739, 25000⟩,
  ⟨1027, 2048, 13, 250, 55709, 50000⟩,
  ⟨2077, 4096, 217, 4000, 5597, 5000⟩,
  ⟨263, 512, 57, 1000, 56291, 50000⟩,
  ⟨2137, 4096, 121, 2000, 56703, 50000⟩,
  ⟨2181, 4096, 261, 4000, 11453, 10000⟩,
  ⟨2241, 4096, 29, 400, 11627, 10000⟩,
  ⟨73, 128, 17, 200, 29833, 25000⟩,
  ⟨2509, 4096, 223, 2000, 63047, 50000⟩,
  ⟨2919, 4096, 79, 400, 4712, 3125⟩,
  ⟨1, 1, 7, 10, 107177, 25000⟩
]

set_option maxHeartbeats 800000 in
theorem sqrtGridOk_11_n800 : checkBotGridOkSqrtNeg 11 8 1 42571 25000 713 500 sqrtGrid_11_n800 = true := by
  decide +kernel

end Grids

/-! ## §2b  Kernel-Verified `RppAllOKWSqrtQ` Shift Slices (`16 slices`, `M = 512`, `Q = 256`, `ρ_min = 2`) -/

section RppSqrtSlices

def rppWSqrt_11_s0_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c0_pass :
    ∀ e ∈ rppWSqrt_11_s0_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 726), (11, 2, 1, 411)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c1_pass :
    ∀ e ∈ rppWSqrt_11_s0_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 731), (11, 3, 1, 731), (11, 3, 2, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c2_pass :
    ∀ e ∈ rppWSqrt_11_s0_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 695), (11, 4, 1, 695), (11, 4, 2, 695), (11, 4, 3, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c3_pass :
    ∀ e ∈ rppWSqrt_11_s0_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 630), (11, 5, 1, 630), (11, 5, 2, 630), (11, 5, 3, 630), (11, 5, 4, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c4_pass :
    ∀ e ∈ rppWSqrt_11_s0_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 543), (11, 6, 1, 543), (11, 6, 2, 543), (11, 6, 3, 543), (11, 6, 4, 543), (11, 6, 5, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c5_pass :
    ∀ e ∈ rppWSqrt_11_s0_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 441), (11, 7, 1, 441), (11, 7, 2, 441), (11, 7, 3, 441), (11, 7, 4, 441), (11, 7, 5, 441),
   (11, 7, 6, 287)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c6_pass :
    ∀ e ∈ rppWSqrt_11_s0_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 332), (11, 8, 1, 332), (11, 8, 2, 332), (11, 8, 3, 332), (11, 8, 4, 332), (11, 8, 5, 332),
   (11, 8, 6, 284), (11, 8, 7, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c7_pass :
    ∀ e ∈ rppWSqrt_11_s0_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 174), (11, 9, 5, 164),
   (11, 9, 6, 149), (11, 9, 7, 125), (11, 9, 8, 76)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s0_c8_pass :
    ∀ e ∈ rppWSqrt_11_s0_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 10 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s0_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s0_c0, rppWSqrt_11_s0_c1, rppWSqrt_11_s0_c2, rppWSqrt_11_s0_c3, rppWSqrt_11_s0_c4, rppWSqrt_11_s0_c5, rppWSqrt_11_s0_c6, rppWSqrt_11_s0_c7, rppWSqrt_11_s0_c8].flatten

theorem rppWSqrt_11_s0_pass :
    ∀ e ∈ rppWSqrt_11_s0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 10) ((11 : ℚ) / 10) := by
  intro e he
  simp only [rppWSqrt_11_s0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s0_c0_pass e hel
  · exact rppWSqrt_11_s0_c1_pass e hel
  · exact rppWSqrt_11_s0_c2_pass e hel
  · exact rppWSqrt_11_s0_c3_pass e hel
  · exact rppWSqrt_11_s0_c4_pass e hel
  · exact rppWSqrt_11_s0_c5_pass e hel
  · exact rppWSqrt_11_s0_c6_pass e hel
  · exact rppWSqrt_11_s0_c7_pass e hel
  · exact rppWSqrt_11_s0_c8_pass e hel

def rppWSqrt_11_s1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c0_pass :
    ∀ e ∈ rppWSqrt_11_s1_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 724), (11, 2, 1, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c1_pass :
    ∀ e ∈ rppWSqrt_11_s1_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 729), (11, 3, 1, 729), (11, 3, 2, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c2_pass :
    ∀ e ∈ rppWSqrt_11_s1_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 694), (11, 4, 1, 694), (11, 4, 2, 694), (11, 4, 3, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c3_pass :
    ∀ e ∈ rppWSqrt_11_s1_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 628), (11, 5, 1, 628), (11, 5, 2, 628), (11, 5, 3, 628), (11, 5, 4, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c4_pass :
    ∀ e ∈ rppWSqrt_11_s1_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 541), (11, 6, 1, 541), (11, 6, 2, 541), (11, 6, 3, 541), (11, 6, 4, 541), (11, 6, 5, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c5_pass :
    ∀ e ∈ rppWSqrt_11_s1_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 440), (11, 7, 1, 440), (11, 7, 2, 440), (11, 7, 3, 440), (11, 7, 4, 440), (11, 7, 5, 440),
   (11, 7, 6, 285)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c6_pass :
    ∀ e ∈ rppWSqrt_11_s1_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 331), (11, 8, 1, 331), (11, 8, 2, 331), (11, 8, 3, 331), (11, 8, 4, 331), (11, 8, 5, 331),
   (11, 8, 6, 282), (11, 8, 7, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c7_pass :
    ∀ e ∈ rppWSqrt_11_s1_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 172), (11, 9, 5, 162),
   (11, 9, 6, 148), (11, 9, 7, 123), (11, 9, 8, 75)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s1_c8_pass :
    ∀ e ∈ rppWSqrt_11_s1_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 11 10 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s1_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((11 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s1_c0, rppWSqrt_11_s1_c1, rppWSqrt_11_s1_c2, rppWSqrt_11_s1_c3, rppWSqrt_11_s1_c4, rppWSqrt_11_s1_c5, rppWSqrt_11_s1_c6, rppWSqrt_11_s1_c7, rppWSqrt_11_s1_c8].flatten

theorem rppWSqrt_11_s1_pass :
    ∀ e ∈ rppWSqrt_11_s1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 10) ((5 : ℚ) / 4) := by
  intro e he
  simp only [rppWSqrt_11_s1, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s1_c0_pass e hel
  · exact rppWSqrt_11_s1_c1_pass e hel
  · exact rppWSqrt_11_s1_c2_pass e hel
  · exact rppWSqrt_11_s1_c3_pass e hel
  · exact rppWSqrt_11_s1_c4_pass e hel
  · exact rppWSqrt_11_s1_c5_pass e hel
  · exact rppWSqrt_11_s1_c6_pass e hel
  · exact rppWSqrt_11_s1_c7_pass e hel
  · exact rppWSqrt_11_s1_c8_pass e hel

def rppWSqrt_11_s2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c0_pass :
    ∀ e ∈ rppWSqrt_11_s2_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 724), (11, 2, 1, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c1_pass :
    ∀ e ∈ rppWSqrt_11_s2_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 728), (11, 3, 1, 728), (11, 3, 2, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c2_pass :
    ∀ e ∈ rppWSqrt_11_s2_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 693), (11, 4, 1, 693), (11, 4, 2, 693), (11, 4, 3, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c3_pass :
    ∀ e ∈ rppWSqrt_11_s2_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 627), (11, 5, 1, 627), (11, 5, 2, 627), (11, 5, 3, 627), (11, 5, 4, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c4_pass :
    ∀ e ∈ rppWSqrt_11_s2_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 540), (11, 6, 1, 540), (11, 6, 2, 540), (11, 6, 3, 540), (11, 6, 4, 540), (11, 6, 5, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c5_pass :
    ∀ e ∈ rppWSqrt_11_s2_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 439), (11, 7, 1, 439), (11, 7, 2, 439), (11, 7, 3, 439), (11, 7, 4, 439), (11, 7, 5, 439),
   (11, 7, 6, 284)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c6_pass :
    ∀ e ∈ rppWSqrt_11_s2_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 330), (11, 8, 1, 330), (11, 8, 2, 330), (11, 8, 3, 330), (11, 8, 4, 330), (11, 8, 5, 330),
   (11, 8, 6, 281), (11, 8, 7, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c7_pass :
    ∀ e ∈ rppWSqrt_11_s2_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 171), (11, 9, 5, 161),
   (11, 9, 6, 147), (11, 9, 7, 122), (11, 9, 8, 74)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s2_c8_pass :
    ∀ e ∈ rppWSqrt_11_s2_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s2_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s2_c0, rppWSqrt_11_s2_c1, rppWSqrt_11_s2_c2, rppWSqrt_11_s2_c3, rppWSqrt_11_s2_c4, rppWSqrt_11_s2_c5, rppWSqrt_11_s2_c6, rppWSqrt_11_s2_c7, rppWSqrt_11_s2_c8].flatten

theorem rppWSqrt_11_s2_pass :
    ∀ e ∈ rppWSqrt_11_s2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  intro e he
  simp only [rppWSqrt_11_s2, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s2_c0_pass e hel
  · exact rppWSqrt_11_s2_c1_pass e hel
  · exact rppWSqrt_11_s2_c2_pass e hel
  · exact rppWSqrt_11_s2_c3_pass e hel
  · exact rppWSqrt_11_s2_c4_pass e hel
  · exact rppWSqrt_11_s2_c5_pass e hel
  · exact rppWSqrt_11_s2_c6_pass e hel
  · exact rppWSqrt_11_s2_c7_pass e hel
  · exact rppWSqrt_11_s2_c8_pass e hel

def rppWSqrt_11_s3_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c0_pass :
    ∀ e ∈ rppWSqrt_11_s3_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 723), (11, 2, 1, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c1_pass :
    ∀ e ∈ rppWSqrt_11_s3_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 728), (11, 3, 1, 728), (11, 3, 2, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c2_pass :
    ∀ e ∈ rppWSqrt_11_s3_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 692), (11, 4, 1, 692), (11, 4, 2, 692), (11, 4, 3, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c3_pass :
    ∀ e ∈ rppWSqrt_11_s3_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 627), (11, 5, 1, 627), (11, 5, 2, 627), (11, 5, 3, 627), (11, 5, 4, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c4_pass :
    ∀ e ∈ rppWSqrt_11_s3_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 540), (11, 6, 1, 540), (11, 6, 2, 540), (11, 6, 3, 540), (11, 6, 4, 540), (11, 6, 5, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c5_pass :
    ∀ e ∈ rppWSqrt_11_s3_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 439), (11, 7, 1, 439), (11, 7, 2, 439), (11, 7, 3, 439), (11, 7, 4, 439), (11, 7, 5, 439),
   (11, 7, 6, 284)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c6_pass :
    ∀ e ∈ rppWSqrt_11_s3_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 329), (11, 8, 1, 329), (11, 8, 2, 329), (11, 8, 3, 329), (11, 8, 4, 329), (11, 8, 5, 329),
   (11, 8, 6, 281), (11, 8, 7, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c7_pass :
    ∀ e ∈ rppWSqrt_11_s3_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 171), (11, 9, 5, 161),
   (11, 9, 6, 146), (11, 9, 7, 122), (11, 9, 8, 73)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s3_c8_pass :
    ∀ e ∈ rppWSqrt_11_s3_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s3_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s3_c0, rppWSqrt_11_s3_c1, rppWSqrt_11_s3_c2, rppWSqrt_11_s3_c3, rppWSqrt_11_s3_c4, rppWSqrt_11_s3_c5, rppWSqrt_11_s3_c6, rppWSqrt_11_s3_c7, rppWSqrt_11_s3_c8].flatten

theorem rppWSqrt_11_s3_pass :
    ∀ e ∈ rppWSqrt_11_s3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  intro e he
  simp only [rppWSqrt_11_s3, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s3_c0_pass e hel
  · exact rppWSqrt_11_s3_c1_pass e hel
  · exact rppWSqrt_11_s3_c2_pass e hel
  · exact rppWSqrt_11_s3_c3_pass e hel
  · exact rppWSqrt_11_s3_c4_pass e hel
  · exact rppWSqrt_11_s3_c5_pass e hel
  · exact rppWSqrt_11_s3_c6_pass e hel
  · exact rppWSqrt_11_s3_c7_pass e hel
  · exact rppWSqrt_11_s3_c8_pass e hel

def rppWSqrt_11_s4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c0_pass :
    ∀ e ∈ rppWSqrt_11_s4_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 723), (11, 2, 1, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c1_pass :
    ∀ e ∈ rppWSqrt_11_s4_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 728), (11, 3, 1, 728), (11, 3, 2, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c2_pass :
    ∀ e ∈ rppWSqrt_11_s4_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 692), (11, 4, 1, 692), (11, 4, 2, 692), (11, 4, 3, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c3_pass :
    ∀ e ∈ rppWSqrt_11_s4_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 626), (11, 5, 1, 626), (11, 5, 2, 626), (11, 5, 3, 626), (11, 5, 4, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c4_pass :
    ∀ e ∈ rppWSqrt_11_s4_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 539), (11, 6, 1, 539), (11, 6, 2, 539), (11, 6, 3, 539), (11, 6, 4, 539), (11, 6, 5, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c5_pass :
    ∀ e ∈ rppWSqrt_11_s4_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 438), (11, 7, 1, 438), (11, 7, 2, 438), (11, 7, 3, 438), (11, 7, 4, 438), (11, 7, 5, 438),
   (11, 7, 6, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c6_pass :
    ∀ e ∈ rppWSqrt_11_s4_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 329), (11, 8, 1, 329), (11, 8, 2, 329), (11, 8, 3, 329), (11, 8, 4, 329), (11, 8, 5, 329),
   (11, 8, 6, 281), (11, 8, 7, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c7_pass :
    ∀ e ∈ rppWSqrt_11_s4_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 171), (11, 9, 5, 161),
   (11, 9, 6, 146), (11, 9, 7, 122), (11, 9, 8, 73)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s4_c8_pass :
    ∀ e ∈ rppWSqrt_11_s4_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s4_c0, rppWSqrt_11_s4_c1, rppWSqrt_11_s4_c2, rppWSqrt_11_s4_c3, rppWSqrt_11_s4_c4, rppWSqrt_11_s4_c5, rppWSqrt_11_s4_c6, rppWSqrt_11_s4_c7, rppWSqrt_11_s4_c8].flatten

theorem rppWSqrt_11_s4_pass :
    ∀ e ∈ rppWSqrt_11_s4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  intro e he
  simp only [rppWSqrt_11_s4, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s4_c0_pass e hel
  · exact rppWSqrt_11_s4_c1_pass e hel
  · exact rppWSqrt_11_s4_c2_pass e hel
  · exact rppWSqrt_11_s4_c3_pass e hel
  · exact rppWSqrt_11_s4_c4_pass e hel
  · exact rppWSqrt_11_s4_c5_pass e hel
  · exact rppWSqrt_11_s4_c6_pass e hel
  · exact rppWSqrt_11_s4_c7_pass e hel
  · exact rppWSqrt_11_s4_c8_pass e hel

def rppWSqrt_11_s5_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c0_pass :
    ∀ e ∈ rppWSqrt_11_s5_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 722), (11, 2, 1, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c1_pass :
    ∀ e ∈ rppWSqrt_11_s5_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 727), (11, 3, 1, 727), (11, 3, 2, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c2_pass :
    ∀ e ∈ rppWSqrt_11_s5_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 691), (11, 4, 1, 691), (11, 4, 2, 691), (11, 4, 3, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c3_pass :
    ∀ e ∈ rppWSqrt_11_s5_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 626), (11, 5, 1, 626), (11, 5, 2, 626), (11, 5, 3, 626), (11, 5, 4, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c4_pass :
    ∀ e ∈ rppWSqrt_11_s5_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 539), (11, 6, 1, 539), (11, 6, 2, 539), (11, 6, 3, 539), (11, 6, 4, 539), (11, 6, 5, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c5_pass :
    ∀ e ∈ rppWSqrt_11_s5_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 438), (11, 7, 1, 438), (11, 7, 2, 438), (11, 7, 3, 438), (11, 7, 4, 438), (11, 7, 5, 438),
   (11, 7, 6, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c6_pass :
    ∀ e ∈ rppWSqrt_11_s5_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 329), (11, 8, 1, 329), (11, 8, 2, 329), (11, 8, 3, 329), (11, 8, 4, 329), (11, 8, 5, 329),
   (11, 8, 6, 280), (11, 8, 7, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c7_pass :
    ∀ e ∈ rppWSqrt_11_s5_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 170), (11, 9, 5, 160),
   (11, 9, 6, 146), (11, 9, 7, 121), (11, 9, 8, 73)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s5_c8_pass :
    ∀ e ∈ rppWSqrt_11_s5_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s5_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def rppWSqrt_11_s5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s5_c0, rppWSqrt_11_s5_c1, rppWSqrt_11_s5_c2, rppWSqrt_11_s5_c3, rppWSqrt_11_s5_c4, rppWSqrt_11_s5_c5, rppWSqrt_11_s5_c6, rppWSqrt_11_s5_c7, rppWSqrt_11_s5_c8].flatten

theorem rppWSqrt_11_s5_pass :
    ∀ e ∈ rppWSqrt_11_s5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  intro e he
  simp only [rppWSqrt_11_s5, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s5_c0_pass e hel
  · exact rppWSqrt_11_s5_c1_pass e hel
  · exact rppWSqrt_11_s5_c2_pass e hel
  · exact rppWSqrt_11_s5_c3_pass e hel
  · exact rppWSqrt_11_s5_c4_pass e hel
  · exact rppWSqrt_11_s5_c5_pass e hel
  · exact rppWSqrt_11_s5_c6_pass e hel
  · exact rppWSqrt_11_s5_c7_pass e hel
  · exact rppWSqrt_11_s5_c8_pass e hel

def rppWSqrt_11_s6_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c0_pass :
    ∀ e ∈ rppWSqrt_11_s6_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 722), (11, 2, 1, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c1_pass :
    ∀ e ∈ rppWSqrt_11_s6_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 727), (11, 3, 1, 727), (11, 3, 2, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c2_pass :
    ∀ e ∈ rppWSqrt_11_s6_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 691), (11, 4, 1, 691), (11, 4, 2, 691), (11, 4, 3, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c3_pass :
    ∀ e ∈ rppWSqrt_11_s6_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 625), (11, 5, 1, 625), (11, 5, 2, 625), (11, 5, 3, 625), (11, 5, 4, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c4_pass :
    ∀ e ∈ rppWSqrt_11_s6_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 539), (11, 6, 1, 539), (11, 6, 2, 539), (11, 6, 3, 539), (11, 6, 4, 539), (11, 6, 5, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c5_pass :
    ∀ e ∈ rppWSqrt_11_s6_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 437), (11, 7, 1, 437), (11, 7, 2, 437), (11, 7, 3, 437), (11, 7, 4, 437), (11, 7, 5, 437),
   (11, 7, 6, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c6_pass :
    ∀ e ∈ rppWSqrt_11_s6_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 328), (11, 8, 1, 328), (11, 8, 2, 328), (11, 8, 3, 328), (11, 8, 4, 328), (11, 8, 5, 328),
   (11, 8, 6, 280), (11, 8, 7, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c7_pass :
    ∀ e ∈ rppWSqrt_11_s6_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 170), (11, 9, 5, 160),
   (11, 9, 6, 145), (11, 9, 7, 121), (11, 9, 8, 72)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s6_c8_pass :
    ∀ e ∈ rppWSqrt_11_s6_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s6_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s6_c0, rppWSqrt_11_s6_c1, rppWSqrt_11_s6_c2, rppWSqrt_11_s6_c3, rppWSqrt_11_s6_c4, rppWSqrt_11_s6_c5, rppWSqrt_11_s6_c6, rppWSqrt_11_s6_c7, rppWSqrt_11_s6_c8].flatten

theorem rppWSqrt_11_s6_pass :
    ∀ e ∈ rppWSqrt_11_s6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  intro e he
  simp only [rppWSqrt_11_s6, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s6_c0_pass e hel
  · exact rppWSqrt_11_s6_c1_pass e hel
  · exact rppWSqrt_11_s6_c2_pass e hel
  · exact rppWSqrt_11_s6_c3_pass e hel
  · exact rppWSqrt_11_s6_c4_pass e hel
  · exact rppWSqrt_11_s6_c5_pass e hel
  · exact rppWSqrt_11_s6_c6_pass e hel
  · exact rppWSqrt_11_s6_c7_pass e hel
  · exact rppWSqrt_11_s6_c8_pass e hel

def rppWSqrt_11_s7_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c0_pass :
    ∀ e ∈ rppWSqrt_11_s7_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 723), (11, 2, 1, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c1_pass :
    ∀ e ∈ rppWSqrt_11_s7_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 726), (11, 3, 1, 726), (11, 3, 2, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c2_pass :
    ∀ e ∈ rppWSqrt_11_s7_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 690), (11, 4, 1, 690), (11, 4, 2, 690), (11, 4, 3, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c3_pass :
    ∀ e ∈ rppWSqrt_11_s7_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 625), (11, 5, 1, 625), (11, 5, 2, 625), (11, 5, 3, 625), (11, 5, 4, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c4_pass :
    ∀ e ∈ rppWSqrt_11_s7_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 538), (11, 6, 1, 538), (11, 6, 2, 538), (11, 6, 3, 538), (11, 6, 4, 538), (11, 6, 5, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c5_pass :
    ∀ e ∈ rppWSqrt_11_s7_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 437), (11, 7, 1, 437), (11, 7, 2, 437), (11, 7, 3, 437), (11, 7, 4, 437), (11, 7, 5, 437),
   (11, 7, 6, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c6_pass :
    ∀ e ∈ rppWSqrt_11_s7_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 328), (11, 8, 1, 328), (11, 8, 2, 328), (11, 8, 3, 328), (11, 8, 4, 328), (11, 8, 5, 328),
   (11, 8, 6, 279), (11, 8, 7, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c7_pass :
    ∀ e ∈ rppWSqrt_11_s7_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 169), (11, 9, 5, 160),
   (11, 9, 6, 145), (11, 9, 7, 120), (11, 9, 8, 72)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s7_c8_pass :
    ∀ e ∈ rppWSqrt_11_s7_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s7_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s7_c0, rppWSqrt_11_s7_c1, rppWSqrt_11_s7_c2, rppWSqrt_11_s7_c3, rppWSqrt_11_s7_c4, rppWSqrt_11_s7_c5, rppWSqrt_11_s7_c6, rppWSqrt_11_s7_c7, rppWSqrt_11_s7_c8].flatten

theorem rppWSqrt_11_s7_pass :
    ∀ e ∈ rppWSqrt_11_s7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  intro e he
  simp only [rppWSqrt_11_s7, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s7_c0_pass e hel
  · exact rppWSqrt_11_s7_c1_pass e hel
  · exact rppWSqrt_11_s7_c2_pass e hel
  · exact rppWSqrt_11_s7_c3_pass e hel
  · exact rppWSqrt_11_s7_c4_pass e hel
  · exact rppWSqrt_11_s7_c5_pass e hel
  · exact rppWSqrt_11_s7_c6_pass e hel
  · exact rppWSqrt_11_s7_c7_pass e hel
  · exact rppWSqrt_11_s7_c8_pass e hel

def rppWSqrt_11_s8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c0_pass :
    ∀ e ∈ rppWSqrt_11_s8_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 725), (11, 2, 1, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c1_pass :
    ∀ e ∈ rppWSqrt_11_s8_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 726), (11, 3, 1, 726), (11, 3, 2, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c2_pass :
    ∀ e ∈ rppWSqrt_11_s8_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 690), (11, 4, 1, 690), (11, 4, 2, 690), (11, 4, 3, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c3_pass :
    ∀ e ∈ rppWSqrt_11_s8_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 624), (11, 5, 1, 624), (11, 5, 2, 624), (11, 5, 3, 624), (11, 5, 4, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c4_pass :
    ∀ e ∈ rppWSqrt_11_s8_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 538), (11, 6, 1, 538), (11, 6, 2, 538), (11, 6, 3, 538), (11, 6, 4, 538), (11, 6, 5, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c5_pass :
    ∀ e ∈ rppWSqrt_11_s8_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 437), (11, 7, 1, 437), (11, 7, 2, 437), (11, 7, 3, 437), (11, 7, 4, 437), (11, 7, 5, 437),
   (11, 7, 6, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c6_pass :
    ∀ e ∈ rppWSqrt_11_s8_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 328), (11, 8, 1, 328), (11, 8, 2, 328), (11, 8, 3, 328), (11, 8, 4, 328), (11, 8, 5, 328),
   (11, 8, 6, 279), (11, 8, 7, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c7_pass :
    ∀ e ∈ rppWSqrt_11_s8_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 169), (11, 9, 5, 159),
   (11, 9, 6, 144), (11, 9, 7, 120), (11, 9, 8, 72)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s8_c8_pass :
    ∀ e ∈ rppWSqrt_11_s8_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s8_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s8_c0, rppWSqrt_11_s8_c1, rppWSqrt_11_s8_c2, rppWSqrt_11_s8_c3, rppWSqrt_11_s8_c4, rppWSqrt_11_s8_c5, rppWSqrt_11_s8_c6, rppWSqrt_11_s8_c7, rppWSqrt_11_s8_c8].flatten

theorem rppWSqrt_11_s8_pass :
    ∀ e ∈ rppWSqrt_11_s8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  intro e he
  simp only [rppWSqrt_11_s8, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s8_c0_pass e hel
  · exact rppWSqrt_11_s8_c1_pass e hel
  · exact rppWSqrt_11_s8_c2_pass e hel
  · exact rppWSqrt_11_s8_c3_pass e hel
  · exact rppWSqrt_11_s8_c4_pass e hel
  · exact rppWSqrt_11_s8_c5_pass e hel
  · exact rppWSqrt_11_s8_c6_pass e hel
  · exact rppWSqrt_11_s8_c7_pass e hel
  · exact rppWSqrt_11_s8_c8_pass e hel

def rppWSqrt_11_s9_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c0_pass :
    ∀ e ∈ rppWSqrt_11_s9_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 727), (11, 2, 1, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c1_pass :
    ∀ e ∈ rppWSqrt_11_s9_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 726), (11, 3, 1, 726), (11, 3, 2, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c2_pass :
    ∀ e ∈ rppWSqrt_11_s9_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 690), (11, 4, 1, 690), (11, 4, 2, 690), (11, 4, 3, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c3_pass :
    ∀ e ∈ rppWSqrt_11_s9_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 624), (11, 5, 1, 624), (11, 5, 2, 624), (11, 5, 3, 624), (11, 5, 4, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c4_pass :
    ∀ e ∈ rppWSqrt_11_s9_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 537), (11, 6, 1, 537), (11, 6, 2, 537), (11, 6, 3, 537), (11, 6, 4, 537), (11, 6, 5, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c5_pass :
    ∀ e ∈ rppWSqrt_11_s9_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 436), (11, 7, 1, 436), (11, 7, 2, 436), (11, 7, 3, 436), (11, 7, 4, 436), (11, 7, 5, 436),
   (11, 7, 6, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c6_pass :
    ∀ e ∈ rppWSqrt_11_s9_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 327), (11, 8, 1, 327), (11, 8, 2, 327), (11, 8, 3, 327), (11, 8, 4, 327), (11, 8, 5, 327),
   (11, 8, 6, 279), (11, 8, 7, 180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c7_pass :
    ∀ e ∈ rppWSqrt_11_s9_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 169), (11, 9, 5, 159),
   (11, 9, 6, 144), (11, 9, 7, 120), (11, 9, 8, 71)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s9_c8_pass :
    ∀ e ∈ rppWSqrt_11_s9_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s9_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s9_c0, rppWSqrt_11_s9_c1, rppWSqrt_11_s9_c2, rppWSqrt_11_s9_c3, rppWSqrt_11_s9_c4, rppWSqrt_11_s9_c5, rppWSqrt_11_s9_c6, rppWSqrt_11_s9_c7, rppWSqrt_11_s9_c8].flatten

theorem rppWSqrt_11_s9_pass :
    ∀ e ∈ rppWSqrt_11_s9, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  intro e he
  simp only [rppWSqrt_11_s9, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s9_c0_pass e hel
  · exact rppWSqrt_11_s9_c1_pass e hel
  · exact rppWSqrt_11_s9_c2_pass e hel
  · exact rppWSqrt_11_s9_c3_pass e hel
  · exact rppWSqrt_11_s9_c4_pass e hel
  · exact rppWSqrt_11_s9_c5_pass e hel
  · exact rppWSqrt_11_s9_c6_pass e hel
  · exact rppWSqrt_11_s9_c7_pass e hel
  · exact rppWSqrt_11_s9_c8_pass e hel

def rppWSqrt_11_s10_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c0_pass :
    ∀ e ∈ rppWSqrt_11_s10_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 729), (11, 2, 1, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c1_pass :
    ∀ e ∈ rppWSqrt_11_s10_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 725), (11, 3, 1, 725), (11, 3, 2, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c2_pass :
    ∀ e ∈ rppWSqrt_11_s10_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 689), (11, 4, 1, 689), (11, 4, 2, 689), (11, 4, 3, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c3_pass :
    ∀ e ∈ rppWSqrt_11_s10_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 624), (11, 5, 1, 624), (11, 5, 2, 624), (11, 5, 3, 624), (11, 5, 4, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c4_pass :
    ∀ e ∈ rppWSqrt_11_s10_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 537), (11, 6, 1, 537), (11, 6, 2, 537), (11, 6, 3, 537), (11, 6, 4, 537), (11, 6, 5, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c5_pass :
    ∀ e ∈ rppWSqrt_11_s10_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 436), (11, 7, 1, 436), (11, 7, 2, 436), (11, 7, 3, 436), (11, 7, 4, 436), (11, 7, 5, 436),
   (11, 7, 6, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c6_pass :
    ∀ e ∈ rppWSqrt_11_s10_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 327), (11, 8, 1, 327), (11, 8, 2, 327), (11, 8, 3, 327), (11, 8, 4, 327), (11, 8, 5, 327),
   (11, 8, 6, 278), (11, 8, 7, 180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c7_pass :
    ∀ e ∈ rppWSqrt_11_s10_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 168), (11, 9, 5, 158),
   (11, 9, 6, 144), (11, 9, 7, 119), (11, 9, 8, 71)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s10_c8_pass :
    ∀ e ∈ rppWSqrt_11_s10_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s10_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def rppWSqrt_11_s10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s10_c0, rppWSqrt_11_s10_c1, rppWSqrt_11_s10_c2, rppWSqrt_11_s10_c3, rppWSqrt_11_s10_c4, rppWSqrt_11_s10_c5, rppWSqrt_11_s10_c6, rppWSqrt_11_s10_c7, rppWSqrt_11_s10_c8].flatten

theorem rppWSqrt_11_s10_pass :
    ∀ e ∈ rppWSqrt_11_s10, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  intro e he
  simp only [rppWSqrt_11_s10, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s10_c0_pass e hel
  · exact rppWSqrt_11_s10_c1_pass e hel
  · exact rppWSqrt_11_s10_c2_pass e hel
  · exact rppWSqrt_11_s10_c3_pass e hel
  · exact rppWSqrt_11_s10_c4_pass e hel
  · exact rppWSqrt_11_s10_c5_pass e hel
  · exact rppWSqrt_11_s10_c6_pass e hel
  · exact rppWSqrt_11_s10_c7_pass e hel
  · exact rppWSqrt_11_s10_c8_pass e hel

def rppWSqrt_11_s11_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c0_pass :
    ∀ e ∈ rppWSqrt_11_s11_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 731), (11, 2, 1, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c1_pass :
    ∀ e ∈ rppWSqrt_11_s11_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 725), (11, 3, 1, 725), (11, 3, 2, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c2_pass :
    ∀ e ∈ rppWSqrt_11_s11_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 689), (11, 4, 1, 689), (11, 4, 2, 689), (11, 4, 3, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c3_pass :
    ∀ e ∈ rppWSqrt_11_s11_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 623), (11, 5, 1, 623), (11, 5, 2, 623), (11, 5, 3, 623), (11, 5, 4, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c4_pass :
    ∀ e ∈ rppWSqrt_11_s11_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 537), (11, 6, 1, 537), (11, 6, 2, 537), (11, 6, 3, 537), (11, 6, 4, 537), (11, 6, 5, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c5_pass :
    ∀ e ∈ rppWSqrt_11_s11_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 435), (11, 7, 1, 435), (11, 7, 2, 435), (11, 7, 3, 435), (11, 7, 4, 435), (11, 7, 5, 435),
   (11, 7, 6, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c6_pass :
    ∀ e ∈ rppWSqrt_11_s11_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 326), (11, 8, 1, 326), (11, 8, 2, 326), (11, 8, 3, 326), (11, 8, 4, 326), (11, 8, 5, 326),
   (11, 8, 6, 278), (11, 8, 7, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c7_pass :
    ∀ e ∈ rppWSqrt_11_s11_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 175), (11, 9, 4, 168), (11, 9, 5, 158),
   (11, 9, 6, 143), (11, 9, 7, 119), (11, 9, 8, 70)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s11_c8_pass :
    ∀ e ∈ rppWSqrt_11_s11_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 7 4 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s11_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s11_c0, rppWSqrt_11_s11_c1, rppWSqrt_11_s11_c2, rppWSqrt_11_s11_c3, rppWSqrt_11_s11_c4, rppWSqrt_11_s11_c5, rppWSqrt_11_s11_c6, rppWSqrt_11_s11_c7, rppWSqrt_11_s11_c8].flatten

theorem rppWSqrt_11_s11_pass :
    ∀ e ∈ rppWSqrt_11_s11, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) ((9 : ℚ) / 5) := by
  intro e he
  simp only [rppWSqrt_11_s11, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s11_c0_pass e hel
  · exact rppWSqrt_11_s11_c1_pass e hel
  · exact rppWSqrt_11_s11_c2_pass e hel
  · exact rppWSqrt_11_s11_c3_pass e hel
  · exact rppWSqrt_11_s11_c4_pass e hel
  · exact rppWSqrt_11_s11_c5_pass e hel
  · exact rppWSqrt_11_s11_c6_pass e hel
  · exact rppWSqrt_11_s11_c7_pass e hel
  · exact rppWSqrt_11_s11_c8_pass e hel

def rppWSqrt_11_s12_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c0_pass :
    ∀ e ∈ rppWSqrt_11_s12_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 734), (11, 2, 1, 480)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c1_pass :
    ∀ e ∈ rppWSqrt_11_s12_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 724), (11, 3, 1, 724), (11, 3, 2, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c2_pass :
    ∀ e ∈ rppWSqrt_11_s12_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 688), (11, 4, 1, 688), (11, 4, 2, 688), (11, 4, 3, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c3_pass :
    ∀ e ∈ rppWSqrt_11_s12_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 622), (11, 5, 1, 622), (11, 5, 2, 622), (11, 5, 3, 622), (11, 5, 4, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c4_pass :
    ∀ e ∈ rppWSqrt_11_s12_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 536), (11, 6, 1, 536), (11, 6, 2, 536), (11, 6, 3, 536), (11, 6, 4, 536), (11, 6, 5, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c5_pass :
    ∀ e ∈ rppWSqrt_11_s12_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 434), (11, 7, 1, 434), (11, 7, 2, 434), (11, 7, 3, 434), (11, 7, 4, 434), (11, 7, 5, 434),
   (11, 7, 6, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c6_pass :
    ∀ e ∈ rppWSqrt_11_s12_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 325), (11, 8, 1, 325), (11, 8, 2, 325), (11, 8, 3, 325), (11, 8, 4, 325), (11, 8, 5, 325),
   (11, 8, 6, 277), (11, 8, 7, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c7_pass :
    ∀ e ∈ rppWSqrt_11_s12_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 174), (11, 9, 4, 167), (11, 9, 5, 157),
   (11, 9, 6, 142), (11, 9, 7, 118), (11, 9, 8, 69)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s12_c8_pass :
    ∀ e ∈ rppWSqrt_11_s12_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s12_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def rppWSqrt_11_s12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s12_c0, rppWSqrt_11_s12_c1, rppWSqrt_11_s12_c2, rppWSqrt_11_s12_c3, rppWSqrt_11_s12_c4, rppWSqrt_11_s12_c5, rppWSqrt_11_s12_c6, rppWSqrt_11_s12_c7, rppWSqrt_11_s12_c8].flatten

theorem rppWSqrt_11_s12_pass :
    ∀ e ∈ rppWSqrt_11_s12, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  intro e he
  simp only [rppWSqrt_11_s12, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s12_c0_pass e hel
  · exact rppWSqrt_11_s12_c1_pass e hel
  · exact rppWSqrt_11_s12_c2_pass e hel
  · exact rppWSqrt_11_s12_c3_pass e hel
  · exact rppWSqrt_11_s12_c4_pass e hel
  · exact rppWSqrt_11_s12_c5_pass e hel
  · exact rppWSqrt_11_s12_c6_pass e hel
  · exact rppWSqrt_11_s12_c7_pass e hel
  · exact rppWSqrt_11_s12_c8_pass e hel

def rppWSqrt_11_s13_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c0_pass :
    ∀ e ∈ rppWSqrt_11_s13_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 741), (11, 2, 1, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c1_pass :
    ∀ e ∈ rppWSqrt_11_s13_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 722), (11, 3, 1, 722), (11, 3, 2, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c2_pass :
    ∀ e ∈ rppWSqrt_11_s13_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 685), (11, 4, 1, 685), (11, 4, 2, 685), (11, 4, 3, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c3_pass :
    ∀ e ∈ rppWSqrt_11_s13_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 620), (11, 5, 1, 620), (11, 5, 2, 620), (11, 5, 3, 620), (11, 5, 4, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c4_pass :
    ∀ e ∈ rppWSqrt_11_s13_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 533), (11, 6, 1, 533), (11, 6, 2, 533), (11, 6, 3, 533), (11, 6, 4, 533), (11, 6, 5, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c5_pass :
    ∀ e ∈ rppWSqrt_11_s13_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 432), (11, 7, 1, 432), (11, 7, 2, 432), (11, 7, 3, 432), (11, 7, 4, 432), (11, 7, 5, 432),
   (11, 7, 6, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c6_pass :
    ∀ e ∈ rppWSqrt_11_s13_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 323), (11, 8, 1, 323), (11, 8, 2, 323), (11, 8, 3, 323), (11, 8, 4, 323), (11, 8, 5, 323),
   (11, 8, 6, 275), (11, 8, 7, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c7_pass :
    ∀ e ∈ rppWSqrt_11_s13_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 175), (11, 9, 3, 172), (11, 9, 4, 165), (11, 9, 5, 155),
   (11, 9, 6, 140), (11, 9, 7, 116), (11, 9, 8, 67)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s13_c8_pass :
    ∀ e ∈ rppWSqrt_11_s13_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 39 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s13_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s13_c0, rppWSqrt_11_s13_c1, rppWSqrt_11_s13_c2, rppWSqrt_11_s13_c3, rppWSqrt_11_s13_c4, rppWSqrt_11_s13_c5, rppWSqrt_11_s13_c6, rppWSqrt_11_s13_c7, rppWSqrt_11_s13_c8].flatten

theorem rppWSqrt_11_s13_pass :
    ∀ e ∈ rppWSqrt_11_s13, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 20) ((23 : ℚ) / 10) := by
  intro e he
  simp only [rppWSqrt_11_s13, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s13_c0_pass e hel
  · exact rppWSqrt_11_s13_c1_pass e hel
  · exact rppWSqrt_11_s13_c2_pass e hel
  · exact rppWSqrt_11_s13_c3_pass e hel
  · exact rppWSqrt_11_s13_c4_pass e hel
  · exact rppWSqrt_11_s13_c5_pass e hel
  · exact rppWSqrt_11_s13_c6_pass e hel
  · exact rppWSqrt_11_s13_c7_pass e hel
  · exact rppWSqrt_11_s13_c8_pass e hel

def rppWSqrt_11_s14_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c0_pass :
    ∀ e ∈ rppWSqrt_11_s14_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 756), (11, 2, 1, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c1_pass :
    ∀ e ∈ rppWSqrt_11_s14_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 722), (11, 3, 1, 722), (11, 3, 2, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c2_pass :
    ∀ e ∈ rppWSqrt_11_s14_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 681), (11, 4, 1, 681), (11, 4, 2, 681), (11, 4, 3, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c3_pass :
    ∀ e ∈ rppWSqrt_11_s14_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 614), (11, 5, 1, 614), (11, 5, 2, 614), (11, 5, 3, 614), (11, 5, 4, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c4_pass :
    ∀ e ∈ rppWSqrt_11_s14_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 527), (11, 6, 1, 527), (11, 6, 2, 527), (11, 6, 3, 527), (11, 6, 4, 527), (11, 6, 5, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c5_pass :
    ∀ e ∈ rppWSqrt_11_s14_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 426), (11, 7, 1, 426), (11, 7, 2, 426), (11, 7, 3, 426), (11, 7, 4, 426), (11, 7, 5, 426),
   (11, 7, 6, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c6_pass :
    ∀ e ∈ rppWSqrt_11_s14_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 318), (11, 8, 1, 318), (11, 8, 2, 318), (11, 8, 3, 318), (11, 8, 4, 318), (11, 8, 5, 318),
   (11, 8, 6, 269), (11, 8, 7, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c7_pass :
    ∀ e ∈ rppWSqrt_11_s14_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 175), (11, 9, 2, 172), (11, 9, 3, 167), (11, 9, 4, 160), (11, 9, 5, 150),
   (11, 9, 6, 135), (11, 9, 7, 110), (11, 9, 8, 62)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s14_c8_pass :
    ∀ e ∈ rppWSqrt_11_s14_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 23 10 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s14_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num] at h

def rppWSqrt_11_s14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s14_c0, rppWSqrt_11_s14_c1, rppWSqrt_11_s14_c2, rppWSqrt_11_s14_c3, rppWSqrt_11_s14_c4, rppWSqrt_11_s14_c5, rppWSqrt_11_s14_c6, rppWSqrt_11_s14_c7, rppWSqrt_11_s14_c8].flatten

theorem rppWSqrt_11_s14_pass :
    ∀ e ∈ rppWSqrt_11_s14, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 10) ((17 : ℚ) / 5) := by
  intro e he
  simp only [rppWSqrt_11_s14, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s14_c0_pass e hel
  · exact rppWSqrt_11_s14_c1_pass e hel
  · exact rppWSqrt_11_s14_c2_pass e hel
  · exact rppWSqrt_11_s14_c3_pass e hel
  · exact rppWSqrt_11_s14_c4_pass e hel
  · exact rppWSqrt_11_s14_c5_pass e hel
  · exact rppWSqrt_11_s14_c6_pass e hel
  · exact rppWSqrt_11_s14_c7_pass e hel
  · exact rppWSqrt_11_s14_c8_pass e hel

def rppWSqrt_11_s15_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c0_pass :
    ∀ e ∈ rppWSqrt_11_s15_c0, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 787), (11, 2, 1, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c1_pass :
    ∀ e ∈ rppWSqrt_11_s15_c1, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 751), (11, 3, 1, 751), (11, 3, 2, 531)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c2_pass :
    ∀ e ∈ rppWSqrt_11_s15_c2, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 684), (11, 4, 1, 684), (11, 4, 2, 684), (11, 4, 3, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c3_pass :
    ∀ e ∈ rppWSqrt_11_s15_c3, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 611), (11, 5, 1, 611), (11, 5, 2, 611), (11, 5, 3, 611), (11, 5, 4, 428)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c4_pass :
    ∀ e ∈ rppWSqrt_11_s15_c4, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 522), (11, 6, 1, 522), (11, 6, 2, 522), (11, 6, 3, 522), (11, 6, 4, 522), (11, 6, 5, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c5_pass :
    ∀ e ∈ rppWSqrt_11_s15_c5, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 418), (11, 7, 1, 418), (11, 7, 2, 418), (11, 7, 3, 418), (11, 7, 4, 418), (11, 7, 5, 418),
   (11, 7, 6, 266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c6_pass :
    ∀ e ∈ rppWSqrt_11_s15_c6, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 307), (11, 8, 1, 307), (11, 8, 2, 307), (11, 8, 3, 307), (11, 8, 4, 307), (11, 8, 5, 307),
   (11, 8, 6, 262), (11, 8, 7, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c7_pass :
    ∀ e ∈ rppWSqrt_11_s15_c7, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 168), (11, 9, 1, 164), (11, 9, 2, 160), (11, 9, 3, 155), (11, 9, 4, 148), (11, 9, 5, 138),
   (11, 9, 6, 124), (11, 9, 7, 100), (11, 9, 8, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem rppWSqrt_11_s15_c8_pass :
    ∀ e ∈ rppWSqrt_11_s15_c8, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  have h := rppPassTableFastWSqrtQ_sound 256 2 512 17 5 77 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rppWSqrt_11_s15_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((17 : ℚ) / 5) by norm_num, show (((77 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((77 : ℚ) / 10) by norm_num] at h

def rppWSqrt_11_s15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [rppWSqrt_11_s15_c0, rppWSqrt_11_s15_c1, rppWSqrt_11_s15_c2, rppWSqrt_11_s15_c3, rppWSqrt_11_s15_c4, rppWSqrt_11_s15_c5, rppWSqrt_11_s15_c6, rppWSqrt_11_s15_c7, rppWSqrt_11_s15_c8].flatten

theorem rppWSqrt_11_s15_pass :
    ∀ e ∈ rppWSqrt_11_s15, RppAllOKWSqrtQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 5) ((77 : ℚ) / 10) := by
  intro e he
  simp only [rppWSqrt_11_s15, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rppWSqrt_11_s15_c0_pass e hel
  · exact rppWSqrt_11_s15_c1_pass e hel
  · exact rppWSqrt_11_s15_c2_pass e hel
  · exact rppWSqrt_11_s15_c3_pass e hel
  · exact rppWSqrt_11_s15_c4_pass e hel
  · exact rppWSqrt_11_s15_c5_pass e hel
  · exact rppWSqrt_11_s15_c6_pass e hel
  · exact rppWSqrt_11_s15_c7_pass e hel
  · exact rppWSqrt_11_s15_c8_pass e hel

end RppSqrtSlices

/-! ## §2c  Exact Cap-Table Audits (`GenumCapsLow.genumCaps11_clean`) -/

section CapAudits

theorem capAudit_11_r2_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 4 = some 9 := rfl
theorem capAudit_11_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 4 = some 0 := rfl
theorem capAudit_11_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 5 = some 39 := rfl
theorem capAudit_11_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 5 = some 100 := rfl
theorem capAudit_11_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 6 = some 525 := rfl
theorem capAudit_11_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 7 = some 600 := rfl
theorem capAudit_11_r2_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 5 = some 0 := rfl
theorem capAudit_11_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 6 = some 75 := rfl
theorem capAudit_11_r2_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 7 = some 0 := rfl
theorem capAudit_11_r2_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 6 = some 15 := rfl
theorem capAudit_11_r2_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 8 = some 0 := rfl
theorem capAudit_11_r2_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 9 = some 0 := rfl
theorem capAudit_11_r2_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 10 = some 0 := rfl
theorem capAudit_11_r2_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 11 = some 0 := rfl
theorem capAudit_11_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 7 = some 97 := rfl
theorem capAudit_11_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 8 = some 105 := rfl
theorem capAudit_11_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 9 = some 127 := rfl
theorem capAudit_11_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 10 = some 135 := rfl
theorem capAudit_11_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 11 = some 157 := rfl
theorem capAudit_11_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 8 = some 1029 := rfl

end CapAudits

/-! ## Track `G` / Divisor `baseLcm` (`B_scen = 176.8222`, `B_target = 176.8471`, `16 intervals`) -/

section Track_11_G_baseLcm

def B_scen_11_G_baseLcm : ℚ := (7957 : ℚ) / 45
def B_target_11_G_baseLcm : ℚ := (1768471 : ℚ) / 10000
theorem B_scen_le_target_11_G_baseLcm : B_scen_11_G_baseLcm ≤ B_target_11_G_baseLcm := by decide +kernel

def facs_11_G_baseLcm : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
theorem facs_11_G_baseLcm_ok : PddWaste.checkDvdFacs 27720 facs_11_G_baseLcm = true := by decide +kernel

def primes_11_G_baseLcm_p_gt_12 : List ℕ := [13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 191, 197, 199]
def modulus_11_G_baseLcm_p_gt_12 : ℕ := 72415894596839462290353804136225072180843453590961084068356637685903856443320
theorem primes_11_G_baseLcm_p_gt_12_primeCert_ok : checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 177 1 15 100 modulus_11_G_baseLcm_p_gt_12 = true := by
  decide +kernel

def primes_11_G_baseLcm_B47 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 239]
def modulus_11_G_baseLcm_B47 : ℕ := 189186561012153099516137250433118769126813750975425436218082111676341381452520
theorem primes_11_G_baseLcm_B47_primeCert_ok : checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 177 1 15 100 modulus_11_G_baseLcm_B47 = true := by
  decide +kernel

def primes_11_G_baseLcm_B137 : List ℕ := [137, 139, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
def modulus_11_G_baseLcm_B137 : ℕ := 65512801042226502659696094555640275708946576071052234604707411463978441963640
theorem primes_11_G_baseLcm_B137_primeCert_ok : checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 177 1 15 100 modulus_11_G_baseLcm_B137 = true := by
  decide +kernel

def NQ_11_G_baseLcm : ℕ := 2612406009986993589118102602316921795845723434017355125121090825609807231
theorem NQ_11_G_baseLcm_eq : (∏ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q) = NQ_11_G_baseLcm := by decide +kernel

theorem schurSqrt_11_G_baseLcm_i0_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((4289 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (4289 : ℚ) / 50) (e_min_num := 2527) (e_min_den := 4000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i0_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((3531 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (3531 : ℚ) / 50) (e_min_num := 2527) (e_min_den := 4000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i0_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((5863 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (5863 : ℚ) / 100) (e_min_num := 2781) (e_min_den := 5000) sqrtGridOk_11_n550 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i0_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((487 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (487 : ℚ) / 10) (e_min_num := 2781) (e_min_den := 5000) sqrtGridOk_11_n550 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i0_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((809 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (809 : ℚ) / 20) (e_min_num := 2781) (e_min_den := 5000) sqrtGridOk_11_n550 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i0_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((677 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (677 : ℚ) / 20) (e_min_num := 1197) (e_min_den := 2500) sqrtGridOk_11_n800 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i0 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 12176093, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 1552310979555897277048822424932373235150900, 11643186117707985321368545039326512068911082995000], (22621 : ℚ) / 128, ⟨353, 18, (29 : ℚ) / 64⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 18717959, 32857856], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 3726332829916000879888143805768298179632300, 52311894972133177914672640043685068126268722971200], (30829 : ℚ) / 180, ⟨342, 18, (49 : ℚ) / 90⟩⟩,
  ⟨3, 7, 39, (28600 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 1552310979555897277048822424932373235150900], (25399 : ℚ) / 148, ⟨343, 18, (17 : ℚ) / 74⟩⟩,
  ⟨3, 7, 75, (55000 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 4044926938017668746882730973812600503995900], (39427 : ℚ) / 232, ⟨339, 18, (103 : ℚ) / 116⟩⟩,
  ⟨3, 7, 97, (213400 : ℚ) / 321, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 4483876, 11203265, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 739129151349366045970988948882017350, 6217982108616459949150388758093500477661800], (27377 : ℚ) / 162, ⟨337, 18, (80 : ℚ) / 81⟩⟩,
  ⟨3, 7, 105, (77000 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 6792087, 12176093, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 239455015174611817470119846175, 1279976592465215766443461531176843300, 9600528430614974116997505387668472013815000], (8185 : ℚ) / 49, ⟨334, 18, (4 : ℚ) / 49⟩⟩,
  ⟨3, 7, 127, (279400 : ℚ) / 321, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 4025214, 7505022, 12176093, 19676643], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642, 1987178291472143859419060660080611582, 14904930134101388624765635433967631201370100], (49369 : ℚ) / 298, ⟨331, 18, (50 : ℚ) / 149⟩⟩,
  ⟨3, 7, 135, (99000 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 2268899, 4483876, 7505022, 12176093, 19676643], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862, 3228982794630716662788955624064046202, 24219146900267421865081701106073581740411100], (116947 : ℚ) / 716, ⟨326, 18, (239 : ℚ) / 358⟩⟩,
  ⟨3, 7, 157, (345400 : ℚ) / 321, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 1213924, 2522570, 4483876, 7505022, 12176093, 19676643], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068, 6574284198632262894382711471928429828, 49310747346051219452462246530772784346405400], (22115 : ℚ) / 138, ⟨320, 18, (35 : ℚ) / 69⟩⟩,
  ⟨4, 6, 100, (440000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 2522570, 4483876, 7505022], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900], (14326 : ℚ) / 89, ⟨321, 18, (83 : ℚ) / 89⟩⟩,
  ⟨4, 6, 525, (2310000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 2522570, 4483876, 7505022], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900], (17689 : ℚ) / 104, ⟨340, 18, (9 : ℚ) / 52⟩⟩,
  ⟨4, 6, 600, (2640000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 4483876, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 846139704548310335663082268254209550], (7787 : ℚ) / 47, ⟨331, 18, (17 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1029, (4527600 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 6792087, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 239455015174611817470119846175, 1279976592465215766443461531176843300], (21961 : ℚ) / 132, ⟨332, 18, (49 : ℚ) / 66⟩⟩,
  ⟨4, 6, 1323, (5821200 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 4025214, 7505022, 12176093], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642, 1987178291472143859419060660080611582], (64811 : ℚ) / 392, ⟨330, 18, (131 : ℚ) / 196⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 2268899, 4483876, 7505022, 12176093], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862, 3228982794630716662788955624064046202], (17717 : ℚ) / 108, ⟨328, 18, (5 : ℚ) / 54⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 533, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 1213924, 2522570, 4483876, 7505022, 12176093], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068, 6574284198632262894382711471928429828], (22419 : ℚ) / 140, ⟨320, 18, (19 : ℚ) / 70⟩⟩,
  ⟨5, 5, 3125, (15125000 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 512422, 1265727, 2522570, 4483876], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150], (13257 : ℚ) / 82, ⟨323, 18, (14 : ℚ) / 41⟩⟩,
  ⟨5, 5, 4375, (21175000 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 512422, 1265727, 2522570, 4483876], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150], (15371 : ℚ) / 94, ⟨327, 18, (2 : ℚ) / 47⟩⟩,
  ⟨5, 5, 8575, (41503000 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 2522570, 7505022], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 279439833420683182471842498300], (18803 : ℚ) / 116, ⟨324, 18, (11 : ℚ) / 58⟩⟩,
  ⟨5, 5, 16807, (81345880 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 4025214, 7505022], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642], (10463 : ℚ) / 64, ⟨326, 18, (31 : ℚ) / 32⟩⟩,
  ⟨5, 5, 19683, (95265720 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 2268899, 4483876, 7505022], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862], (22959 : ℚ) / 142, ⟨323, 18, (26 : ℚ) / 71⟩⟩,
  ⟨5, 5, 19683, (95265720 : ℚ) / 487, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 1213924, 2522570, 4483876, 7505022], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068], (3471 : ℚ) / 22, ⟨315, 18, (6 : ℚ) / 11⟩⟩,
  ⟨6, 4, 21875, (211750000 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844], [176167, 512422, 1265727, 2522570], [176167, 59237034585, 44623554338053425, 56084801904902080837275], (9258 : ℚ) / 61, ⟨303, 18, (33 : ℚ) / 61⟩⟩,
  ⟨6, 4, 60025, (581042000 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844], [176167, 512422, 1265727, 2522570], [176167, 59237034585, 44623554338053425, 56084801904902080837275], (14159 : ℚ) / 90, ⟨314, 18, (29 : ℚ) / 45⟩⟩,
  ⟨6, 4, 151263, (1464225840 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604], [176167, 512422, 1265727, 4483876], [176167, 59237034585, 44623554338053425, 143605246769452291610325], (12736 : ℚ) / 81, ⟨314, 18, (38 : ℚ) / 81⟩⟩,
  ⟨6, 4, 177147, (1714782960 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 512422, 2268899, 4483876], [176167, 59237034585, 104048488796757045, 228811342278877869380047], (13221 : ℚ) / 85, ⟨311, 18, (7 : ℚ) / 85⟩⟩,
  ⟨6, 4, 321489, (3112013520 : ℚ) / 809, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 1213924, 2522570, 4483876], [176167, 182818537419, 237528067380097543, 465865223720989591671158], (28813 : ℚ) / 186, ⟨309, 18, (76 : ℚ) / 93⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 677, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004], [176167, 512422, 1265727], [176167, 59237034585, 44623554338053425], (7729 : ℚ) / 52, ⟨297, 18, (7 : ℚ) / 26⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 677, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004], [176167, 512422, 1265727], [176167, 59237034585, 44623554338053425], (9001 : ℚ) / 60, ⟨300, 18, (1 : ℚ) / 30⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 677, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844], [176167, 512422, 2522570], [176167, 59237034585, 119075206596968580], (33029 : ℚ) / 216, ⟨305, 18, (89 : ℚ) / 108⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 677, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844], [176167, 1213924, 2522570], [176167, 182818537419, 237528067380097543], (18627 : ℚ) / 124, ⟨300, 18, (27 : ℚ) / 62⟩⟩
]

theorem cells_11_G_baseLcm_i0_ok_p1_p1 :
    ((cells_11_G_baseLcm_i0.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i0_ok_p1_p2 :
    ((cells_11_G_baseLcm_i0.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i0_ok_p1 :
    (cells_11_G_baseLcm_i0.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i0.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i0_ok_p1_p1 cells_11_G_baseLcm_i0_ok_p1_p2

theorem cells_11_G_baseLcm_i0_ok_p2_p1 :
    ((cells_11_G_baseLcm_i0.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i0_ok_p2_p2 :
    ((cells_11_G_baseLcm_i0.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i0_ok_p2 :
    (cells_11_G_baseLcm_i0.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i0.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i0_ok_p2_p1 cells_11_G_baseLcm_i0_ok_p2_p2

theorem cells_11_G_baseLcm_i0_ok :
    cells_11_G_baseLcm_i0.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i0 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i0_ok_p1 cells_11_G_baseLcm_i0_ok_p2

theorem schurSqrt_11_G_baseLcm_i1_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((4087 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (4087 : ℚ) / 50) (e_min_num := 7313) (e_min_den := 10000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i1_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((1658 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (1658 : ℚ) / 25) (e_min_num := 2637) (e_min_den := 4000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i1_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((2709 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (2709 : ℚ) / 50) (e_min_num := 2637) (e_min_den := 4000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i1_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((2213 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (2213 : ℚ) / 50) (e_min_num := 2637) (e_min_den := 4000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i1_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((1819 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (1819 : ℚ) / 50) (e_min_num := 5831) (e_min_den := 10000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i1_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((599 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (599 : ℚ) / 20) (e_min_num := 5831) (e_min_den := 10000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i1 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 12103872, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 1616761298940985754357822656152673694175000, 12139245267652127090419153612422362890480133100000], (14141 : ℚ) / 80, ⟨353, 18, (21 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 18640773, 32735570], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 3894344164049517862299596197720923505312500, 54496135808619707597606832675609159772917578400000], (69553 : ℚ) / 406, ⟨342, 18, (127 : ℚ) / 203⟩⟩,
  ⟨3, 7, 39, (235950 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 1616761298940985754357822656152673694175000], (3263 : ℚ) / 19, ⟨343, 18, (9 : ℚ) / 19⟩⟩,
  ⟨3, 7, 75, (453750 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 4232823468470657297550994786165333052325000], (4251 : ℚ) / 25, ⟨340, 18, (2 : ℚ) / 25⟩⟩,
  ⟨3, 7, 97, (586850 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 4472048, 11168186, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 779884714877907916473853897467454500, 6538139371701003355294584346533912465072000], (24007 : ℚ) / 142, ⟨338, 18, (9 : ℚ) / 71⟩⟩,
  ⟨3, 7, 105, (635250 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 6752832, 12103872, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 251818563742282637610522298650, 1337822532437794298146244677094203371, 10044869243525026449960915438643157953122012], (13371 : ℚ) / 80, ⟨334, 18, (11 : ℚ) / 40⟩⟩,
  ⟨3, 7, 127, (768350 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 4003082, 7463598, 12103872, 19612244], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071, 2076066350836337156460858209372765454, 15587878458761730488130326875224609697380888], (4973 : ℚ) / 30, ⟨331, 18, (8 : ℚ) / 15⟩⟩,
  ⟨3, 7, 135, (816750 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 2292190, 4472048, 7463598, 12103872, 19612244], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300, 3544220626223952828452843747089510200, 26611326911762393146476135311021959879394400], (19253 : ℚ) / 118, ⟨326, 18, (19 : ℚ) / 59⟩⟩,
  ⟨3, 7, 157, (949850 : ℚ) / 829, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 1208124, 2509458, 4472048, 7463598, 12103872, 19612244], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000, 6399072190741759908752271189692394000, 48046614462944089329598107937093059722568000], (4983 : ℚ) / 31, ⟨321, 18, (15 : ℚ) / 31⟩⟩,
  ⟨4, 6, 100, (2420000 : ℚ) / 2709, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 2509458, 4472048, 7463598], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500], (9185 : ℚ) / 57, ⟨322, 18, (16 : ℚ) / 57⟩⟩,
  ⟨4, 6, 525, (605000 : ℚ) / 129, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 2509458, 4472048, 7463598], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500], (24177 : ℚ) / 142, ⟨340, 18, (37 : ℚ) / 71⟩⟩,
  ⟨4, 6, 600, (4840000 : ℚ) / 903, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 4472048, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 888862040214579613911056424940116000], (12770 : ℚ) / 77, ⟨331, 18, (53 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1029, (1185800 : ℚ) / 129, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 6752832, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 251818563742282637610522298650, 1337822532437794298146244677094203371], (48303 : ℚ) / 290, ⟨333, 18, (18 : ℚ) / 145⟩⟩,
  ⟨4, 6, 1323, (508200 : ℚ) / 43, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 4003082, 7463598, 12103872], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071, 2076066350836337156460858209372765454], (15063 : ℚ) / 91, ⟨331, 18, (5 : ℚ) / 91⟩⟩,
  ⟨4, 6, 1701, (653400 : ℚ) / 43, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 2292190, 4472048, 7463598, 12103872], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300, 3544220626223952828452843747089510200], (15413 : ℚ) / 94, ⟨327, 18, (44 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1701, (653400 : ℚ) / 43, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 1208124, 2509458, 4472048, 7463598, 12103872], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000, 6399072190741759908752271189692394000], (16554 : ℚ) / 103, ⟨321, 18, (45 : ℚ) / 103⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 563562, 1258893, 2509458, 4472048], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250], (34319 : ℚ) / 212, ⟨323, 18, (81 : ℚ) / 106⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 563562, 1258893, 2509458, 4472048], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250], (18993 : ℚ) / 116, ⟨327, 18, (27 : ℚ) / 58⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 2509458, 7463598], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 293998223908190064390221776500], (20455 : ℚ) / 126, ⟨324, 18, (43 : ℚ) / 63⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 4003082, 7463598], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071], (28817 : ℚ) / 176, ⟨327, 18, (41 : ℚ) / 88⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 2292190, 4472048, 7463598], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300], (25219 : ℚ) / 156, ⟨323, 18, (25 : ℚ) / 78⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 1208124, 2509458, 4472048, 7463598], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000], (15049 : ℚ) / 95, ⟨316, 18, (78 : ℚ) / 95⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500], [176167, 563562, 1258893, 2509458], [176167, 68246214965, 47453708897828415, 59343947467812791804475], (17637 : ℚ) / 116, ⟨304, 18, (5 : ℚ) / 58⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500], [176167, 563562, 1258893, 2509458], [176167, 68246214965, 47453708897828415, 59343947467812791804475], (18281 : ℚ) / 116, ⟨315, 18, (11 : ℚ) / 58⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844], [176167, 563562, 1258893, 4472048], [176167, 68246214965, 47453708897828415, 152476122013601860799325], (13229 : ℚ) / 84, ⟨314, 18, (41 : ℚ) / 42⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 563562, 2292190, 4472048], [176167, 68246214965, 117972318082518020, 255317660998276809725666], (3577 : ℚ) / 23, ⟨311, 18, (1 : ℚ) / 23⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 1208124, 2509458, 4472048], [176167, 181796768819, 234880810283412178, 460974729454121906421020], (3111 : ℚ) / 20, ⟨311, 18, (1 : ℚ) / 10⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 599, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724], [176167, 563562, 1258893], [176167, 68246214965, 47453708897828415], (24431 : ℚ) / 164, ⟨297, 18, (77 : ℚ) / 82⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 599, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724], [176167, 563562, 1258893], [176167, 68246214965, 47453708897828415], (8119 : ℚ) / 54, ⟨300, 18, (19 : ℚ) / 27⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 599, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500], [176167, 563562, 2509458], [176167, 68246214965, 132800036715533640], (10403 : ℚ) / 68, ⟨305, 18, (33 : ℚ) / 34⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 599, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500], [176167, 1208124, 2509458], [176167, 181796768819, 234880810283412178], (22341 : ℚ) / 148, ⟨301, 18, (67 : ℚ) / 74⟩⟩
]

theorem cells_11_G_baseLcm_i1_ok_p1_p1 :
    ((cells_11_G_baseLcm_i1.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i1_ok_p1_p2 :
    ((cells_11_G_baseLcm_i1.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i1_ok_p1 :
    (cells_11_G_baseLcm_i1.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i1.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i1_ok_p1_p1 cells_11_G_baseLcm_i1_ok_p1_p2

theorem cells_11_G_baseLcm_i1_ok_p2_p1 :
    ((cells_11_G_baseLcm_i1.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i1_ok_p2_p2 :
    ((cells_11_G_baseLcm_i1.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i1_ok_p2 :
    (cells_11_G_baseLcm_i1.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i1.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i1_ok_p2_p1 cells_11_G_baseLcm_i1_ok_p2_p2

theorem cells_11_G_baseLcm_i1_ok :
    cells_11_G_baseLcm_i1.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i1 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i1_ok_p1 cells_11_G_baseLcm_i1_ok_p2

theorem schurSqrt_11_G_baseLcm_i2_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((4037 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (4037 : ℚ) / 50) (e_min_num := 7969) (e_min_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i2_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((3253 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (3253 : ℚ) / 50) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 2123) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i2_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((1318 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (1318 : ℚ) / 25) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 2123) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i2_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((43 : ℚ) : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (43 : ℚ)) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 939) (R_hi_den := 2000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i2_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((3513 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (3513 : ℚ) / 100) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 939) (R_hi_den := 2000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i2_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((287 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (287 : ℚ) / 10) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 939) (R_hi_den := 2000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i2 : List CellRowHkz3 := [
  ⟨2, 8, 9, (19800 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 12067950, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 1626657977832829378353192507066789151164120, 12167652179518150005806146344505671136236896874480], (18389 : ℚ) / 104, ⟨353, 18, (33 : ℚ) / 52⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 18575447, 32613864], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 3915424991905190041930957533316621679879040, 54571967033159653019652450974177396290719175255337], (18851 : ℚ) / 110, ⟨342, 18, (41 : ℚ) / 55⟩⟩,
  ⟨3, 7, 39, (943800 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 1626657977832829378353192507066789151164120], (27833 : ℚ) / 162, ⟨343, 18, (50 : ℚ) / 81⟩⟩,
  ⟨3, 7, 75, (1815000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 4257520463882600113107872128457746348531560], (25517 : ℚ) / 150, ⟨340, 18, (17 : ℚ) / 75⟩⟩,
  ⟨3, 7, 97, (2347400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 4460253, 11133240, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 786853617203910462321727086575969484, 6573756389677399996499477152909747952980930], (6089 : ℚ) / 36, ⟨338, 18, (5 : ℚ) / 18⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 6733302, 12067950, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 254852776126021404958948703250, 1349794658364762740592703679759795970, 10096671912945813473095474800969956864179380], (52171 : ℚ) / 312, ⟨334, 18, (67 : ℚ) / 156⟩⟩,
  ⟨3, 7, 127, (3073400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 3993965, 7442983, 12067950, 19548104], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726, 2097604756025928398203202767559606042, 15690406606206372411533279994572057373490468], (19237 : ℚ) / 116, ⟨331, 18, (39 : ℚ) / 58⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 2297630, 4460253, 7442983, 12067950, 19548104], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180, 3637627846330321670220754952219440060, 27210016485239140962788461038864053442569240], (16967 : ℚ) / 104, ⟨326, 18, (15 : ℚ) / 52⟩⟩,
  ⟨3, 7, 157, (3799400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 1205236, 2502927, 4460253, 7442983, 12067950, 19548104], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540, 6306648823452058297856033760989040180, 47174704423340207684941002361397212858587720], (12393 : ℚ) / 77, ⟨321, 18, (69 : ℚ) / 77⟩⟩,
  ⟨4, 6, 100, (605000 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 2502927, 4460253, 7442983], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360], (10803 : ℚ) / 67, ⟨322, 18, (32 : ℚ) / 67⟩⟩,
  ⟨4, 6, 525, (3176250 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 2502927, 4460253, 7442983], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360], (24191 : ℚ) / 142, ⟨340, 18, (51 : ℚ) / 71⟩⟩,
  ⟨4, 6, 600, (3630000 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 4460253, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 897071117183554832711889921464367204], (26551 : ℚ) / 160, ⟨331, 18, (71 : ℚ) / 80⟩⟩,
  ⟨4, 6, 1029, (6225450 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 6733302, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 254852776126021404958948703250, 1349794658364762740592703679759795970], (17333 : ℚ) / 104, ⟨333, 18, (17 : ℚ) / 52⟩⟩,
  ⟨4, 6, 1323, (8004150 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 3993965, 7442983, 12067950], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726, 2097604756025928398203202767559606042], (20537 : ℚ) / 124, ⟨331, 18, (15 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 2297630, 4460253, 7442983, 12067950], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180, 3637627846330321670220754952219440060], (20005 : ℚ) / 122, ⟨327, 18, (58 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 659, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 1205236, 2502927, 4460253, 7442983, 12067950], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540, 6306648823452058297856033760989040180], (6277 : ℚ) / 39, ⟨321, 18, (35 : ℚ) / 39⟩⟩,
  ⟨5, 5, 3125, (1512500 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 582670, 1258893, 2502927, 4460253], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732], (5993 : ℚ) / 37, ⟨323, 18, (35 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (2117500 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 582670, 1258893, 2502927, 4460253], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732], (2785 : ℚ) / 17, ⟨327, 18, (11 : ℚ) / 17⟩⟩,
  ⟨5, 5, 8575, (4150300 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 2502927, 7442983], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 297606473614752545033450768592], (10883 : ℚ) / 67, ⟨324, 18, (58 : ℚ) / 67⟩⟩,
  ⟨5, 5, 16807, (8134588 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 3993965, 7442983], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726], (11631 : ℚ) / 71, ⟨327, 18, (45 : ℚ) / 71⟩⟩,
  ⟨5, 5, 19683, (9526572 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 2297630, 4460253, 7442983], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180], (17944 : ℚ) / 111, ⟨323, 18, (35 : ℚ) / 111⟩⟩,
  ⟨5, 5, 19683, (9526572 : ℚ) / 43, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 1205236, 2502927, 4460253, 7442983], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540], (19353 : ℚ) / 122, ⟨317, 18, (16 : ℚ) / 61⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3513, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124], [176167, 582670, 1258893, 2502927], [176167, 71612414001, 48425961432998223, 60243542505338511351582], (8977 : ℚ) / 59, ⟨304, 18, (18 : ℚ) / 59⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3513, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124], [176167, 582670, 1258893, 2502927], [176167, 71612414001, 48425961432998223, 60243542505338511351582], (29333 : ℚ) / 186, ⟨315, 18, (38 : ℚ) / 93⟩⟩,
  ⟨6, 4, 151263, (2440376400 : ℚ) / 1171, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900], [176167, 582670, 1258893, 4460253], [176167, 71612414001, 48425961432998223, 155028935893143191183280], (11504 : ℚ) / 73, ⟨315, 18, (13 : ℚ) / 73⟩⟩,
  ⟨6, 4, 177147, (2857971600 : ℚ) / 1171, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 582670, 2297630, 4460253], [176167, 71612414001, 122812425515154960, 263691229464592256318666], (6377 : ℚ) / 41, ⟨311, 18, (3 : ℚ) / 41⟩⟩,
  ⟨6, 4, 321489, (5186689200 : ℚ) / 1171, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 1205236, 2502927, 4460253], [176167, 181287998523, 233567763868873273, 457168256982406247947998], (5141 : ℚ) / 33, ⟨311, 18, (19 : ℚ) / 33⟩⟩,
  ⟨7, 3, 823543, (569421160 : ℚ) / 41, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724], [176167, 582670, 1258893], [176167, 71612414001, 48425961432998223], (8051 : ℚ) / 54, ⟨298, 18, (5 : ℚ) / 27⟩⟩,
  ⟨7, 3, 1058841, (732112920 : ℚ) / 41, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724], [176167, 582670, 1258893], [176167, 71612414001, 48425961432998223], (23775 : ℚ) / 158, ⟨300, 18, (75 : ℚ) / 79⟩⟩,
  ⟨7, 3, 4782969, (23149569960 : ℚ) / 287, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124], [176167, 582670, 2502927], [176167, 71612414001, 137514239272318257], (5509 : ℚ) / 36, ⟨306, 18, (1 : ℚ) / 18⟩⟩,
  ⟨7, 3, 5845851, (28293918840 : ℚ) / 287, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124], [176167, 1205236, 2502927], [176167, 181287998523, 233567763868873273], (11795 : ℚ) / 78, ⟨302, 18, (17 : ℚ) / 39⟩⟩
]

theorem cells_11_G_baseLcm_i2_ok_p1_p1 :
    ((cells_11_G_baseLcm_i2.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i2_ok_p1_p2 :
    ((cells_11_G_baseLcm_i2.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i2_ok_p1 :
    (cells_11_G_baseLcm_i2.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i2.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i2_ok_p1_p1 cells_11_G_baseLcm_i2_ok_p1_p2

theorem cells_11_G_baseLcm_i2_ok_p2_p1 :
    ((cells_11_G_baseLcm_i2.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i2_ok_p2_p2 :
    ((cells_11_G_baseLcm_i2.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i2_ok_p2 :
    (cells_11_G_baseLcm_i2.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i2.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i2_ok_p2_p1 cells_11_G_baseLcm_i2_ok_p2_p2

theorem cells_11_G_baseLcm_i2_ok :
    cells_11_G_baseLcm_i2.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i2 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i2_ok_p1 cells_11_G_baseLcm_i2_ok_p2

theorem schurSqrt_11_G_baseLcm_i3_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((2074 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (2074 : ℚ) / 25) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 11337) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i3_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((1668 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (1668 : ℚ) / 25) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 1011) (R_hi_den := 2000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i3_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((5407 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (5407 : ℚ) / 100) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 1011) (R_hi_den := 2000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i3_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((4381 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (4381 : ℚ) / 100) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 1011) (R_hi_den := 2000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i3_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((3569 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (3569 : ℚ) / 100) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 8859) (R_hi_den := 20000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i3_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((729 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (729 : ℚ) / 25) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 8859) (R_hi_den := 20000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i3 : List CellRowHkz3 := [
  ⟨2, 8, 9, (54450 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 12067950, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 1638196250871341468330437363646936308679610, 12253960238740268369697794367433085217115019459940], (20489 : ℚ) / 116, ⟨353, 18, (15 : ℚ) / 58⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 18521874, 32492733], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 3924222097154908813708912416925735869640530, 54431367725548729551456123562917652238272038214285], (20891 : ℚ) / 122, ⟨342, 18, (29 : ℚ) / 61⟩⟩,
  ⟨3, 7, 39, (39325 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 1638196250871341468330437363646936308679610], (20939 : ℚ) / 122, ⟨343, 18, (16 : ℚ) / 61⟩⟩,
  ⟨3, 7, 75, (75625 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 4287720072066231803698839855477274820741430], (13255 : ℚ) / 78, ⟨339, 18, (34 : ℚ) / 39⟩⟩,
  ⟨3, 7, 97, (293425 : ℚ) / 417, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 4448490, 11126680, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 789937548936714407796413908970808900, 6604665752458552530166155711649315081365737], (19939 : ℚ) / 118, ⟨337, 18, (56 : ℚ) / 59⟩⟩,
  ⟨3, 7, 105, (105875 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 6733302, 12067950, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 257197981378082038964283363750, 1362215733662114453204281248682464668, 10189583469015600075593817199457132816198872], (6514 : ℚ) / 39, ⟨334, 18, (2 : ℚ) / 39⟩⟩,
  ⟨3, 7, 127, (384175 : ℚ) / 417, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 3992066, 7442983, 12067950, 19548104], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891, 2113455486203871508472653286235063597, 15808972508949834279587751369644355905353938], (5301 : ℚ) / 32, ⟨331, 18, (5 : ℚ) / 16⟩⟩,
  ⟨3, 7, 135, (136125 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 2299361, 4448490, 7442983, 12067950, 19548104], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920, 3716839359812359166869754902364120640, 27802530804657857671497464611938586461778560], (10099 : ℚ) / 62, ⟨325, 18, (24 : ℚ) / 31⟩⟩,
  ⟨3, 7, 157, (474925 : ℚ) / 417, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 1205236, 2502927, 4448490, 7442983, 12067950, 19548104], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607, 6293469645307932439089565141992051969, 47076122141228712065985567055132415504123226], (26053 : ℚ) / 162, ⟨321, 18, (52 : ℚ) / 81⟩⟩,
  ⟨4, 6, 100, (4840000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 2502927, 4448490, 7442983], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830], (13207 : ℚ) / 82, ⟨322, 18, (5 : ℚ) / 41⟩⟩,
  ⟨4, 6, 525, (25410000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 2502927, 4448490, 7442983], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830], (23485 : ℚ) / 138, ⟨340, 18, (25 : ℚ) / 69⟩⟩,
  ⟨4, 6, 600, (29040000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 4448490, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 901276776584873739984706024064412600], (14257 : ℚ) / 86, ⟨331, 18, (24 : ℚ) / 43⟩⟩,
  ⟨4, 6, 1029, (49803600 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 6733302, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 257197981378082038964283363750, 1362215733662114453204281248682464668], (25637 : ℚ) / 154, ⟨332, 18, (73 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 3992066, 7442983, 12067950], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891, 2113455486203871508472653286235063597], (13897 : ℚ) / 84, ⟨330, 18, (37 : ℚ) / 42⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 2299361, 4448490, 7442983, 12067950], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920, 3716839359812359166869754902364120640], (20301 : ℚ) / 124, ⟨327, 18, (27 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 1205236, 2502927, 4448490, 7442983, 12067950], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607, 6293469645307932439089565141992051969], (19781 : ℚ) / 123, ⟨321, 18, (79 : ℚ) / 123⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 595102, 1255489, 2502927, 4448490], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310], (29781 : ℚ) / 184, ⟨323, 18, (65 : ℚ) / 92⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 595102, 1255489, 2502927, 4448490], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310], (4420 : ℚ) / 27, ⟨327, 18, (11 : ℚ) / 27⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 2502927, 7442983], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 300345106780056719576335860720], (4057 : ℚ) / 25, ⟨324, 18, (14 : ℚ) / 25⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 3992066, 7442983], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891], (26515 : ℚ) / 162, ⟨327, 18, (28 : ℚ) / 81⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 2299361, 4448490, 7442983], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920], (11462 : ℚ) / 71, ⟨322, 18, (62 : ℚ) / 71⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 1205236, 2502927, 4448490, 7442983], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607], (13793 : ℚ) / 87, ⟨317, 18, (7 : ℚ) / 87⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 595102, 1255489, 2502927], [176167, 73802522145, 48738226191770115, 60797915404209328715370], (10033 : ℚ) / 66, ⟨304, 18, (1 : ℚ) / 33⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 595102, 1255489, 2502927], [176167, 73802522145, 48738226191770115, 60797915404209328715370], (25841 : ℚ) / 164, ⟨315, 18, (11 : ℚ) / 82⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684], [176167, 595102, 1255489, 4448490], [176167, 73802522145, 48738226191770115, 155621204968548168965115], (16693 : ℚ) / 106, ⟨314, 18, (51 : ℚ) / 53⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 595102, 2299361, 4448490], [176167, 73802522145, 125778612588315555, 268374872404033507189440], (24235 : ℚ) / 156, ⟨310, 18, (55 : ℚ) / 78⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 1205236, 2502927, 4448490], [176167, 181287998523, 233567763868873273, 454420799376016691637699], (14639 : ℚ) / 94, ⟨311, 18, (22 : ℚ) / 47⟩⟩,
  ⟨7, 3, 823543, (9964870300 : ℚ) / 729, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484], [176167, 595102, 1255489], [176167, 73802522145, 48738226191770115], (4916 : ℚ) / 33, ⟨297, 18, (31 : ℚ) / 33⟩⟩,
  ⟨7, 3, 1058841, (1423552900 : ℚ) / 81, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484], [176167, 595102, 1255489], [176167, 73802522145, 48738226191770115], (8119 : ℚ) / 54, ⟨300, 18, (19 : ℚ) / 27⟩⟩,
  ⟨7, 3, 4782969, (79388100 : ℚ), [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124], [176167, 595102, 2502927], [176167, 73802522145, 140802296811284625], (8863 : ℚ) / 58, ⟨305, 18, (18 : ℚ) / 29⟩⟩,
  ⟨7, 3, 5845851, (97029900 : ℚ), [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 1205236, 2502927], [176167, 181287998523, 233567763868873273], (3476 : ℚ) / 23, ⟨302, 18, (6 : ℚ) / 23⟩⟩
]

theorem cells_11_G_baseLcm_i3_ok_p1_p1 :
    ((cells_11_G_baseLcm_i3.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i3_ok_p1_p2 :
    ((cells_11_G_baseLcm_i3.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i3_ok_p1 :
    (cells_11_G_baseLcm_i3.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i3.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i3_ok_p1_p1 cells_11_G_baseLcm_i3_ok_p1_p2

theorem cells_11_G_baseLcm_i3_ok_p2_p1 :
    ((cells_11_G_baseLcm_i3.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i3_ok_p2_p2 :
    ((cells_11_G_baseLcm_i3.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i3_ok_p2 :
    (cells_11_G_baseLcm_i3.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i3.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i3_ok_p2_p1 cells_11_G_baseLcm_i3_ok_p2_p2

theorem cells_11_G_baseLcm_i3_ok :
    cells_11_G_baseLcm_i3.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i3 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i3_ok_p1 cells_11_G_baseLcm_i3_ok_p2

theorem schurSqrt_11_G_baseLcm_i4_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((2063 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (2063 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 5443) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i4_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((6629 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (6629 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 5443) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i4_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((2667 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (2667 : ℚ) / 50) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 9629) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i4_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((4323 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (4323 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 9629) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i4_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((3503 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (3503 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 9629) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i4_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((57 : ℚ) / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (57 : ℚ) / 2) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 8359) (R_hi_den := 20000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i4 : List CellRowHkz3 := [
  ⟨2, 8, 9, (108900 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 12032154, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 1626596905341539550884102979967691950392144, 12121507494000905274798693757515918281990982969504], (19439 : ℚ) / 110, ⟨353, 18, (24 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 18510412, 32492733], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 3912529143526799560613830168087138632798768, 54313702555573029699999906030813997206328718105856], (17813 : ℚ) / 104, ⟨342, 18, (29 : ℚ) / 52⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 1626596905341539550884102979967691950392144], (2919 : ℚ) / 17, ⟨343, 18, (7 : ℚ) / 17⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 4256149156962928791582230341962310343295792], (13941 : ℚ) / 82, ⟨340, 18, (1 : ℚ) / 41⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 4448490, 11098425, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 789023910898112510770318652654742480, 6569116545492723294137911487183932333881600], (21299 : ℚ) / 126, ⟨338, 18, (5 : ℚ) / 63⟩⟩,
  ⟨3, 7, 105, (726000 : ℚ) / 947, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 6717471, 12032154, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 257026592095830168993702607104, 1356213230894995910446915469629271232, 10106590506702748594380503576098324752765312], (26737 : ℚ) / 160, ⟨334, 18, (17 : ℚ) / 80⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 3982976, 7422431, 12032154, 19484220], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824, 2098979607480891334804510657471354752, 15641734567601695965791310517179928721317632], (191939 : ℚ) / 1158, ⟨331, 18, (290 : ℚ) / 579⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 2301364, 4448490, 7422431, 12032154, 19484220], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624, 3703786974386755913486985027020794152, 27600864983070414593195302562370741393118032], (30637 : ℚ) / 188, ⟨325, 18, (87 : ℚ) / 94⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 1205236, 2502927, 4448490, 7422431, 12032154, 19484220], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759, 6229674836924793962313427068383102757, 46423948043302801643561171199777395029945962], (2414 : ℚ) / 15, ⟨321, 18, (13 : ℚ) / 15⟩⟩,
  ⟨4, 6, 100, (2420000 : ℚ) / 2667, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 2502927, 4448490, 7422431], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328], (21595 : ℚ) / 134, ⟨322, 18, (21 : ℚ) / 67⟩⟩,
  ⟨4, 6, 525, (605000 : ℚ) / 127, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 2502927, 4448490, 7422431], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328], (19071 : ℚ) / 112, ⟨340, 18, (31 : ℚ) / 56⟩⟩,
  ⟨4, 6, 600, (4840000 : ℚ) / 889, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 4448490, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 899812137745289768377958255932768512], (8459 : ℚ) / 51, ⟨331, 18, (37 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1029, (1185800 : ℚ) / 127, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 6717471, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 257026592095830168993702607104, 1356213230894995910446915469629271232], (15991 : ℚ) / 96, ⟨333, 18, (7 : ℚ) / 48⟩⟩,
  ⟨4, 6, 1323, (1524600 : ℚ) / 127, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 3982976, 7422431, 12032154], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824, 2098979607480891334804510657471354752], (7781 : ℚ) / 47, ⟨331, 18, (5 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1701, (1960200 : ℚ) / 127, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 2301364, 4448490, 7422431, 12032154], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624, 3703786974386755913486985027020794152], (13924 : ℚ) / 85, ⟨327, 18, (53 : ℚ) / 85⟩⟩,
  ⟨4, 6, 1701, (1960200 : ℚ) / 127, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 1205236, 2502927, 4448490, 7422431, 12032154], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759, 6229674836924793962313427068383102757], (16739 : ℚ) / 104, ⟨321, 18, (47 : ℚ) / 52⟩⟩,
  ⟨5, 5, 3125, (13750000 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 598693, 1255489, 2502927, 4448490], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808], (26877 : ℚ) / 166, ⟨323, 18, (68 : ℚ) / 83⟩⟩,
  ⟨5, 5, 4375, (19250000 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 598693, 1255489, 2502927, 4448490], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808], (4094 : ℚ) / 25, ⟨327, 18, (13 : ℚ) / 25⟩⟩,
  ⟨5, 5, 8575, (37730000 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 2502927, 7422431], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 300019016985421174790249182464], (23055 : ℚ) / 142, ⟨324, 18, (51 : ℚ) / 71⟩⟩,
  ⟨5, 5, 16807, (73950800 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 3982976, 7422431], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824], (7697 : ℚ) / 47, ⟨327, 18, (25 : ℚ) / 47⟩⟩,
  ⟨5, 5, 19683, (28868400 : ℚ) / 131, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 2301364, 4448490, 7422431], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624], (7268 : ℚ) / 45, ⟨323, 18, (1 : ℚ) / 45⟩⟩,
  ⟨5, 5, 19683, (28868400 : ℚ) / 131, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 1205236, 2502927, 4448490, 7422431], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759], (24115 : ℚ) / 152, ⟨317, 18, (23 : ℚ) / 76⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 598693, 1255489, 2502927], [176167, 74435137842, 48888700794074232, 60985623141158371817616], (15058 : ℚ) / 99, ⟨304, 18, (20 : ℚ) / 99⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 598693, 1255489, 2502927], [176167, 74435137842, 48888700794074232, 60985623141158371817616], (11351 : ℚ) / 72, ⟨315, 18, (11 : ℚ) / 36⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684], [176167, 598693, 1255489, 4448490], [176167, 74435137842, 48888700794074232, 156101670524179816850232], (35295 : ℚ) / 224, ⟨315, 18, (15 : ℚ) / 112⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 598693, 2301364, 4448490], [176167, 74435137842, 126738550584575982, 270171057346893493501464], (6683 : ℚ) / 43, ⟨310, 18, (36 : ℚ) / 43⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 1205236, 2502927, 4448490], [176167, 181287998523, 233567763868873273, 454420799376016691637699], (7636 : ℚ) / 49, ⟨311, 18, (33 : ℚ) / 49⟩⟩,
  ⟨7, 3, 823543, (797189624 : ℚ) / 57, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484], [176167, 598693, 1255489], [176167, 74435137842, 48888700794074232], (20871 : ℚ) / 140, ⟨298, 18, (11 : ℚ) / 70⟩⟩,
  ⟨7, 3, 1058841, (341652696 : ℚ) / 19, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484], [176167, 598693, 1255489], [176167, 74435137842, 48888700794074232], (15347 : ℚ) / 102, ⟨300, 18, (47 : ℚ) / 51⟩⟩,
  ⟨7, 3, 4782969, (1543304664 : ℚ) / 19, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124], [176167, 598693, 2502927], [176167, 74435137842, 141741920273423028], (38072 : ℚ) / 249, ⟨305, 18, (199 : ℚ) / 249⟩⟩,
  ⟨7, 3, 5845851, (1886261256 : ℚ) / 19, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 1205236, 2502927], [176167, 181287998523, 233567763868873273], (5899 : ℚ) / 39, ⟨302, 18, (20 : ℚ) / 39⟩⟩
]

theorem cells_11_G_baseLcm_i4_ok_p1_p1 :
    ((cells_11_G_baseLcm_i4.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i4_ok_p1_p2 :
    ((cells_11_G_baseLcm_i4.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i4_ok_p1 :
    (cells_11_G_baseLcm_i4.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i4.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i4_ok_p1_p1 cells_11_G_baseLcm_i4_ok_p1_p2

theorem cells_11_G_baseLcm_i4_ok_p2_p1 :
    ((cells_11_G_baseLcm_i4.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i4_ok_p2_p2 :
    ((cells_11_G_baseLcm_i4.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i4_ok_p2 :
    (cells_11_G_baseLcm_i4.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i4.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i4_ok_p2_p1 cells_11_G_baseLcm_i4_ok_p2_p2

theorem cells_11_G_baseLcm_i4_ok :
    cells_11_G_baseLcm_i4.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i4 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i4_ok_p1 cells_11_G_baseLcm_i4_ok_p2

theorem schurSqrt_11_G_baseLcm_i5_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((2058 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (2058 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 5861) (R_hi_den := 10000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i5_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((6587 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (6587 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 5227) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i5_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((1323 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (1323 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 5227) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i5_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((213 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (213 : ℚ) / 5) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 9171) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i5_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((863 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (863 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 9171) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i5_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((1399 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (1399 : ℚ) / 50) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 9171) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i5 : List CellRowHkz3 := [
  ⟨2, 8, 9, (18150 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 12032154, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 1623317513365220604301859211726324487936000, 12097069248553506047817338768492544021515275776000], (24037 : ℚ) / 136, ⟨353, 18, (33 : ℚ) / 68⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 18510412, 32492733], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 3904641069574204810420828584341502324992000, 54204200367427946066437111560911154654991338349714], (20899 : ℚ) / 122, ⟨342, 18, (37 : ℚ) / 61⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 1623317513365220604301859211726324487936000], (42251 : ℚ) / 246, ⟨343, 18, (62 : ℚ) / 123⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 4247568308598145890228440650240643899648000], (14625 : ℚ) / 86, ⟨340, 18, (5 : ℚ) / 43⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 4436761, 11091884, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 784951686725855690084032940195660800, 6540310153669147237301673058281916901068800], (29085 : ℚ) / 172, ⟨338, 18, (17 : ℚ) / 86⟩⟩,
  ⟨3, 7, 105, (726000 : ℚ) / 941, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 6713838, 12032154, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 256362549118403608802435360000, 1353634057177926404053535446478471314, 10087370333937681306149613680497035811034724], (5516 : ℚ) / 33, ⟨334, 18, (10 : ℚ) / 33⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 3981082, 7422431, 12032154, 19484220], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307, 2099679634859298359046776093506453961, 15646951217827392085308272536032266343333426], (9947 : ℚ) / 60, ⟨331, 18, (17 : ℚ) / 30⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 2299199, 4436761, 7422431, 12032154, 19484220], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130, 3732615012750873496972213639138478990, 27815693427610350857087736204960128573093340], (10918 : ℚ) / 67, ⟨325, 18, (61 : ℚ) / 67⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 1202355, 2496413, 4436761, 7422431, 12032154, 19484220], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680, 6202603943081627317324431257714025640, 46222213955704530156104605144947928194972240], (20607 : ℚ) / 128, ⟨321, 18, (63 : ℚ) / 64⟩⟩,
  ⟨4, 6, 100, (1210000 : ℚ) / 1323, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 2496413, 4436761, 7422431], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000], (14509 : ℚ) / 90, ⟨322, 18, (19 : ℚ) / 45⟩⟩,
  ⟨4, 6, 525, (302500 : ℚ) / 63, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 2496413, 4436761, 7422431], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000], (29297 : ℚ) / 172, ⟨340, 18, (57 : ℚ) / 86⟩⟩,
  ⟨4, 6, 600, (2420000 : ℚ) / 441, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 4436761, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 895853697474225078555938516197452800], (11947 : ℚ) / 72, ⟨331, 18, (31 : ℚ) / 36⟩⟩,
  ⟨4, 6, 1029, (84700 : ℚ) / 9, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 6713838, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 256362549118403608802435360000, 1353634057177926404053535446478471314], (20995 : ℚ) / 126, ⟨333, 18, (16 : ℚ) / 63⟩⟩,
  ⟨4, 6, 1323, (12100 : ℚ), [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 3981082, 7422431, 12032154], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307, 2099679634859298359046776093506453961], (19209 : ℚ) / 116, ⟨331, 18, (11 : ℚ) / 58⟩⟩,
  ⟨4, 6, 1701, (108900 : ℚ) / 7, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 2299199, 4436761, 7422431, 12032154], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130, 3732615012750873496972213639138478990], (33254 : ℚ) / 203, ⟨327, 18, (127 : ℚ) / 203⟩⟩,
  ⟨4, 6, 1701, (108900 : ℚ) / 7, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 1202355, 2496413, 4436761, 7422431, 12032154], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680, 6202603943081627317324431257714025640], (24797 : ℚ) / 154, ⟨322, 18, (3 : ℚ) / 77⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 604113, 1252093, 2496413, 4436761], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600], (21063 : ℚ) / 130, ⟨324, 18, (3 : ℚ) / 65⟩⟩,
  ⟨5, 5, 4375, (10587500 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 604113, 1252093, 2496413, 4436761], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600], (27203 : ℚ) / 166, ⟨327, 18, (62 : ℚ) / 83⟩⟩,
  ⟨5, 5, 8575, (20751500 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 2496413, 7422431], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 299435444965385349644808153600], (11534 : ℚ) / 71, ⟨324, 18, (64 : ℚ) / 71⟩⟩,
  ⟨5, 5, 16807, (40672940 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 3981082, 7422431], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307], (9503 : ℚ) / 58, ⟨327, 18, (20 : ℚ) / 29⟩⟩,
  ⟨5, 5, 19683, (15877620 : ℚ) / 71, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 2299199, 4436761, 7422431], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130], (19709 : ℚ) / 122, ⟨323, 18, (6 : ℚ) / 61⟩⟩,
  ⟨5, 5, 19683, (15877620 : ℚ) / 71, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 1202355, 2496413, 4436761, 7422431], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680], (6509 : ℚ) / 41, ⟨317, 18, (21 : ℚ) / 41⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 604113, 1252093, 2496413], [176167, 75389962982, 48851188213076360, 60786510517295176275200], (57227 : ℚ) / 376, ⟨304, 18, (75 : ℚ) / 188⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 604113, 1252093, 2496413], [176167, 75389962982, 48851188213076360, 60786510517295176275200], (52689 : ℚ) / 334, ⟨315, 18, (84 : ℚ) / 167⟩⟩,
  ⟨6, 4, 151263, (1830282300 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164], [176167, 604113, 1252093, 4436761], [176167, 75389962982, 48851188213076360, 155574815864161465248480], (79779 : ℚ) / 506, ⟨315, 18, (84 : ℚ) / 253⟩⟩,
  ⟨6, 4, 177147, (2143478700 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 604113, 2299199, 4436761], [176167, 75389962982, 127792470791306452, 271204296122003639289239], (3576 : ℚ) / 23, ⟨310, 18, (22 : ℚ) / 23⟩⟩,
  ⟨6, 4, 321489, (3890016900 : ℚ) / 863, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 1202355, 2496413, 4436761], [176167, 180780461396, 232261801352180123, 450668721730099997302804], (4211 : ℚ) / 27, ⟨311, 18, (25 : ℚ) / 27⟩⟩,
  ⟨7, 3, 823543, (19929740600 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196], [176167, 604113, 1252093], [176167, 75389962982, 48851188213076360], (5669 : ℚ) / 38, ⟨298, 18, (7 : ℚ) / 19⟩⟩,
  ⟨7, 3, 1058841, (25623952200 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196], [176167, 604113, 1252093], [176167, 75389962982, 48851188213076360], (12497 : ℚ) / 83, ⟨301, 18, (11 : ℚ) / 83⟩⟩,
  ⟨7, 3, 4782969, (115747849800 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444], [176167, 604113, 2496413], [176167, 75389962982, 142660426950838600], (4436 : ℚ) / 29, ⟨305, 18, (27 : ℚ) / 29⟩⟩,
  ⟨7, 3, 5845851, (141469594200 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 1202355, 2496413], [176167, 180780461396, 232261801352180123], (15593 : ℚ) / 103, ⟨302, 18, (80 : ℚ) / 103⟩⟩
]

theorem cells_11_G_baseLcm_i5_ok_p1_p1 :
    ((cells_11_G_baseLcm_i5.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i5_ok_p1_p2 :
    ((cells_11_G_baseLcm_i5.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i5_ok_p1 :
    (cells_11_G_baseLcm_i5.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i5.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i5_ok_p1_p1 cells_11_G_baseLcm_i5_ok_p1_p2

theorem cells_11_G_baseLcm_i5_ok_p2_p1 :
    ((cells_11_G_baseLcm_i5.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i5_ok_p2_p2 :
    ((cells_11_G_baseLcm_i5.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i5_ok_p2 :
    (cells_11_G_baseLcm_i5.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i5.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i5_ok_p2_p1 cells_11_G_baseLcm_i5_ok_p2_p2

theorem cells_11_G_baseLcm_i5_ok :
    cells_11_G_baseLcm_i5.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i5 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i5_ok_p1 cells_11_G_baseLcm_i5_ok_p2

theorem schurSqrt_11_G_baseLcm_i6_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((823 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (823 : ℚ) / 10) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 11337) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i6_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((6549 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (6549 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 11337) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i6_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((5253 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (5253 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 5019) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i6_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((211 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (211 : ℚ) / 5) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 5019) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i6_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((3399 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (3399 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 1747) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i6_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((551 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (551 : ℚ) / 20) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 1747) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i6 : List CellRowHkz3 := [
  ⟨2, 8, 9, (43560 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 12032154, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 1626185090977626955397007235218833043148800, 12014969347397647124706508739972999590489276723200], (36417 : ℚ) / 206, ⟨353, 18, (58 : ℚ) / 103⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 18445665, 32372175], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 3878686320191805581886213724978278806937600, 53628977114101664681761025464811057479876843929600], (40099 : ℚ) / 234, ⟨342, 18, (85 : ℚ) / 117⟩⟩,
  ⟨3, 7, 39, (629200 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 1626185090977626955397007235218833043148800], (25079 : ℚ) / 146, ⟨343, 18, (40 : ℚ) / 73⟩⟩,
  ⟨3, 7, 75, (1210000 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 4221092611908670297634868261416775121920000], (30112 : ℚ) / 177, ⟨340, 18, (44 : ℚ) / 177⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6549, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 4436761, 11063743, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 784934880748545549401664187665100800, 6512515856618964280893774991554614756264228], (31801 : ℚ) / 188, ⟨338, 18, (29 : ℚ) / 94⟩⟩,
  ⟨3, 7, 105, (1694000 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 6713838, 12032154, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 257445662068172750785807040000, 1359353061695629200397018645064404114, 10043497175801392913752148040921000867638046], (13711 : ℚ) / 82, ⟨334, 18, (17 : ℚ) / 41⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6549, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 3972021, 7401943, 12032154, 19420593], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000, 2103880766188292153566371353311200000, 15544394704255459090803767195287249216800000], (12273 : ℚ) / 74, ⟨331, 18, (26 : ℚ) / 37⟩⟩,
  ⟨3, 7, 135, (2178000 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 2302245, 4436761, 7401943, 12032154, 19420593], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006, 3760247005010407439205069682913944266, 27782355621452089729712865842959019458740774], (3171219 : ℚ) / 19456, ⟨325, 20, (9619 : ℚ) / 9728⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6549, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 1202355, 2496413, 4436761, 7401943, 12032154, 19420593], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328, 6187419401398704772425868042765379208, 45715370814650844890077408056021395590176312], (9504 : ℚ) / 59, ⟨322, 18, (10 : ℚ) / 59⟩⟩,
  ⟨4, 6, 100, (4840000 : ℚ) / 5253, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 2496413, 4436761, 7401943], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800], (2419 : ℚ) / 15, ⟨322, 18, (8 : ℚ) / 15⟩⟩,
  ⟨4, 6, 525, (8470000 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 2496413, 4436761, 7401943], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800], (18061 : ℚ) / 106, ⟨340, 18, (41 : ℚ) / 53⟩⟩,
  ⟨4, 6, 600, (9680000 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 4436761, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 899638613579052670749151628802099200], (15931 : ℚ) / 96, ⟨331, 18, (43 : ℚ) / 48⟩⟩,
  ⟨4, 6, 1029, (16601200 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 6713838, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 257445662068172750785807040000, 1359353061695629200397018645064404114], (7499 : ℚ) / 45, ⟨333, 18, (13 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1323, (21344400 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 3972021, 7401943, 12032154], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000, 2103880766188292153566371353311200000], (29978 : ℚ) / 181, ⟨331, 18, (45 : ℚ) / 181⟩⟩,
  ⟨4, 6, 1701, (27442800 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 2302245, 4436761, 7401943, 12032154], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006, 3760247005010407439205069682913944266], (48161 : ℚ) / 294, ⟨327, 18, (92 : ℚ) / 147⟩⟩,
  ⟨4, 6, 1701, (27442800 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 1202355, 2496413, 4436761, 7401943, 12032154], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328, 6187419401398704772425868042765379208], (10953 : ℚ) / 68, ⟨322, 18, (5 : ℚ) / 34⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 609573, 1252093, 2496413, 4436761], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400], (9399 : ℚ) / 58, ⟨324, 18, (3 : ℚ) / 29⟩⟩,
  ⟨5, 5, 4375, (10587500 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 609573, 1252093, 2496413, 4436761], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400], (28519 : ℚ) / 174, ⟨327, 18, (70 : ℚ) / 87⟩⟩,
  ⟨5, 5, 8575, (20751500 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 2496413, 7401943], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 299449882012195468600461184000], (33963 : ℚ) / 209, ⟨325, 18, (1 : ℚ) / 209⟩⟩,
  ⟨5, 5, 16807, (40672940 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 3972021, 7401943], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000], (16391 : ℚ) / 100, ⟨327, 18, (41 : ℚ) / 50⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 2302245, 4436761, 7401943], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006], (8564 : ℚ) / 53, ⟨323, 18, (9 : ℚ) / 53⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 211, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 1202355, 2496413, 4436761, 7401943], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328], (25733 : ℚ) / 162, ⟨317, 18, (56 : ℚ) / 81⟩⟩,
  ⟨6, 4, 21875, (96250000 : ℚ) / 309, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 609573, 1252093, 2496413], [176167, 76351834802, 49057580896981040, 61043329061731447692800], (9897 : ℚ) / 65, ⟨304, 18, (34 : ℚ) / 65⟩⟩,
  ⟨6, 4, 60025, (264110000 : ℚ) / 309, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 609573, 1252093, 2496413], [176167, 76351834802, 49057580896981040, 61043329061731447692800], (11836 : ℚ) / 75, ⟨315, 18, (47 : ℚ) / 75⟩⟩,
  ⟨6, 4, 151263, (221852400 : ℚ) / 103, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164], [176167, 609573, 1252093, 4436761], [176167, 76351834802, 49057580896981040, 156232108040026814694720], (17981 : ℚ) / 114, ⟨315, 18, (26 : ℚ) / 57⟩⟩,
  ⟨6, 4, 177147, (259815600 : ℚ) / 103, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 609573, 2302245, 4436761], [176167, 76351834802, 129238612917970944, 273882470413173628101033], (8242 : ℚ) / 53, ⟨311, 18, (1 : ℚ) / 53⟩⟩,
  ⟨6, 4, 321489, (471517200 : ℚ) / 103, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 1202355, 2496413, 4436761], [176167, 180780461396, 232261801352180123, 450668721730099997302804], (16229 : ℚ) / 104, ⟨312, 18, (5 : ℚ) / 52⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 551, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196], [176167, 609573, 1252093], [176167, 76351834802, 49057580896981040], (18805 : ℚ) / 126, ⟨298, 18, (31 : ℚ) / 63⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 551, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196], [176167, 609573, 1252093], [176167, 76351834802, 49057580896981040], (22293 : ℚ) / 148, ⟨301, 18, (19 : ℚ) / 74⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 551, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444], [176167, 609573, 2496413], [176167, 76351834802, 144063695977805680], (46511 : ℚ) / 304, ⟨305, 18, (151 : ℚ) / 152⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 551, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 1202355, 2496413], [176167, 180780461396, 232261801352180123], (2878 : ℚ) / 19, ⟨302, 18, (18 : ℚ) / 19⟩⟩
]

theorem cells_11_G_baseLcm_i6_ok_p1_p1 :
    ((cells_11_G_baseLcm_i6.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i6_ok_p1_p2 :
    ((cells_11_G_baseLcm_i6.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i6_ok_p1 :
    (cells_11_G_baseLcm_i6.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i6.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i6_ok_p1_p1 cells_11_G_baseLcm_i6_ok_p1_p2

theorem cells_11_G_baseLcm_i6_ok_p2_p1 :
    ((cells_11_G_baseLcm_i6.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i6_ok_p2_p2 :
    ((cells_11_G_baseLcm_i6.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i6_ok_p2 :
    (cells_11_G_baseLcm_i6.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i6.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i6_ok_p2_p1 cells_11_G_baseLcm_i6_ok_p2_p2

theorem cells_11_G_baseLcm_i6_ok :
    cells_11_G_baseLcm_i6.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i6 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i6_ok_p1 cells_11_G_baseLcm_i6_ok_p2

theorem schurSqrt_11_G_baseLcm_i7_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((411 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (411 : ℚ) / 5) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 2741) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i7_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((6541 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (6541 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 2741) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i7_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((5209 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (5209 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 9639) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i7_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((837 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (837 : ℚ) / 20) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 9639) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i7_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((1681 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (1681 : ℚ) / 50) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 9639) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i7_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((2709 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (2709 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 8319) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i7 : List CellRowHkz3 := [
  ⟨2, 8, 9, (7260 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 11996482, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 1615710052447766373097207543280315407703244, 11995210773188039255941082591350365701799138516084], (13083 : ℚ) / 74, ⟨353, 18, (22 : ℚ) / 37⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 18445665, 32372175], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 3883621980755534199499414214198806764942312, 53697220432989614018524233656362668651548255972352], (25019 : ℚ) / 146, ⟨342, 18, (53 : ℚ) / 73⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 1615710052447766373097207543280315407703244], (8419 : ℚ) / 49, ⟨343, 18, (31 : ℚ) / 49⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 4226463987323069261143447349134692898415400], (21946 : ℚ) / 129, ⟨340, 18, (32 : ℚ) / 129⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 4425064, 11057219, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 783456647552981177894892434121159220, 6505325779449683240543373524403392455317228], (67836 : ℚ) / 401, ⟨338, 18, (134 : ℚ) / 401⟩⟩,
  ⟨3, 7, 105, (5082000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 6694437, 11996482, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 256662631590139038911103584973, 1351072387562885594056983203564307876, 10030511374301882130579983628397017309598236], (17391 : ℚ) / 104, ⟨334, 18, (23 : ℚ) / 52⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 3973915, 7401943, 11996482, 19420593], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103, 2102117967864036756634607998709258517, 15606357128517041789335316223905391957903387], (9121 : ℚ) / 55, ⟨331, 18, (37 : ℚ) / 55⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 2299114, 4425064, 7401943, 11996482, 19420593], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715, 3747394762966781504354968429179242385, 27821074681084075201078269019722334362144735], (21841 : ℚ) / 134, ⟨325, 18, (66 : ℚ) / 67⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 1199481, 2489916, 4425064, 7401943, 11996482, 19420593], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768, 6113072169225148412262488994166943952, 45384126335338285804110479428973744430426672], (15952 : ℚ) / 99, ⟨322, 18, (26 : ℚ) / 99⟩⟩,
  ⟨4, 6, 100, (4840000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 2489916, 4425064, 7401943], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596], (13711 : ℚ) / 85, ⟨322, 18, (52 : ℚ) / 85⟩⟩,
  ⟨4, 6, 525, (25410000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 2489916, 4425064, 7401943], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596], (29995 : ℚ) / 176, ⟨340, 18, (75 : ℚ) / 88⟩⟩,
  ⟨4, 6, 600, (29040000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 4425064, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 894411810867251691791671136119219032], (6309 : ℚ) / 38, ⟨332, 18, (1 : ℚ) / 19⟩⟩,
  ⟨4, 6, 1029, (49803600 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 6694437, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 256662631590139038911103584973, 1351072387562885594056983203564307876], (26009 : ℚ) / 156, ⟨333, 18, (35 : ℚ) / 78⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 3973915, 7401943, 11996482], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103, 2102117967864036756634607998709258517], (12757 : ℚ) / 77, ⟨331, 18, (27 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 2299114, 4425064, 7401943, 11996482], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715, 3747394762966781504354968429179242385], (14749 : ℚ) / 90, ⟨327, 18, (34 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 1199481, 2489916, 4425064, 7401943, 11996482], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768, 6113072169225148412262488994166943952], (16441 : ℚ) / 102, ⟨322, 18, (19 : ℚ) / 51⟩⟩,
  ⟨5, 5, 3125, (30250000 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 613236, 1255489, 2489916, 4425064], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524], (15887 : ℚ) / 98, ⟨324, 18, (11 : ℚ) / 49⟩⟩,
  ⟨5, 5, 4375, (42350000 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 613236, 1255489, 2489916, 4425064], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524], (21971 : ℚ) / 134, ⟨327, 18, (62 : ℚ) / 67⟩⟩,
  ⟨5, 5, 8575, (83006000 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 2489916, 7401943], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 299851939438955327583187575751], (15929 : ℚ) / 98, ⟨325, 18, (4 : ℚ) / 49⟩⟩,
  ⟨5, 5, 16807, (162691760 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 3973915, 7401943], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103], (21965 : ℚ) / 134, ⟨327, 18, (56 : ℚ) / 67⟩⟩,
  ⟨5, 5, 19683, (7056720 : ℚ) / 31, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 2299114, 4425064, 7401943], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715], (4525 : ℚ) / 28, ⟨323, 18, (3 : ℚ) / 14⟩⟩,
  ⟨5, 5, 19683, (7056720 : ℚ) / 31, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 1199481, 2489916, 4425064, 7401943], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768], (11283 : ℚ) / 71, ⟨317, 18, (59 : ℚ) / 71⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676], [176167, 613236, 1255489, 2489916], [176167, 76997134523, 49451640638800319, 61044440398832361382213], (39299 : ℚ) / 258, ⟨304, 18, (83 : ℚ) / 129⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676], [176167, 613236, 1255489, 2489916], [176167, 76997134523, 49451640638800319, 61044440398832361382213], (23681 : ℚ) / 150, ⟨315, 18, (56 : ℚ) / 75⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476], [176167, 613236, 1255489, 4425064], [176167, 76997134523, 49451640638800319, 156740683877725521094425], (11675 : ℚ) / 74, ⟨315, 18, (20 : ℚ) / 37⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 613236, 2299114, 4425064], [176167, 76997134523, 129807775155366194, 273984705929988333841085], (5756 : ℚ) / 37, ⟨311, 18, (5 : ℚ) / 37⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 1199481, 2489916, 4425064], [176167, 180274157438, 230962894067956204, 446947382529817312258192], (2030 : ℚ) / 13, ⟨312, 18, (4 : ℚ) / 13⟩⟩,
  ⟨7, 3, 823543, (5694211600 : ℚ) / 387, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484], [176167, 613236, 1255489], [176167, 76997134523, 49451640638800319], (11645 : ℚ) / 78, ⟨298, 18, (23 : ℚ) / 39⟩⟩,
  ⟨7, 3, 1058841, (813458800 : ℚ) / 43, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484], [176167, 613236, 1255489], [176167, 76997134523, 49451640638800319], (14465 : ℚ) / 96, ⟨301, 18, (17 : ℚ) / 48⟩⟩,
  ⟨7, 3, 4782969, (25721744400 : ℚ) / 301, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676], [176167, 613236, 2489916], [176167, 76997134523, 144498982416623640], (14695 : ℚ) / 96, ⟨306, 18, (7 : ℚ) / 48⟩⟩,
  ⟨7, 3, 5845851, (31437687600 : ℚ) / 301, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676], [176167, 1199481, 2489916], [176167, 180274157438, 230962894067956204], (10915 : ℚ) / 72, ⟨303, 18, (7 : ℚ) / 36⟩⟩
]

theorem cells_11_G_baseLcm_i7_ok_p1_p1 :
    ((cells_11_G_baseLcm_i7.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i7_ok_p1_p2 :
    ((cells_11_G_baseLcm_i7.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i7_ok_p1 :
    (cells_11_G_baseLcm_i7.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i7.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i7_ok_p1_p1 cells_11_G_baseLcm_i7_ok_p1_p2

theorem cells_11_G_baseLcm_i7_ok_p2_p1 :
    ((cells_11_G_baseLcm_i7.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i7_ok_p2_p2 :
    ((cells_11_G_baseLcm_i7.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i7_ok_p2 :
    (cells_11_G_baseLcm_i7.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i7.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i7_ok_p2_p1 cells_11_G_baseLcm_i7_ok_p2_p2

theorem cells_11_G_baseLcm_i7_ok :
    cells_11_G_baseLcm_i7.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i7 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i7_ok_p1 cells_11_G_baseLcm_i7_ok_p2

theorem schurSqrt_11_G_baseLcm_i8_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((2056 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (2056 : ℚ) / 25) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 12081) (R_hi_den := 20000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i8_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((6527 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (6527 : ℚ) / 100) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 2651) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i8_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((2597 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (2597 : ℚ) / 50) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 2651) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i8_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((2073 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (2073 : ℚ) / 50) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 1157) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i8_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((3331 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (3331 : ℚ) / 100) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 1157) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i8_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((669 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (669 : ℚ) / 25) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 1157) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i8 : List CellRowHkz3 := [
  ⟨2, 8, 9, (27225 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 11996482, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 1624247372379011305448003072881569222441600, 12058592784000114001900879541413859761590129417600], (11313 : ℚ) / 64, ⟨353, 18, (17 : ℚ) / 32⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 18434274, 32372175], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 3890043322233142334449033329796332433526400, 53829998648766874568828709183519902993636665127902], (21247 : ℚ) / 124, ⟨342, 18, (43 : ℚ) / 62⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 1624247372379011305448003072881569222441600], (33329 : ℚ) / 194, ⟨343, 18, (58 : ℚ) / 97⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 4237180600893927998601162998162429433180000], (6975 : ℚ) / 41, ⟨340, 18, (10 : ℚ) / 41⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 4425064, 11057219, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 789527745820656120479039818487658000, 6555736318684538999145747037467934341454922], (3721 : ℚ) / 22, ⟨338, 18, (3 : ℚ) / 11⟩⟩,
  ⟨3, 7, 105, (5082000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 6694437, 11996482, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 258651540693011141819957549700, 1361542007365405414508160491503471640, 10108238993843587357309593894736330340712040], (3511 : ℚ) / 21, ⟨334, 18, (8 : ℚ) / 21⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 3968683, 7381518, 11996482, 19420593], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313, 2120716468794791627212515234260035732, 15744434463860569262296333688337508138334252], (63667 : ℚ) / 384, ⟨331, 18, (115 : ℚ) / 192⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 2301167, 4425064, 7381518, 11996482, 19420593], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792, 3762427507767632583862117943595423488, 27932679447120266509809172308344163066919168], (9290 : ℚ) / 57, ⟨325, 18, (55 : ℚ) / 57⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 1199481, 2489916, 4425064, 7381518, 11996482, 19420593], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6098118254596598970211900839632557952, 45273106813251410977338845354425309449580672], (21595 : ℚ) / 134, ⟨322, 18, (21 : ℚ) / 67⟩⟩,
  ⟨4, 6, 100, (2420000 : ℚ) / 2597, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 2489916, 4425064, 7381518], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400], (6614 : ℚ) / 41, ⟨322, 18, (26 : ℚ) / 41⟩⟩,
  ⟨4, 6, 525, (1815000 : ℚ) / 371, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 2489916, 4425064, 7381518], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400], (42098 : ℚ) / 247, ⟨340, 18, (216 : ℚ) / 247⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 2597, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 4425064, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 901342713824683006112669366806744800], (347603 : ℚ) / 2094, ⟨331, 18, (1046 : ℚ) / 1047⟩⟩,
  ⟨4, 6, 1029, (508200 : ℚ) / 53, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 6694437, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 258651540693011141819957549700, 1361542007365405414508160491503471640], (7168 : ℚ) / 43, ⟨333, 18, (17 : ℚ) / 43⟩⟩,
  ⟨4, 6, 1323, (653400 : ℚ) / 53, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 3968683, 7381518, 11996482], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313, 2120716468794791627212515234260035732], (45883 : ℚ) / 277, ⟨331, 18, (79 : ℚ) / 277⟩⟩,
  ⟨4, 6, 1701, (5880600 : ℚ) / 371, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 2301167, 4425064, 7381518, 11996482], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792, 3762427507767632583862117943595423488], (6391 : ℚ) / 39, ⟨327, 18, (29 : ℚ) / 39⟩⟩,
  ⟨4, 6, 1701, (5880600 : ℚ) / 371, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 1199481, 2489916, 4425064, 7381518, 11996482], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6098118254596598970211900839632557952], (8222 : ℚ) / 51, ⟨322, 18, (22 : ℚ) / 51⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 616916, 1262306, 2489916, 4425064], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600], (5350 : ℚ) / 33, ⟨324, 18, (8 : ℚ) / 33⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 616916, 1262306, 2489916, 4425064], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600], (17381 : ℚ) / 106, ⟨327, 18, (50 : ℚ) / 53⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 2489916, 7381518], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 300919033049665987480806491400], (17883 : ℚ) / 110, ⟨325, 18, (8 : ℚ) / 55⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 3968683, 7381518], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313], (9017 : ℚ) / 55, ⟨327, 18, (49 : ℚ) / 55⟩⟩,
  ⟨5, 5, 19683, (158776200 : ℚ) / 691, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 2301167, 4425064, 7381518], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792], (9538 : ℚ) / 59, ⟨323, 18, (19 : ℚ) / 59⟩⟩,
  ⟨5, 5, 19683, (158776200 : ℚ) / 691, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 1199481, 2489916, 4425064, 7381518], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168], (31801 : ℚ) / 200, ⟨318, 18, (1 : ℚ) / 100⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676], [176167, 616916, 1262306, 2489916], [176167, 77645429083, 50111583475877370, 61517480990821818185700], (15233 : ℚ) / 100, ⟨304, 18, (33 : ℚ) / 50⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676], [176167, 616916, 1262306, 2489916], [176167, 77645429083, 50111583475877370, 61517480990821818185700], (17367 : ℚ) / 110, ⟨315, 18, (42 : ℚ) / 55⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476], [176167, 616916, 1262306, 4425064], [176167, 77645429083, 50111583475877370, 158490811530998958986460], (23033 : ℚ) / 146, ⟨315, 18, (38 : ℚ) / 73⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 616916, 2301167, 4425064], [176167, 77645429083, 130774391578471833, 275758366162771057366048], (52587 : ℚ) / 338, ⟨311, 18, (28 : ℚ) / 169⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 1199481, 2489916, 4425064], [176167, 180274157438, 230962894067956204, 446947382529817312258192], (19057 : ℚ) / 122, ⟨312, 18, (25 : ℚ) / 61⟩⟩,
  ⟨7, 3, 823543, (9964870300 : ℚ) / 669, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100], [176167, 616916, 1262306], [176167, 77645429083, 50111583475877370], (12391 : ℚ) / 83, ⟨298, 18, (48 : ℚ) / 83⟩⟩,
  ⟨7, 3, 1058841, (4270658700 : ℚ) / 223, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100], [176167, 616916, 1262306], [176167, 77645429083, 50111583475877370], (10547 : ℚ) / 70, ⟨301, 18, (12 : ℚ) / 35⟩⟩,
  ⟨7, 3, 4782969, (19291308300 : ℚ) / 223, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676], [176167, 616916, 2489916], [176167, 77645429083, 145429888672459000], (18985 : ℚ) / 124, ⟨306, 18, (13 : ℚ) / 62⟩⟩,
  ⟨7, 3, 5845851, (23578265700 : ℚ) / 223, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676], [176167, 1199481, 2489916], [176167, 180274157438, 230962894067956204], (23053 : ℚ) / 152, ⟨303, 18, (25 : ℚ) / 76⟩⟩
]

theorem cells_11_G_baseLcm_i8_ok_p1_p1 :
    ((cells_11_G_baseLcm_i8.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i8_ok_p1_p2 :
    ((cells_11_G_baseLcm_i8.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i8_ok_p1 :
    (cells_11_G_baseLcm_i8.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i8.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i8_ok_p1_p1 cells_11_G_baseLcm_i8_ok_p1_p2

theorem cells_11_G_baseLcm_i8_ok_p2_p1 :
    ((cells_11_G_baseLcm_i8.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i8_ok_p2_p2 :
    ((cells_11_G_baseLcm_i8.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i8_ok_p2 :
    (cells_11_G_baseLcm_i8.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i8.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i8_ok_p2_p1 cells_11_G_baseLcm_i8_ok_p2_p2

theorem cells_11_G_baseLcm_i8_ok :
    cells_11_G_baseLcm_i8.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i8 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i8_ok_p1 cells_11_G_baseLcm_i8_ok_p2

theorem schurSqrt_11_G_baseLcm_i9_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((8257 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (8257 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 2941) (R_hi_den := 5000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i9_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((6509 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (6509 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 641) (R_hi_den := 1250) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i9_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((5179 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (5179 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 641) (R_hi_den := 1250) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i9_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((4121 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (4121 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 641) (R_hi_den := 1250) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i9_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((1649 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (1649 : ℚ) / 50) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 1111) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i9_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((2649 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (2649 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 1111) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i9 : List CellRowHkz3 := [
  ⟨2, 8, 9, (435600 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 11960934, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 1624084610445610284383144153544821331640320, 12012192642969710662228783355701258842891324211200], (3005 : ℚ) / 17, ⟨353, 18, (9 : ℚ) / 17⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 18381206, 32252187], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 3901026681241287993448478615617609027829760, 53722801894444165759679343258223138636661951223849], (22959 : ℚ) / 134, ⟨342, 18, (45 : ℚ) / 67⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 1624084610445610284383144153544821331640320], (4639 : ℚ) / 27, ⟨343, 18, (17 : ℚ) / 27⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 4247168567651007361702344539729710156523520], (47975 : ℚ) / 282, ⟨340, 18, (35 : ℚ) / 141⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 4425064, 11029191, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 792214603983778697076409032015221760, 6550245426031319237746331299659894544896000], (18438 : ℚ) / 109, ⟨338, 18, (34 : ℚ) / 109⟩⟩,
  ⟨3, 7, 105, (5082000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 6678715, 11960934, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 259658631288593879520401821440, 1361732279286477578110467588912069903, 10071760031302384813814779770856508942510355], (27425 : ℚ) / 164, ⟨334, 18, (37 : ℚ) / 82⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 3972504, 7381518, 11960934, 19357219], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709, 2127631194554218405147880930933029944, 15736566689813447276719194511246005379358040], (20893 : ℚ) / 126, ⟨331, 18, (40 : ℚ) / 63⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 2303230, 4425064, 7381518, 11960934, 19357219], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776, 3757469269868621776147473564436794816, 27791313598690239213592916512540398945658560], (19237 : ℚ) / 118, ⟨326, 18, (3 : ℚ) / 59⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 1199481, 2489916, 4425064, 7381518, 11960934, 19357219], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6051145860507631017223948463179077888, 44755999360884683678228231658984466096846080], (26765 : ℚ) / 166, ⟨322, 18, (39 : ℚ) / 83⟩⟩,
  ⟨4, 6, 100, (4840000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 2489916, 4425064, 7381518], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520], (21613 : ℚ) / 134, ⟨322, 18, (39 : ℚ) / 67⟩⟩,
  ⟨4, 6, 525, (25410000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 2489916, 4425064, 7381518], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520], (21131 : ℚ) / 124, ⟨340, 18, (51 : ℚ) / 62⟩⟩,
  ⟨4, 6, 600, (29040000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 4425064, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 903984170462384864787911942349465600], (249331 : ℚ) / 1502, ⟨331, 18, (750 : ℚ) / 751⟩⟩,
  ⟨4, 6, 1029, (49803600 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 6678715, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 259658631288593879520401821440, 1361732279286477578110467588912069903], (15671 : ℚ) / 94, ⟨333, 18, (20 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 3972504, 7381518, 11960934], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709, 2127631194554218405147880930933029944], (10601 : ℚ) / 64, ⟨331, 18, (9 : ℚ) / 32⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 2303230, 4425064, 7381518, 11960934], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776, 3757469269868621776147473564436794816], (32779 : ℚ) / 200, ⟨327, 18, (79 : ℚ) / 100⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 1199481, 2489916, 4425064, 7381518, 11960934], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6051145860507631017223948463179077888], (9999 : ℚ) / 62, ⟨322, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 620615, 1269156, 2489916, 4425064], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880], (12969 : ℚ) / 80, ⟨324, 18, (9 : ℚ) / 40⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 620615, 1269156, 2489916, 4425064], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880], (31153 : ℚ) / 190, ⟨327, 18, (88 : ℚ) / 95⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 2489916, 7381518], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 303224547209963619225882309120], (15281 : ℚ) / 94, ⟨325, 18, (6 : ℚ) / 47⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 3972504, 7381518], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709], (18031 : ℚ) / 110, ⟨327, 18, (46 : ℚ) / 55⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 2303230, 4425064, 7381518], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776], (13741 : ℚ) / 85, ⟨323, 18, (27 : ℚ) / 85⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 1199481, 2489916, 4425064, 7381518], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168], (29263 : ℚ) / 184, ⟨318, 18, (7 : ℚ) / 92⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676], [176167, 620615, 1269156, 2489916], [176167, 78297070816, 50778860604079456, 61988801871036036706560], (5332 : ℚ) / 35, ⟨304, 18, (24 : ℚ) / 35⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676], [176167, 620615, 1269156, 2489916], [176167, 78297070816, 50778860604079456, 61988801871036036706560], (3000 : ℚ) / 19, ⟨315, 18, (15 : ℚ) / 19⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476], [176167, 620615, 1269156, 4425064], [176167, 78297070816, 50778860604079456, 160253412411299187826048], (18615 : ℚ) / 118, ⟨315, 18, (30 : ℚ) / 59⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 620615, 2303230, 4425064], [176167, 78297070816, 131743825811063840, 277532734099904845481244], (12137 : ℚ) / 78, ⟨311, 18, (8 : ℚ) / 39⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 1199481, 2489916, 4425064], [176167, 180274157438, 230962894067956204, 446947382529817312258192], (16251 : ℚ) / 104, ⟨312, 18, (27 : ℚ) / 52⟩⟩,
  ⟨7, 3, 823543, (39859481200 : ℚ) / 2649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556], [176167, 620615, 1269156], [176167, 78297070816, 50778860604079456], (23585 : ℚ) / 158, ⟨298, 18, (43 : ℚ) / 79⟩⟩,
  ⟨7, 3, 1058841, (17082634800 : ℚ) / 883, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556], [176167, 620615, 1269156], [176167, 78297070816, 50778860604079456], (8286 : ℚ) / 55, ⟨301, 18, (17 : ℚ) / 55⟩⟩,
  ⟨7, 3, 4782969, (77165233200 : ℚ) / 883, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676], [176167, 620615, 2489916], [176167, 78297070816, 146360792773419616], (26797 : ℚ) / 175, ⟨306, 18, (44 : ℚ) / 175⟩⟩,
  ⟨7, 3, 5845851, (94313062800 : ℚ) / 883, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676], [176167, 1199481, 2489916], [176167, 180274157438, 230962894067956204], (17903 : ℚ) / 118, ⟨303, 18, (26 : ℚ) / 59⟩⟩
]

theorem cells_11_G_baseLcm_i9_ok_p1_p1 :
    ((cells_11_G_baseLcm_i9.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i9_ok_p1_p2 :
    ((cells_11_G_baseLcm_i9.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i9_ok_p1 :
    (cells_11_G_baseLcm_i9.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i9.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i9_ok_p1_p1 cells_11_G_baseLcm_i9_ok_p1_p2

theorem cells_11_G_baseLcm_i9_ok_p2_p1 :
    ((cells_11_G_baseLcm_i9.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i9_ok_p2_p2 :
    ((cells_11_G_baseLcm_i9.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i9_ok_p2 :
    (cells_11_G_baseLcm_i9.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i9.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i9_ok_p2_p1 cells_11_G_baseLcm_i9_ok_p2_p2

theorem cells_11_G_baseLcm_i9_ok :
    cells_11_G_baseLcm_i9.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i9 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i9_ok_p1 cells_11_G_baseLcm_i9_ok_p2

theorem schurSqrt_11_G_baseLcm_i10_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((8283 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (8283 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 358) (R_hi_den := 625) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i10_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((3257 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (3257 : ℚ) / 50) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 358) (R_hi_den := 625) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i10_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((258 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (258 : ℚ) / 5) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 9919) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i10_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((2053 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (2053 : ℚ) / 50) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 9919) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i10_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((3267 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (3267 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 9919) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i10_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((131 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (131 : ℚ) / 5) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 1707) (R_hi_den := 4000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i10 : List CellRowHkz3 := [
  ⟨2, 8, 9, (13200 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 11960934, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 1629692300266369013049419493669219979896000, 12053668715075641135682225659733246699005086360000], (12371 : ℚ) / 70, ⟨353, 18, (16 : ℚ) / 35⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 18381206, 32252187], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 3914496267413219510175870244476456164328000, 53908297654571745242312685970472198449845840279428], (26894 : ℚ) / 157, ⟨342, 18, (94 : ℚ) / 157⟩⟩,
  ⟨3, 7, 39, (943800 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 1629692300266369013049419493669219979896000], (4123 : ℚ) / 24, ⟨343, 18, (7 : ℚ) / 12⟩⟩,
  ⟨3, 7, 75, (1815000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 4261833323286693249956969639743140038481000], (15139 : ℚ) / 89, ⟨340, 18, (18 : ℚ) / 89⟩⟩,
  ⟨3, 7, 97, (2347400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 4413400, 11022685, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 792444459546832138697090709643657500, 6557264728504762975741428309359849091134571], (15054 : ℚ) / 89, ⟨338, 18, (26 : ℚ) / 89⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 6675101, 11960934, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 260406362178951769962496135800, 1366587931904027624968672208969521542, 10107673821922780962141415729118137638271470], (17389 : ℚ) / 104, ⟨334, 18, (21 : ℚ) / 52⟩⟩,
  ⟨3, 7, 127, (3073400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 3976343, 7381518, 11960934, 19357219], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724, 2151048250253116392852650929703465184, 15909765907623370979710169281601793988441440], (26189 : ℚ) / 158, ⟨331, 18, (40 : ℚ) / 79⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 2300144, 4413400, 7381518, 11960934, 19357219], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078, 3773146953026961834738491336778506448, 27907270211469022413848782396844815563745680], (91605 : ℚ) / 562, ⟨325, 18, (280 : ℚ) / 281⟩⟩,
  ⟨3, 7, 157, (3799400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 1196615, 2483435, 4413400, 7381518, 11960934, 19357219], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990, 6024853669027517720561374329437637840, 44561534819423193903822284532204659191424400], (17093 : ℚ) / 106, ⟨322, 18, (27 : ℚ) / 53⟩⟩,
  ⟨4, 6, 100, (121000 : ℚ) / 129, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 2483435, 4413400, 7381518], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000], (10484 : ℚ) / 65, ⟨322, 18, (38 : ℚ) / 65⟩⟩,
  ⟨4, 6, 525, (211750 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 2483435, 4413400, 7381518], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000], (13633 : ℚ) / 80, ⟨340, 18, (33 : ℚ) / 40⟩⟩,
  ⟨4, 6, 600, (242000 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 4413400, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 904939263708758233168793270697153000], (11953 : ℚ) / 72, ⟨332, 18, (1 : ℚ) / 36⟩⟩,
  ⟨4, 6, 1029, (415030 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 6675101, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 260406362178951769962496135800, 1366587931904027624968672208969521542], (27341 : ℚ) / 164, ⟨333, 18, (35 : ℚ) / 82⟩⟩,
  ⟨4, 6, 1323, (533610 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 3976343, 7381518, 11960934], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724, 2151048250253116392852650929703465184], (39413 : ℚ) / 238, ⟨331, 18, (24 : ℚ) / 119⟩⟩,
  ⟨4, 6, 1701, (686070 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 2300144, 4413400, 7381518, 11960934], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078, 3773146953026961834738491336778506448], (16717 : ℚ) / 102, ⟨327, 18, (40 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1701, (686070 : ℚ) / 43, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 1196615, 2483435, 4413400, 7381518, 11960934], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990, 6024853669027517720561374329437637840], (3549 : ℚ) / 22, ⟨322, 18, (7 : ℚ) / 11⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 624332, 1276040, 2483435, 4413400], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500], (5999 : ℚ) / 37, ⟨324, 18, (10 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 624332, 1276040, 2483435, 4413400], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500], (11643 : ℚ) / 71, ⟨327, 18, (69 : ℚ) / 71⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 2483435, 7381518], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 304292368638285259911742242900], (13818 : ℚ) / 85, ⟨325, 18, (11 : ℚ) / 85⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 3976343, 7381518], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724], (6719 : ℚ) / 41, ⟨327, 18, (31 : ℚ) / 41⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 2300144, 4413400, 7381518], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078], (35241 : ℚ) / 218, ⟨323, 18, (34 : ℚ) / 109⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 1196615, 2483435, 4413400, 7381518], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990], (21317 : ℚ) / 134, ⟨318, 18, (11 : ℚ) / 67⟩⟩,
  ⟨6, 4, 21875, (8750000 : ℚ) / 27, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676], [176167, 624332, 1276040, 2483435], [176167, 78951883555, 51453574127861940, 62124788134109867046300], (19505 : ℚ) / 128, ⟨304, 18, (49 : ℚ) / 64⟩⟩,
  ⟨6, 4, 60025, (24010000 : ℚ) / 27, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676], [176167, 624332, 1276040, 2483435], [176167, 78951883555, 51453574127861940, 62124788134109867046300], (9634 : ℚ) / 61, ⟨315, 18, (53 : ℚ) / 61⟩⟩,
  ⟨6, 4, 151263, (6722800 : ℚ) / 3, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524], [176167, 624332, 1276040, 4413400], [176167, 78951883555, 51453574127861940, 161428385325788936078400], (7415 : ℚ) / 47, ⟨315, 18, (25 : ℚ) / 47⟩⟩,
  ⟨6, 4, 177147, (2624400 : ℚ), [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 624332, 2300144, 4413400], [176167, 78951883555, 132308513884071660, 277595524612258552721221], (7627 : ℚ) / 49, ⟨311, 18, (15 : ℚ) / 49⟩⟩,
  ⟨6, 4, 321489, (4762800 : ℚ), [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 1196615, 2483435, 4413400], [176167, 179769262816, 229670814340947577, 443256633199526890444805], (2189 : ℚ) / 14, ⟨312, 18, (5 : ℚ) / 7⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 131, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196], [176167, 624332, 1276040], [176167, 78951883555, 51453574127861940], (10896 : ℚ) / 73, ⟨298, 18, (38 : ℚ) / 73⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 131, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196], [176167, 624332, 1276040], [176167, 78951883555, 51453574127861940], (20638 : ℚ) / 137, ⟨301, 18, (39 : ℚ) / 137⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 131, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676], [176167, 624332, 2483435], [176167, 78951883555, 146779683572751165], (13479 : ℚ) / 88, ⟨306, 18, (15 : ℚ) / 44⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 131, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676], [176167, 1196615, 2483435], [176167, 179769262816, 229670814340947577], (10475 : ℚ) / 69, ⟨303, 18, (43 : ℚ) / 69⟩⟩
]

theorem cells_11_G_baseLcm_i10_ok_p1_p1 :
    ((cells_11_G_baseLcm_i10.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i10_ok_p1_p2 :
    ((cells_11_G_baseLcm_i10.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i10_ok_p1 :
    (cells_11_G_baseLcm_i10.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i10.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i10_ok_p1_p1 cells_11_G_baseLcm_i10_ok_p1_p2

theorem cells_11_G_baseLcm_i10_ok_p2_p1 :
    ((cells_11_G_baseLcm_i10.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i10_ok_p2_p2 :
    ((cells_11_G_baseLcm_i10.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i10_ok_p2 :
    (cells_11_G_baseLcm_i10.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i10.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i10_ok_p2_p1 cells_11_G_baseLcm_i10_ok_p2_p2

theorem cells_11_G_baseLcm_i10_ok :
    cells_11_G_baseLcm_i10.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i10 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i10_ok_p1 cells_11_G_baseLcm_i10_ok_p2

theorem schurSqrt_11_G_baseLcm_i11_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((8303 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (8303 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 2789) (R_hi_den := 5000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i11_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((6529 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (6529 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 2789) (R_hi_den := 5000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i11_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((5137 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (5137 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 9593) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i11_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((4087 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (4087 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 9593) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i11_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((813 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (813 : ℚ) / 25) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 9593) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i11_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((259 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (259 : ℚ) / 10) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 2049) (R_hi_den := 5000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i11 : List CellRowHkz3 := [
  ⟨2, 8, 9, (435600 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 11960934, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 1637824266218747463506768585226983387920000, 12010435585186001243226612652286031635876366800000], (23329 : ℚ) / 132, ⟨353, 18, (31 : ℚ) / 66⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 18317031, 32132763], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 3901013903857820935433670554029711135000000, 53508645599630249123243117235951782554201795680000], (27755 : ℚ) / 162, ⟨342, 18, (53 : ℚ) / 81⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 1637824266218747463506768585226983387920000], (49121 : ℚ) / 286, ⟨343, 18, (72 : ℚ) / 143⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 4248914537354876477391050098875257638520000], (34021 : ℚ) / 200, ⟨340, 18, (21 : ℚ) / 100⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 4413400, 10994769, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 794978052297765193510516590273110000, 6550443842753899477508967798251735096617959], (19451 : ℚ) / 115, ⟨338, 18, (32 : ℚ) / 115⟩⟩,
  ⟨3, 7, 105, (5082000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 6675101, 11960934, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 262347019404651414695793756000, 1376772317271620800279146529592905959, 10096098569985145145879027560682162226830235], (14546 : ℚ) / 87, ⟨334, 18, (34 : ℚ) / 87⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 3971196, 7361156, 11960934, 19294099], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877, 2169737156070976445519052555823767306, 15911040572099221986104723035527396576503490], (8287 : ℚ) / 50, ⟨331, 18, (12 : ℚ) / 25⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 2302227, 4413400, 7361156, 11960934, 19294099], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176, 3787814058256091886162366094901386928, 27776665478511534056389847364317529071867120], (14182 : ℚ) / 87, ⟨326, 18, (2 : ℚ) / 87⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 1196615, 2483435, 4413400, 7361156, 11960934, 19294099], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580, 6010126972294229184543436051181117240, 44073252758784011158072466230259577605264600], (12259 : ℚ) / 76, ⟨322, 18, (23 : ℚ) / 38⟩⟩,
  ⟨4, 6, 100, (440000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 2483435, 4413400, 7361156], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000], (13873 : ℚ) / 86, ⟨322, 18, (27 : ℚ) / 43⟩⟩,
  ⟨4, 6, 525, (2310000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 2483435, 4413400, 7361156], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000], (12953 : ℚ) / 76, ⟨340, 18, (33 : ℚ) / 38⟩⟩,
  ⟨4, 6, 600, (2640000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 4413400, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 911683249939512724789812472549460000], (66067 : ℚ) / 398, ⟨331, 18, (198 : ℚ) / 199⟩⟩,
  ⟨4, 6, 1029, (4527600 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 6675101, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 262347019404651414695793756000, 1376772317271620800279146529592905959], (12669 : ℚ) / 76, ⟨333, 18, (15 : ℚ) / 38⟩⟩,
  ⟨4, 6, 1323, (5821200 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 3971196, 7361156, 11960934], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877, 2169737156070976445519052555823767306], (7451 : ℚ) / 45, ⟨331, 18, (7 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 2302227, 4413400, 7361156, 11960934], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176, 3787814058256091886162366094901386928], (14095 : ℚ) / 86, ⟨327, 18, (34 : ℚ) / 43⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 467, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 1196615, 2483435, 4413400, 7361156, 11960934], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580, 6010126972294229184543436051181117240], (25817 : ℚ) / 160, ⟨322, 18, (57 : ℚ) / 80⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 628067, 1282957, 2483435, 4413400], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000], (4053 : ℚ) / 25, ⟨324, 18, (6 : ℚ) / 25⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 628067, 1282957, 2483435, 4413400], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000], (5575 : ℚ) / 34, ⟨327, 18, (16 : ℚ) / 17⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 2483435, 7361156], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 305285670622963686310259886000], (24711 : ℚ) / 152, ⟨325, 18, (11 : ℚ) / 76⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 3971196, 7361156], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877], (15077 : ℚ) / 92, ⟨327, 18, (35 : ℚ) / 46⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 2302227, 4413400, 7361156], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176], (21019 : ℚ) / 130, ⟨323, 18, (24 : ℚ) / 65⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 1196615, 2483435, 4413400, 7361156], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580], (8753 : ℚ) / 55, ⟨318, 18, (16 : ℚ) / 55⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 813, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676], [176167, 628067, 1282957, 2483435], [176167, 79609867300, 52135705996097000, 62587768062782534366000], (7466 : ℚ) / 49, ⟨304, 18, (36 : ℚ) / 49⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 813, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676], [176167, 628067, 1282957, 2483435], [176167, 79609867300, 52135705996097000, 62587768062782534366000], (5843 : ℚ) / 37, ⟨315, 18, (31 : ℚ) / 37⟩⟩,
  ⟨6, 4, 151263, (610094100 : ℚ) / 271, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524], [176167, 628067, 1282957, 4413400], [176167, 79609867300, 52135705996097000, 163207855885539880971000], (41641 : ℚ) / 264, ⟨315, 18, (61 : ℚ) / 132⟩⟩,
  ⟨6, 4, 177147, (714492900 : ℚ) / 271, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 628067, 2302227, 4413400], [176167, 79609867300, 133279655438968000, 279357443592830103190946], (24903 : ℚ) / 160, ⟨311, 18, (23 : ℚ) / 80⟩⟩,
  ⟨6, 4, 321489, (1296672300 : ℚ) / 271, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 1196615, 2483435, 4413400], [176167, 179769262816, 229670814340947577, 443256633199526890444805], (5317 : ℚ) / 34, ⟨312, 18, (13 : ℚ) / 17⟩⟩,
  ⟨7, 3, 823543, (569421160 : ℚ) / 37, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676], [176167, 628067, 1282957], [176167, 79609867300, 52135705996097000], (30298 : ℚ) / 203, ⟨298, 18, (102 : ℚ) / 203⟩⟩,
  ⟨7, 3, 1058841, (732112920 : ℚ) / 37, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676], [176167, 628067, 1282957], [176167, 79609867300, 52135705996097000], (4519 : ℚ) / 30, ⟨301, 18, (4 : ℚ) / 15⟩⟩,
  ⟨7, 3, 4782969, (23149569960 : ℚ) / 259, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676], [176167, 628067, 2483435], [176167, 79609867300, 147705600272666400], (33091 : ℚ) / 216, ⟨306, 18, (43 : ℚ) / 108⟩⟩,
  ⟨7, 3, 5845851, (28293918840 : ℚ) / 259, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676], [176167, 1196615, 2483435], [176167, 179769262816, 229670814340947577], (1215 : ℚ) / 8, ⟨303, 18, (3 : ℚ) / 4⟩⟩
]

theorem cells_11_G_baseLcm_i11_ok_p1_p1 :
    ((cells_11_G_baseLcm_i11.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i11_ok_p1_p2 :
    ((cells_11_G_baseLcm_i11.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i11_ok_p1 :
    (cells_11_G_baseLcm_i11.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i11.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i11_ok_p1_p1 cells_11_G_baseLcm_i11_ok_p1_p2

theorem cells_11_G_baseLcm_i11_ok_p2_p1 :
    ((cells_11_G_baseLcm_i11.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i11_ok_p2_p2 :
    ((cells_11_G_baseLcm_i11.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i11_ok_p2 :
    (cells_11_G_baseLcm_i11.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i11.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i11_ok_p2_p1 cells_11_G_baseLcm_i11_ok_p2_p2

theorem cells_11_G_baseLcm_i11_ok :
    cells_11_G_baseLcm_i11.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i11 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i11_ok_p1 cells_11_G_baseLcm_i11_ok_p2

theorem schurSqrt_11_G_baseLcm_i12_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((4121 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (4121 : ℚ) / 50) (e_min_num := 11523) (e_min_den := 10000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i12_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((6439 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (6439 : ℚ) / 100) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i12_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((5063 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (5063 : ℚ) / 100) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i12_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((1991 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (1991 : ℚ) / 50) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i12_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((3131 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (3131 : ℚ) / 100) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i12_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((618 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (618 : ℚ) / 25) (e_min_num := 4231) (e_min_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i12 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 11925511, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 1630193435078596096239940395010353280789824, 11909736782522401072222057342635038170531832993280], (12908 : ℚ) / 73, ⟨353, 18, (47 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 18253141, 32013902], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 3880147496084372544462801714900439147711104, 53010663756746549615441506041617388322644140419200], (23313 : ℚ) / 136, ⟨342, 18, (57 : ℚ) / 68⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 1630193435078596096239940395010353280789824], (7046 : ℚ) / 41, ⟨343, 18, (29 : ℚ) / 41⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 4227932933527639594881726087591524765166144], (15489 : ℚ) / 91, ⟨340, 18, (38 : ℚ) / 91⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 4401768, 10960476, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 793483925582217643560999405490856832, 6515621574624303693569941735780226557250688], (15909 : ℚ) / 94, ⟨338, 18, (23 : ℚ) / 47⟩⟩,
  ⟨3, 7, 105, (5082000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 6655829, 11925511, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 262659139916993862408016715456, 1374198537417894740490622451828231314, 10039509738784661963497150258770546075316080], (23757 : ℚ) / 142, ⟨334, 18, (43 : ℚ) / 71⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 3968041, 7340857, 11925511, 19231231], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787, 2180606127283142567448965003397604698, 15930897796215000317863252604621948594272560], (3482 : ℚ) / 21, ⟨331, 18, (13 : ℚ) / 21⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 2299176, 4401768, 7340857, 11925511, 19231231], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871, 3764737534479360213327818595276605634, 27504118300396551497713310867884203312426480], (26429 : ℚ) / 162, ⟨326, 18, (23 : ℚ) / 81⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 1193756, 2476971, 4401768, 7340857, 11925511, 19231231], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054, 5923429283440499887711818128798351316, 43274915784616928839653983939924691176327520], (15825 : ℚ) / 98, ⟨322, 18, (47 : ℚ) / 49⟩⟩,
  ⟨4, 6, 100, (4840000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 2476971, 4401768, 7340857], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856], (24533 : ℚ) / 152, ⟨322, 18, (61 : ℚ) / 76⟩⟩,
  ⟨4, 6, 525, (25410000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 2476971, 4401768, 7340857], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856], (23873 : ℚ) / 140, ⟨341, 18, (3 : ℚ) / 70⟩⟩,
  ⟨4, 6, 600, (29040000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 4401768, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 910235541925594327452687991303469472], (9633 : ℚ) / 58, ⟨332, 18, (5 : ℚ) / 29⟩⟩,
  ⟨4, 6, 1029, (49803600 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 6655829, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 262659139916993862408016715456, 1374198537417894740490622451828231314], (7839 : ℚ) / 47, ⟨333, 18, (27 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 3968041, 7340857, 11925511], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787, 2180606127283142567448965003397604698], (16563 : ℚ) / 100, ⟨331, 18, (13 : ℚ) / 50⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 2299176, 4401768, 7340857, 11925511], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871, 3764737534479360213327818595276605634], (18369 : ℚ) / 112, ⟨328, 18, (1 : ℚ) / 56⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 1193756, 2476971, 4401768, 7340857, 11925511], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054, 5923429283440499887711818128798351316], (5007 : ℚ) / 31, ⟨323, 18, (1 : ℚ) / 31⟩⟩,
  ⟨5, 5, 3125, (6875000 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 631821, 1293397, 2476971, 4401768], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504], (8924 : ℚ) / 55, ⟨324, 18, (28 : ℚ) / 55⟩⟩,
  ⟨5, 5, 4375, (9625000 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 631821, 1293397, 2476971, 4401768], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504], (26585 : ℚ) / 162, ⟨328, 18, (17 : ℚ) / 81⟩⟩,
  ⟨5, 5, 8575, (18865000 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 2476971, 7340857], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 305716086407891249104965708352], (17247 : ℚ) / 106, ⟨325, 18, (22 : ℚ) / 53⟩⟩,
  ⟨5, 5, 16807, (36975400 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 3968041, 7340857], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787], (22301 : ℚ) / 136, ⟨327, 18, (65 : ℚ) / 68⟩⟩,
  ⟨5, 5, 19683, (43302600 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 2299176, 4401768, 7340857], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871], (21687 : ℚ) / 134, ⟨323, 18, (46 : ℚ) / 67⟩⟩,
  ⟨5, 5, 19683, (43302600 : ℚ) / 181, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 1193756, 2476971, 4401768, 7340857], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054], (27727 : ℚ) / 174, ⟨318, 18, (61 : ℚ) / 87⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900], [176167, 631821, 1293397, 2476971], [176167, 80271198218, 53105498232271568, 62854286964762588824032], (26239 : ℚ) / 172, ⟨305, 18, (9 : ℚ) / 86⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900], [176167, 631821, 1293397, 2476971], [176167, 80271198218, 53105498232271568, 62854286964762588824032], (7589 : ℚ) / 48, ⟨316, 18, (5 : ℚ) / 24⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100], [176167, 631821, 1293397, 4401768], [176167, 80271198218, 53105498232271568, 165071590645744206095728], (19261 : ℚ) / 122, ⟨315, 18, (46 : ℚ) / 61⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 631821, 2299176, 4401768], [176167, 80271198218, 133840583704773390, 279392922955558069869639], (19949 : ℚ) / 128, ⟨311, 18, (45 : ℚ) / 64⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 1193756, 2476971, 4401768], [176167, 179265601363, 228385733855502238, 439596175367869141195686], (40099 : ℚ) / 256, ⟨313, 18, (35 : ℚ) / 128⟩⟩,
  ⟨7, 3, 823543, (4982435150 : ℚ) / 309, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484], [176167, 631821, 1293397], [176167, 80271198218, 53105498232271568], (4781 : ℚ) / 32, ⟨298, 18, (13 : ℚ) / 16⟩⟩,
  ⟨7, 3, 1058841, (2135329350 : ℚ) / 103, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484], [176167, 631821, 1293397], [176167, 80271198218, 53105498232271568], (7841 : ℚ) / 52, ⟨301, 18, (15 : ℚ) / 26⟩⟩,
  ⟨7, 3, 4782969, (9645654150 : ℚ) / 103, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900], [176167, 631821, 2476971], [176167, 80271198218, 148112401391942700], (12889 : ℚ) / 84, ⟨306, 18, (37 : ℚ) / 42⟩⟩,
  ⟨7, 3, 5845851, (11789132850 : ℚ) / 103, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900], [176167, 1193756, 2476971], [176167, 179265601363, 228385733855502238], (23433 : ℚ) / 154, ⟨304, 18, (25 : ℚ) / 77⟩⟩
]

theorem cells_11_G_baseLcm_i12_ok_p1_p1 :
    ((cells_11_G_baseLcm_i12.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i12_ok_p1_p2 :
    ((cells_11_G_baseLcm_i12.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i12_ok_p1 :
    (cells_11_G_baseLcm_i12.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i12.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i12_ok_p1_p1 cells_11_G_baseLcm_i12_ok_p1_p2

theorem cells_11_G_baseLcm_i12_ok_p2_p1 :
    ((cells_11_G_baseLcm_i12.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i12_ok_p2_p2 :
    ((cells_11_G_baseLcm_i12.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i12_ok_p2 :
    (cells_11_G_baseLcm_i12.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i12.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i12_ok_p2_p1 cells_11_G_baseLcm_i12_ok_p2_p2

theorem cells_11_G_baseLcm_i12_ok :
    cells_11_G_baseLcm_i12.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i12 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i12_ok_p1 cells_11_G_baseLcm_i12_ok_p2

theorem schurSqrt_11_G_baseLcm_i13_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((4201 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (4201 : ℚ) / 50) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i13_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((6513 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (6513 : ℚ) / 100) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i13_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((1262 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (1262 : ℚ) / 25) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i13_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((3913 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (3913 : ℚ) / 100) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i13_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((767 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (767 : ℚ) / 25) (e_min_num := 123) (e_min_den := 125) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i13_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((2413 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (2413 : ℚ) / 100) (e_min_num := 123) (e_min_den := 125) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i13 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 11819976, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 1603328661346983244033706243827046719140000, 11682283921984022254522228759503451871221488660000], (7957 : ℚ) / 45, ⟨353, 18, (29 : ℚ) / 45⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 18126205, 31777854], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 3840499326856049519753905249586981660280000, 52052951887538307962373820407979380195509152246530], (27769 : ℚ) / 162, ⟨342, 18, (67 : ℚ) / 81⟩⟩,
  ⟨3, 7, 39, (48400 : ℚ) / 167, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 1603328661346983244033706243827046719140000], (36439 : ℚ) / 212, ⟨343, 18, (81 : ℚ) / 106⟩⟩,
  ⟨3, 7, 75, (1210000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 4188174100326138429125389195635399286680000], (14637 : ℚ) / 86, ⟨340, 18, (17 : ℚ) / 43⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 4367067, 10885845, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 788364833124326326000645081561146000, 6434173172792958027106407819406067871768489], (36389 : ℚ) / 215, ⟨338, 18, (108 : ℚ) / 215⟩⟩,
  ⟨3, 7, 105, (1694000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 6601971, 11819976, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 262969727369081136842382237480, 1362331480459386669748192796620521482, 9926313633795334850799494980039410438130658], (7194 : ℚ) / 43, ⟨334, 18, (26 : ℚ) / 43⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 3963921, 7300447, 11819976, 19106245], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518, 2196634878932614092655385793671057022, 16005272622685459152278065191465818976630918], (7126 : ℚ) / 43, ⟨331, 18, (19 : ℚ) / 43⟩⟩,
  ⟨3, 7, 135, (2178000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 2289107, 4367067, 7300447, 11819976, 19106245], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140, 3692914528316425601330349718232041060, 26907568647321594049779685911112855582205140], (110323 : ℚ) / 676, ⟨326, 18, (135 : ℚ) / 338⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 1188060, 2464092, 4367067, 7300447, 11819976, 19106245], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500, 5697546512281145240183215357538767500, 41513856528492227848044516379958637933457500], (5011 : ℚ) / 31, ⟨323, 18, (9 : ℚ) / 31⟩⟩,
  ⟨4, 6, 100, (605000 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (13883 : ℚ) / 86, ⟨322, 18, (37 : ℚ) / 43⟩⟩,
  ⟨4, 6, 525, (3176250 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (26947 : ℚ) / 158, ⟨341, 18, (8 : ℚ) / 79⟩⟩,
  ⟨4, 6, 600, (3630000 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 4367067, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 901336317953424674683988584083213000], (13791 : ℚ) / 83, ⟨332, 18, (26 : ℚ) / 83⟩⟩,
  ⟨4, 6, 1029, (6225450 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 6601971, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 262969727369081136842382237480, 1362331480459386669748192796620521482], (12347 : ℚ) / 74, ⟨333, 18, (26 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1323, (8004150 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 3963921, 7300447, 11819976], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518, 2196634878932614092655385793671057022], (5465 : ℚ) / 33, ⟨331, 18, (7 : ℚ) / 33⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 2289107, 4367067, 7300447, 11819976], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140, 3692914528316425601330349718232041060], (10012 : ℚ) / 61, ⟨328, 18, (16 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 1188060, 2464092, 4367067, 7300447, 11819976], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500, 5697546512281145240183215357538767500], (21027 : ℚ) / 130, ⟨323, 18, (32 : ℚ) / 65⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (25327 : ℚ) / 156, ⟨324, 18, (55 : ℚ) / 78⟩⟩,
  ⟨5, 5, 4375, (30250000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (10509 : ℚ) / 64, ⟨328, 18, (13 : ℚ) / 32⟩⟩,
  ⟨5, 5, 8575, (59290000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 307359146028700307953262902600], (5046 : ℚ) / 31, ⟨325, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 16807, (116208400 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 3963921, 7300447], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518], (25577 : ℚ) / 156, ⟨327, 18, (71 : ℚ) / 78⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 2289107, 4367067, 7300447], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140], (4859 : ℚ) / 30, ⟨323, 18, (14 : ℚ) / 15⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 1188060, 2464092, 4367067, 7300447], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500], (8777 : ℚ) / 55, ⟨319, 18, (9 : ℚ) / 55⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (8851 : ℚ) / 58, ⟨305, 18, (6 : ℚ) / 29⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (9173 : ℚ) / 58, ⟨316, 18, (9 : ℚ) / 29⟩⟩,
  ⟨6, 4, 151263, (1830282300 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 4367067], [176167, 81938442706, 55453643747025032, 169078714321116792818320], (67247 : ℚ) / 426, ⟨315, 18, (152 : ℚ) / 213⟩⟩,
  ⟨6, 4, 177147, (2143478700 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 2289107, 4367067], [176167, 81938442706, 135019968536686332, 278552943515051356590353], (15442 : ℚ) / 99, ⟨311, 18, (95 : ℚ) / 99⟩⟩,
  ⟨6, 4, 321489, (3890016900 : ℚ) / 767, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 1188060, 2464092, 4367067], [176167, 178262154131, 225836062071315765, 429760380220162117900875], (18511 : ℚ) / 118, ⟨313, 18, (44 : ℚ) / 59⟩⟩,
  ⟨7, 3, 823543, (39859481200 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (12392 : ℚ) / 83, ⟨298, 18, (50 : ℚ) / 83⟩⟩,
  ⟨7, 3, 1058841, (51247904400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (9041 : ℚ) / 60, ⟨301, 18, (11 : ℚ) / 30⟩⟩,
  ⟨7, 3, 4782969, (231495699600 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516], [176167, 641285, 2464092], [176167, 81938442706, 149357966933595742], (8444 : ℚ) / 55, ⟨307, 18, (3 : ℚ) / 55⟩⟩,
  ⟨7, 3, 5845851, (282939188400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 1188060, 2464092], [176167, 178262154131, 225836062071315765], (36718 : ℚ) / 241, ⟨304, 18, (172 : ℚ) / 241⟩⟩
]

theorem cells_11_G_baseLcm_i13_ok_p1_p1 :
    ((cells_11_G_baseLcm_i13.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i13_ok_p1_p2 :
    ((cells_11_G_baseLcm_i13.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i13_ok_p1 :
    (cells_11_G_baseLcm_i13.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i13.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i13_ok_p1_p1 cells_11_G_baseLcm_i13_ok_p1_p2

theorem cells_11_G_baseLcm_i13_ok_p2_p1 :
    ((cells_11_G_baseLcm_i13.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i13_ok_p2_p2 :
    ((cells_11_G_baseLcm_i13.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i13_ok_p2 :
    (cells_11_G_baseLcm_i13.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i13.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i13_ok_p2_p1 cells_11_G_baseLcm_i13_ok_p2_p2

theorem cells_11_G_baseLcm_i13_ok :
    cells_11_G_baseLcm_i13.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i13 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i13_ok_p1 cells_11_G_baseLcm_i13_ok_p2

def bPrior_11_G_baseLcm_i13_s2 : ℚ := (10151 : ℚ) / 56
def prevCells_11_G_baseLcm_i13_s2 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 4188822, 6363765, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 109609724664562523250719007600, 236684336864045061765286260652879219, 649148686977268517867230025508656817729263, 5205695994421452198203070257740704324084475980958], (10151 : ℚ) / 56, ⟨362, 18, (15 : ℚ) / 28⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 15128526, 25000000], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 2777055623271458429843492793047988862140000, 27216930332830796719599055397768049367416319332244], (8749 : ℚ) / 50, ⟨349, 18, (24 : ℚ) / 25⟩⟩,
  ⟨3, 7, 39, (48400 : ℚ) / 167, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 4188822, 6363765, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 109609724664562523250719007600, 236684336864045061765286260652879219, 649148686977268517867230025508656817729263], (13441 : ℚ) / 76, ⟨353, 18, (27 : ℚ) / 38⟩⟩,
  ⟨3, 7, 75, (1210000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 3485567316088628247602317994403924142260000], (22257 : ℚ) / 130, ⟨342, 18, (27 : ℚ) / 65⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 4367067, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 573168250397329696039550247519375000, 4596388662690792522240299955223708278750000], (32167 : ℚ) / 188, ⟨342, 18, (19 : ℚ) / 94⟩⟩,
  ⟨3, 7, 105, (1694000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 5401841, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 186699285698975426946406981880, 686683555037751350239671068070048979, 5506698085673368119431086047357829395629414], (19783 : ℚ) / 116, ⟨341, 18, (5 : ℚ) / 58⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 3340362, 5890558, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 112144181017827457338760, 283937577247533931075619917967, 913110289854588658691094180233550367, 7322474301681047774627096062344782517370622], (15472 : ℚ) / 91, ⟨340, 18, (4 : ℚ) / 91⟩⟩,
  ⟨3, 7, 135, (2178000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 2464092, 4367067, 7300447, 9106442, 17125708], [176167, 81938442706, 149357966933595742, 278552943515051356590353, 817101633448181348395009683140, 1423933441455426261431074919225655433, 11418901033326490333801330443199044941572178], (21493 : ℚ) / 128, ⟨335, 18, (53 : ℚ) / 64⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 1188060, 2464092, 4188822, 6363765, 9106442, 17125708], [176167, 178262154131, 225836062071315765, 389506231336260439368450, 841075227133032971971472923024, 2306797680727545472467803442100695248, 18498824209937260670814992237921073978647968], (1827 : ℚ) / 11, ⟨332, 18, (2 : ℚ) / 11⟩⟩,
  ⟨4, 6, 100, (605000 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (13883 : ℚ) / 86, ⟨322, 18, (37 : ℚ) / 43⟩⟩,
  ⟨4, 6, 525, (3176250 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (26947 : ℚ) / 158, ⟨341, 18, (8 : ℚ) / 79⟩⟩,
  ⟨4, 6, 600, (3630000 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 4367067, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 573168250397329696039550247519375000], (13829 : ℚ) / 82, ⟨337, 18, (12 : ℚ) / 41⟩⟩,
  ⟨4, 6, 1029, (6225450 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 5401841, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 186699285698975426946406981880, 686683555037751350239671068070048979], (22863 : ℚ) / 134, ⟨341, 18, (16 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1323, (8004150 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 3340362, 5890558, 9106442], [176167, 81938442706, 55453643747025032, 112144181017827457338760, 283937577247533931075619917967, 913110289854588658691094180233550367], (12953 : ℚ) / 76, ⟨340, 18, (33 : ℚ) / 38⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 2464092, 4367067, 7300447, 9106442], [176167, 81938442706, 149357966933595742, 278552943515051356590353, 817101633448181348395009683140, 1423933441455426261431074919225655433], (8638 : ℚ) / 51, ⟨338, 18, (38 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 1188060, 2464092, 4188822, 6363765, 9106442], [176167, 178262154131, 225836062071315765, 389506231336260439368450, 841075227133032971971472923024, 2306797680727545472467803442100695248], (9503 : ℚ) / 57, ⟨333, 18, (25 : ℚ) / 57⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (25327 : ℚ) / 156, ⟨324, 18, (55 : ℚ) / 78⟩⟩,
  ⟨5, 5, 4375, (30250000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (10509 : ℚ) / 64, ⟨328, 18, (13 : ℚ) / 32⟩⟩,
  ⟨5, 5, 8575, (59290000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 307359146028700307953262902600], (5046 : ℚ) / 31, ⟨325, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 16807, (116208400 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 3963921, 7300447], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518], (25577 : ℚ) / 156, ⟨327, 18, (71 : ℚ) / 78⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 2289107, 4367067, 7300447], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140], (4859 : ℚ) / 30, ⟨323, 18, (14 : ℚ) / 15⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 1188060, 2464092, 4367067, 7300447], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500], (8777 : ℚ) / 55, ⟨319, 18, (9 : ℚ) / 55⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (8851 : ℚ) / 58, ⟨305, 18, (6 : ℚ) / 29⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (9173 : ℚ) / 58, ⟨316, 18, (9 : ℚ) / 29⟩⟩,
  ⟨6, 4, 151263, (1830282300 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 4367067], [176167, 81938442706, 55453643747025032, 169078714321116792818320], (67247 : ℚ) / 426, ⟨315, 18, (152 : ℚ) / 213⟩⟩,
  ⟨6, 4, 177147, (2143478700 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 2289107, 4367067], [176167, 81938442706, 135019968536686332, 278552943515051356590353], (15442 : ℚ) / 99, ⟨311, 18, (95 : ℚ) / 99⟩⟩,
  ⟨6, 4, 321489, (3890016900 : ℚ) / 767, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 1188060, 2464092, 4367067], [176167, 178262154131, 225836062071315765, 429760380220162117900875], (18511 : ℚ) / 118, ⟨313, 18, (44 : ℚ) / 59⟩⟩,
  ⟨7, 3, 823543, (39859481200 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (12392 : ℚ) / 83, ⟨298, 18, (50 : ℚ) / 83⟩⟩,
  ⟨7, 3, 1058841, (51247904400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (9041 : ℚ) / 60, ⟨301, 18, (11 : ℚ) / 30⟩⟩,
  ⟨7, 3, 4782969, (231495699600 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516], [176167, 641285, 2464092], [176167, 81938442706, 149357966933595742], (8444 : ℚ) / 55, ⟨307, 18, (3 : ℚ) / 55⟩⟩,
  ⟨7, 3, 5845851, (282939188400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 1188060, 2464092], [176167, 178262154131, 225836062071315765], (36718 : ℚ) / 241, ⟨304, 18, (172 : ℚ) / 241⟩⟩
]

theorem prevCells_11_G_baseLcm_i13_s2_ok_p1_p1 :
    ((prevCells_11_G_baseLcm_i13_s2.take 15).take 7).all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_G_baseLcm_i13_s2_ok_p1_p2 :
    ((prevCells_11_G_baseLcm_i13_s2.take 15).drop 7).all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_G_baseLcm_i13_s2_ok_p1 :
    (prevCells_11_G_baseLcm_i13_s2.take 15).all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 7 (prevCells_11_G_baseLcm_i13_s2.take 15) (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) prevCells_11_G_baseLcm_i13_s2_ok_p1_p1 prevCells_11_G_baseLcm_i13_s2_ok_p1_p2

theorem prevCells_11_G_baseLcm_i13_s2_ok_p2_p1 :
    ((prevCells_11_G_baseLcm_i13_s2.drop 15).take 8).all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_G_baseLcm_i13_s2_ok_p2_p2 :
    ((prevCells_11_G_baseLcm_i13_s2.drop 15).drop 8).all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_G_baseLcm_i13_s2_ok_p2 :
    (prevCells_11_G_baseLcm_i13_s2.drop 15).all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 8 (prevCells_11_G_baseLcm_i13_s2.drop 15) (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) prevCells_11_G_baseLcm_i13_s2_ok_p2_p1 prevCells_11_G_baseLcm_i13_s2_ok_p2_p2

theorem prevCells_11_G_baseLcm_i13_s2_ok :
    prevCells_11_G_baseLcm_i13_s2.all (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 15 prevCells_11_G_baseLcm_i13_s2 (checkCellRowHkz3 11 bPrior_11_G_baseLcm_i13_s2) prevCells_11_G_baseLcm_i13_s2_ok_p1 prevCells_11_G_baseLcm_i13_s2_ok_p2

def lamList_11_G_baseLcm_i13_s2 : List (ℕ × ℚ) := [(2, (17288754490551532 : ℚ)), (3, (6007868579631846 : ℚ)), (4, (1498506833971624 : ℚ)), (5, (361757051452629 : ℚ)), (6, (94450486548363 : ℚ)), (7, (32023527758158 : ℚ))]
theorem lamList_11_G_baseLcm_i13_s2_ok_p1_p1 :
    ((prevCells_11_G_baseLcm_i13_s2.take 15).take 7).all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_G_baseLcm_i13_s2_ok_p1_p2 :
    ((prevCells_11_G_baseLcm_i13_s2.take 15).drop 7).all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_G_baseLcm_i13_s2_ok_p1 :
    (prevCells_11_G_baseLcm_i13_s2.take 15).all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 7 (prevCells_11_G_baseLcm_i13_s2.take 15) (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) lamList_11_G_baseLcm_i13_s2_ok_p1_p1 lamList_11_G_baseLcm_i13_s2_ok_p1_p2

theorem lamList_11_G_baseLcm_i13_s2_ok_p2_p1 :
    ((prevCells_11_G_baseLcm_i13_s2.drop 15).take 8).all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_G_baseLcm_i13_s2_ok_p2_p2 :
    ((prevCells_11_G_baseLcm_i13_s2.drop 15).drop 8).all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_G_baseLcm_i13_s2_ok_p2 :
    (prevCells_11_G_baseLcm_i13_s2.drop 15).all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 8 (prevCells_11_G_baseLcm_i13_s2.drop 15) (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) lamList_11_G_baseLcm_i13_s2_ok_p2_p1 lamList_11_G_baseLcm_i13_s2_ok_p2_p2

theorem lamList_11_G_baseLcm_i13_s2_ok :
    prevCells_11_G_baseLcm_i13_s2.all (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 15 prevCells_11_G_baseLcm_i13_s2 (checkCellRowLamHkz3 lamList_11_G_baseLcm_i13_s2) lamList_11_G_baseLcm_i13_s2_ok_p1 lamList_11_G_baseLcm_i13_s2_ok_p2

def pdW_11_G_baseLcm_i13_s2 : List PddWitnessLin := [
  ⟨7, 3, 277, (1136 : ℚ), ⟨351, 18, (24 : ℚ) / 83⟩, 182, 1, 73, 100⟩,
  ⟨7, 4, 277, (2649 : ℚ), ⟨347, 18, (14 : ℚ) / 37⟩, 182, 1, 73, 100⟩,
  ⟨8, 2, 176, (717 : ℚ), ⟨357, 18, (49 : ℚ) / 55⟩, 182, 1, 73, 100⟩,
  ⟨8, 3, 176, (1812 : ℚ), ⟨351, 18, (14 : ℚ) / 59⟩, 182, 1, 73, 100⟩,
  ⟨9, 2, 67, (693 : ℚ), ⟨358, 18, (2 : ℚ) / 55⟩, 182, 1, 73, 100⟩
]

theorem pdW_11_G_baseLcm_i13_s2_ok :
    pdW_11_G_baseLcm_i13_s2.all (checkPddWitnessRowLinQ 256 11 bPrior_11_G_baseLcm_i13_s2 sharpMSqrt_11 lamList_11_G_baseLcm_i13_s2 NQ_11_G_baseLcm facs_11_G_baseLcm) = true := by
  decide +kernel

theorem schurSqrt_11_G_baseLcm_i14_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((8857 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (8857 : ℚ) / 100) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i14_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((6697 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (6697 : ℚ) / 100) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i14_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((5063 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (5063 : ℚ) / 100) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i14_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((957 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (957 : ℚ) / 25) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i14_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((1469 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (1469 : ℚ) / 50) (e_min_num := 11377) (e_min_den := 10000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i14_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((2277 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (2277 : ℚ) / 100) (e_min_num := 11377) (e_min_den := 10000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i14 : List CellRowHkz3 := [
  ⟨2, 8, 9, (435600 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 11612176, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 1558513434147896409926342915802996268382700, 11104454973706786357617491065383822502114788981000], (15913 : ℚ) / 90, ⟨353, 18, (28 : ℚ) / 45⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 17802672, 31197340], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 3735660135875609222040455285816769377209452, 49678888770689818448376419725746543726931363628976], (15767 : ℚ) / 92, ⟨342, 18, (35 : ℚ) / 46⟩⟩,
  ⟨3, 7, 39, (1887600 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 1558513434147896409926342915802996268382700], (34377 : ℚ) / 200, ⟨343, 18, (77 : ℚ) / 100⟩⟩,
  ⟨3, 7, 75, (3630000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 4064328083605872898029624794947936159077060], (10553 : ℚ) / 62, ⟨340, 18, (13 : ℚ) / 31⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 4321248, 10697073, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 784179838572788721404066043841053300, 6259670407104361284155918561472899325601728], (78193 : ℚ) / 462, ⟨338, 18, (115 : ℚ) / 231⟩⟩,
  ⟨3, 7, 105, (5082000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 6510066, 11612176, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 267950138509788632676285827166, 1357301571102484701848356333316485494, 9670814413152336575210594325569958639314820], (17733 : ℚ) / 106, ⟨334, 18, (31 : ℚ) / 53⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 3941238, 7180701, 11612176, 18737206], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397, 2220998769194419956567737867750045575, 15824682860473318023143829339855107223242250], (12091 : ℚ) / 73, ⟨331, 18, (19 : ℚ) / 73⟩⟩,
  ⟨3, 7, 135, (6534000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 2278509, 4321248, 7180701, 11612176, 18737206], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354, 3538172252857855688257188949979142150, 25209583446779807514503118984269887193014500], (18955 : ℚ) / 116, ⟨326, 18, (47 : ℚ) / 58⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 1188060, 2464092, 4321248, 7180701, 11612176, 18737206], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020, 5314628893408415824541955863087479500, 37866890304401765002336171783174184061885000], (68687 : ℚ) / 424, ⟨323, 18, (211 : ℚ) / 212⟩⟩,
  ⟨4, 6, 100, (4840000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 2464092, 4321248, 7180701], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812], (46501 : ℚ) / 288, ⟨322, 18, (133 : ℚ) / 144⟩⟩,
  ⟨4, 6, 525, (25410000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 2464092, 4321248, 7180701], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812], (9382 : ℚ) / 55, ⟨341, 18, (9 : ℚ) / 55⟩⟩,
  ⟨4, 6, 600, (29040000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 4321248, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 896730813986554732441543554424715712], (30575 : ℚ) / 184, ⟨332, 18, (31 : ℚ) / 92⟩⟩,
  ⟨4, 6, 1029, (49803600 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 6510066, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 267950138509788632676285827166, 1357301571102484701848356333316485494], (13849 : ℚ) / 83, ⟨333, 18, (59 : ℚ) / 83⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 3941238, 7180701, 11612176], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397, 2220998769194419956567737867750045575], (22843 : ℚ) / 138, ⟨331, 18, (4 : ℚ) / 69⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 2278509, 4321248, 7180701, 11612176], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354, 3538172252857855688257188949979142150], (48319 : ℚ) / 294, ⟨328, 18, (103 : ℚ) / 147⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 1188060, 2464092, 4321248, 7180701, 11612176], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020, 5314628893408415824541955863087479500], (12969 : ℚ) / 80, ⟨324, 18, (9 : ℚ) / 40⟩⟩,
  ⟨5, 5, 3125, (3437500 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 658616, 1372343, 2464092, 4321248], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004], (21759 : ℚ) / 134, ⟨324, 18, (51 : ℚ) / 67⟩⟩,
  ⟨5, 5, 4375, (4812500 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 658616, 1372343, 2464092, 4321248], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004], (22007 : ℚ) / 134, ⟨328, 18, (31 : ℚ) / 67⟩⟩,
  ⟨5, 5, 8575, (9432500 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 2464092, 7180701], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 312363854747093197578299766381], (26049 : ℚ) / 160, ⟨325, 18, (49 : ℚ) / 80⟩⟩,
  ⟨5, 5, 16807, (18487700 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 3941238, 7180701], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397], (7048 : ℚ) / 43, ⟨327, 18, (35 : ℚ) / 43⟩⟩,
  ⟨5, 5, 19683, (7217100 : ℚ) / 29, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 2278509, 4321248, 7180701], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354], (46069 : ℚ) / 284, ⟨324, 18, (61 : ℚ) / 142⟩⟩,
  ⟨5, 5, 19683, (7217100 : ℚ) / 29, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 1188060, 2464092, 4321248, 7180701], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020], (20797 : ℚ) / 130, ⟨319, 18, (62 : ℚ) / 65⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516], [176167, 658616, 1372343, 2464092], [176167, 84991592983, 60660794684977641, 66226361936529654584109], (22587 : ℚ) / 148, ⟨305, 18, (17 : ℚ) / 74⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516], [176167, 658616, 1372343, 2464092], [176167, 84991592983, 60660794684977641, 66226361936529654584109], (949 : ℚ) / 6, ⟨316, 18, (1 : ℚ) / 3⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804], [176167, 658616, 1372343, 4321248], [176167, 84991592983, 60660794684977641, 178882920750503990433105], (14674 : ℚ) / 93, ⟨315, 18, (53 : ℚ) / 93⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 658616, 2278509, 4321248], [176167, 84991592983, 137677286532010819, 279220760856555581041418], (19057 : ℚ) / 122, ⟨312, 18, (25 : ℚ) / 61⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 1188060, 2464092, 4321248], [176167, 178262154131, 225836062071315765, 419412797692116500864340], (16039 : ℚ) / 102, ⟨314, 18, (25 : ℚ) / 51⟩⟩,
  ⟨7, 3, 823543, (3623589200 : ℚ) / 207, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436], [176167, 658616, 1372343], [176167, 84991592983, 60660794684977641], (22369 : ℚ) / 150, ⟨298, 18, (19 : ℚ) / 75⟩⟩,
  ⟨7, 3, 1058841, (517655600 : ℚ) / 23, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436], [176167, 658616, 1372343], [176167, 84991592983, 60660794684977641], (8579 : ℚ) / 57, ⟨301, 18, (1 : ℚ) / 57⟩⟩,
  ⟨7, 3, 4782969, (2338340400 : ℚ) / 23, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516], [176167, 658616, 2464092], [176167, 84991592983, 153450281332574908], (6609 : ℚ) / 43, ⟨307, 18, (17 : ℚ) / 43⟩⟩,
  ⟨7, 3, 5845851, (2857971600 : ℚ) / 23, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516], [176167, 1188060, 2464092], [176167, 178262154131, 225836062071315765], (16489 : ℚ) / 108, ⟨305, 18, (19 : ℚ) / 54⟩⟩
]

theorem cells_11_G_baseLcm_i14_ok_p1_p1 :
    ((cells_11_G_baseLcm_i14.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i14_ok_p1_p2 :
    ((cells_11_G_baseLcm_i14.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i14_ok_p1 :
    (cells_11_G_baseLcm_i14.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i14.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i14_ok_p1_p1 cells_11_G_baseLcm_i14_ok_p1_p2

theorem cells_11_G_baseLcm_i14_ok_p2_p1 :
    ((cells_11_G_baseLcm_i14.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i14_ok_p2_p2 :
    ((cells_11_G_baseLcm_i14.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i14_ok_p2 :
    (cells_11_G_baseLcm_i14.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i14.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i14_ok_p2_p1 cells_11_G_baseLcm_i14_ok_p2_p2

theorem cells_11_G_baseLcm_i14_ok :
    cells_11_G_baseLcm_i14.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i14 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i14_ok_p1 cells_11_G_baseLcm_i14_ok_p2

theorem schurSqrt_11_G_baseLcm_i15_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((531 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (531 : ℚ) / 5) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i15_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((386 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (386 : ℚ) / 5) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i15_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((1403 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (1403 : ℚ) / 25) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i15_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((4079 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (4079 : ℚ) / 100) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i15_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((593 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (593 : ℚ) / 20) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_G_baseLcm_i15_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((431 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (431 : ℚ) / 20) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_G_baseLcm_i15 : List CellRowHkz3 := [
  ⟨2, 8, 9, (2420 : ℚ) / 59, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 11442273, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 1716944532666980982126863062533969920635008, 11703257092464857143938836245316050121182182810624], (3686 : ℚ) / 21, ⟨351, 18, (1 : ℚ) / 21⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 17225521, 29966844], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 4015113253010017881434443281366738746128512, 50790780162096713509576042634261560674283260011331], (12429 : ℚ) / 73, ⟨340, 18, (38 : ℚ) / 73⟩⟩,
  ⟨3, 7, 39, (47190 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 1716944532666980982126863062533969920635008], (26609 : ℚ) / 156, ⟨341, 18, (11 : ℚ) / 78⟩⟩,
  ⟨3, 7, 75, (90750 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 4425642447264178270187731221374111215412352], (12503 : ℚ) / 74, ⟨337, 18, (34 : ℚ) / 37⟩⟩,
  ⟨3, 7, 97, (117370 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 4355564, 10504537, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 883378218155863007505416190039944208, 6800621803408582813302954806600063345189834], (14785 : ℚ) / 88, ⟨336, 18, (1 : ℚ) / 44⟩⟩,
  ⟨3, 7, 105, (127050 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 6542779, 11442273, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 328707320972977712267909376156, 1598943660511483214861118640651615923, 10898924443566917358987859101595547861190744], (18078 : ℚ) / 109, ⟨331, 18, (77 : ℚ) / 109⟩⟩,
  ⟨3, 7, 127, (153670 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 3981339, 7121652, 11442273, 18258601], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524, 2433166495621918122596762621052613404, 16585260912769557912763745763234318218860512], (10040 : ℚ) / 61, ⟨329, 18, (11 : ℚ) / 61⟩⟩,
  ⟨3, 7, 135, (163350 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 2311404, 4355564, 7121652, 11442273, 18258601], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024, 3561718101294359356921784337431171904, 24277838821959577926647952389193545122048512], (18237 : ℚ) / 112, ⟨325, 18, (37 : ℚ) / 56⟩⟩,
  ⟨3, 7, 157, (189970 : ℚ) / 193, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 1491071, 2657480, 4355564, 7121652, 11442273, 18258601], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880, 5363220631537458274594368177804543480, 36557470960926459885949280452678088249941440], (30345 : ℚ) / 188, ⟨322, 18, (77 : ℚ) / 94⟩⟩,
  ⟨4, 6, 100, (1210000 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 2657480, 4355564, 7121652], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248], (12177 : ℚ) / 76, ⟨320, 18, (17 : ℚ) / 38⟩⟩,
  ⟨4, 6, 525, (6352500 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 2657480, 4355564, 7121652], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248], (36917 : ℚ) / 218, ⟨338, 18, (75 : ℚ) / 109⟩⟩,
  ⟨4, 6, 600, (7260000 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 4355564, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 1018095927402692738780232156280696464], (12038 : ℚ) / 73, ⟨329, 18, (59 : ℚ) / 73⟩⟩,
  ⟨4, 6, 1029, (12450900 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 6542779, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 328707320972977712267909376156, 1598943660511483214861118640651615923], (19185 : ℚ) / 116, ⟨330, 18, (45 : ℚ) / 58⟩⟩,
  ⟨4, 6, 1323, (16008300 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 3981339, 7121652, 11442273], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524, 2433166495621918122596762621052613404], (25327 : ℚ) / 154, ⟨328, 18, (71 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1701, (20582100 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 2311404, 4355564, 7121652, 11442273], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024, 3561718101294359356921784337431171904], (31767 : ℚ) / 194, ⟨327, 18, (48 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1701, (20582100 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 1491071, 2657480, 4355564, 7121652, 11442273], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880, 5363220631537458274594368177804543480], (41989 : ℚ) / 260, ⟨322, 18, (129 : ℚ) / 130⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 690385, 1491071, 2657480, 4355564], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696], (15473 : ℚ) / 96, ⟨322, 18, (17 : ℚ) / 48⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 690385, 1491071, 2657480, 4355564], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696], (17770 : ℚ) / 109, ⟨326, 18, (6 : ℚ) / 109⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 2657480, 7121652], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 377681619479628172691588867568], (12913 : ℚ) / 80, ⟨322, 18, (33 : ℚ) / 40⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 3981339, 7121652], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524], (1955 : ℚ) / 12, ⟨325, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 2311404, 4355564, 7121652], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024], (4689 : ℚ) / 29, ⟨323, 18, (11 : ℚ) / 29⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 1491071, 2657480, 4355564, 7121652], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880], (11639 : ℚ) / 73, ⟨318, 18, (64 : ℚ) / 73⟩⟩,
  ⟨6, 4, 21875, (211750000 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124], [176167, 690385, 1491071, 2657480], [176167, 90588242406, 72532737459090516, 84602837766920309677044], (18751 : ℚ) / 124, ⟨302, 18, (27 : ℚ) / 62⟩⟩,
  ⟨6, 4, 60025, (581042000 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124], [176167, 690385, 1491071, 2657480], [176167, 90588242406, 72532737459090516, 84602837766920309677044], (31981 : ℚ) / 204, ⟨313, 18, (55 : ℚ) / 102⟩⟩,
  ⟨6, 4, 151263, (1464225840 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116], [176167, 690385, 1491071, 4355564], [176167, 90588242406, 72532737459090516, 207769518722402569448388], (19457 : ℚ) / 124, ⟨313, 18, (51 : ℚ) / 62⟩⟩,
  ⟨6, 4, 177147, (1714782960 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 690385, 2311404, 4355564], [176167, 90588242406, 146845262116731714, 298021350702779967024648], (23681 : ℚ) / 152, ⟨311, 18, (45 : ℚ) / 76⟩⟩,
  ⟨6, 4, 321489, (3112013520 : ℚ) / 593, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 1491071, 2657480, 4355564], [176167, 231642692968, 265627372547903711, 448759337845113025984635], (12389 : ℚ) / 79, ⟨313, 18, (51 : ℚ) / 79⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 431, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116], [176167, 690385, 1491071], [176167, 90588242406, 72532737459090516], (8313 : ℚ) / 56, ⟨296, 18, (25 : ℚ) / 28⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 431, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116], [176167, 690385, 1491071], [176167, 90588242406, 72532737459090516], (5244 : ℚ) / 35, ⟨299, 18, (23 : ℚ) / 35⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 431, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124], [176167, 690385, 2657480], [176167, 90588242406, 178195678695630570], (15471 : ℚ) / 101, ⟨306, 18, (36 : ℚ) / 101⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 431, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124], [176167, 1273591, 2657480], [176167, 193329893808, 265627372547903711], (12319 : ℚ) / 81, ⟨304, 18, (14 : ℚ) / 81⟩⟩
]

theorem cells_11_G_baseLcm_i15_ok_p1_p1 :
    ((cells_11_G_baseLcm_i15.take 15).take 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i15_ok_p1_p2 :
    ((cells_11_G_baseLcm_i15.take 15).drop 7).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i15_ok_p1 :
    (cells_11_G_baseLcm_i15.take 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 7 (cells_11_G_baseLcm_i15.take 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i15_ok_p1_p1 cells_11_G_baseLcm_i15_ok_p1_p2

theorem cells_11_G_baseLcm_i15_ok_p2_p1 :
    ((cells_11_G_baseLcm_i15.drop 15).take 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i15_ok_p2_p2 :
    ((cells_11_G_baseLcm_i15.drop 15).drop 8).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  decide +kernel

theorem cells_11_G_baseLcm_i15_ok_p2 :
    (cells_11_G_baseLcm_i15.drop 15).all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 8 (cells_11_G_baseLcm_i15.drop 15) (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i15_ok_p2_p1 cells_11_G_baseLcm_i15_ok_p2_p2

theorem cells_11_G_baseLcm_i15_ok :
    cells_11_G_baseLcm_i15.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true :=
  LinearMetricW.list_all_of_split 15 cells_11_G_baseLcm_i15 (checkCellRowHkz3 11 B_scen_11_G_baseLcm) cells_11_G_baseLcm_i15_ok_p1 cells_11_G_baseLcm_i15_ok_p2

def tables_11_G_baseLcm : List WIntervalCellsLinHkz3 := [
  ⟨(7 : ℚ) / 10, (11 : ℚ) / 10, cells_11_G_baseLcm_i0⟩,
  ⟨(11 : ℚ) / 10, (5 : ℚ) / 4, cells_11_G_baseLcm_i1⟩,
  ⟨(5 : ℚ) / 4, (27 : ℚ) / 20, cells_11_G_baseLcm_i2⟩,
  ⟨(27 : ℚ) / 20, (7 : ℚ) / 5, cells_11_G_baseLcm_i3⟩,
  ⟨(7 : ℚ) / 5, (29 : ℚ) / 20, cells_11_G_baseLcm_i4⟩,
  ⟨(29 : ℚ) / 20, (3 : ℚ) / 2, cells_11_G_baseLcm_i5⟩,
  ⟨(3 : ℚ) / 2, (31 : ℚ) / 20, cells_11_G_baseLcm_i6⟩,
  ⟨(31 : ℚ) / 20, (8 : ℚ) / 5, cells_11_G_baseLcm_i7⟩,
  ⟨(8 : ℚ) / 5, (33 : ℚ) / 20, cells_11_G_baseLcm_i8⟩,
  ⟨(33 : ℚ) / 20, (17 : ℚ) / 10, cells_11_G_baseLcm_i9⟩,
  ⟨(17 : ℚ) / 10, (7 : ℚ) / 4, cells_11_G_baseLcm_i10⟩,
  ⟨(7 : ℚ) / 4, (9 : ℚ) / 5, cells_11_G_baseLcm_i11⟩,
  ⟨(9 : ℚ) / 5, (39 : ℚ) / 20, cells_11_G_baseLcm_i12⟩,
  ⟨(39 : ℚ) / 20, (23 : ℚ) / 10, cells_11_G_baseLcm_i13⟩,
  ⟨(23 : ℚ) / 10, (17 : ℚ) / 5, cells_11_G_baseLcm_i14⟩,
  ⟨(17 : ℚ) / 5, (77 : ℚ) / 10, cells_11_G_baseLcm_i15⟩
]

theorem tables_11_G_baseLcm_cover :
    checkWCoverLin 11 (tables_11_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_G_baseLcm_all_ok :
    ∀ t ∈ tables_11_G_baseLcm, t.rows.all (checkCellRowHkz3 11 B_scen_11_G_baseLcm) = true := by
  intro t ht
  simp only [tables_11_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_11_G_baseLcm_i0_ok
  · exact cells_11_G_baseLcm_i1_ok
  · exact cells_11_G_baseLcm_i2_ok
  · exact cells_11_G_baseLcm_i3_ok
  · exact cells_11_G_baseLcm_i4_ok
  · exact cells_11_G_baseLcm_i5_ok
  · exact cells_11_G_baseLcm_i6_ok
  · exact cells_11_G_baseLcm_i7_ok
  · exact cells_11_G_baseLcm_i8_ok
  · exact cells_11_G_baseLcm_i9_ok
  · exact cells_11_G_baseLcm_i10_ok
  · exact cells_11_G_baseLcm_i11_ok
  · exact cells_11_G_baseLcm_i12_ok
  · exact cells_11_G_baseLcm_i13_ok
  · exact cells_11_G_baseLcm_i14_ok
  · exact cells_11_G_baseLcm_i15_ok

/-- End-to-end `LonelyRunnerPosInt 11` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `G/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 176.8222`, `B_target = 176.8471`, `38` primes in `[13..199]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean`. -/
theorem lonelyRunnerPosInt_WSqrtHkz_11_G_baseLcm_p_gt_12
    (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean)
    (hD : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_G_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  let _ := hgen
  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) tables_11_G_baseLcm B_target_11_G_baseLcm B_scen_11_G_baseLcm 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 177 1 15 100 modulus_11_G_baseLcm_p_gt_12 primes_11_G_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `G/baseLcm/B47`
(`D = 27720`, `B_scen = 176.8222`, `B_target = 176.8471`, `35` primes in `[47..239]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean`. -/
theorem lonelyRunnerPosInt_WSqrtHkz_11_G_baseLcm_B47
    (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean)
    (hD : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_11_G_baseLcm_B47.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_G_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes_11_G_baseLcm_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  let _ := hgen
  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) tables_11_G_baseLcm B_target_11_G_baseLcm B_scen_11_G_baseLcm 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 177 1 15 100 modulus_11_G_baseLcm_B47 primes_11_G_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `G/baseLcm/B137`
(`D = 27720`, `B_scen = 176.8222`, `B_target = 176.8471`, `31` primes in `[137..311]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean`. -/
theorem lonelyRunnerPosInt_WSqrtHkz_11_G_baseLcm_B137
    (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean)
    (hD : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_11_G_baseLcm_B137.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_G_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes_11_G_baseLcm_B137.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  let _ := hgen
  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) tables_11_G_baseLcm B_target_11_G_baseLcm B_scen_11_G_baseLcm 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 177 1 15 100 modulus_11_G_baseLcm_B137 primes_11_G_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂

end Track_11_G_baseLcm

/-! ## Track `P` / Divisor `baseLcm` (`B_scen = 176.8222`, `B_target = 176.8471`, `16 intervals`) -/

section Track_11_P_baseLcm

def B_scen_11_P_baseLcm : ℚ := (7957 : ℚ) / 45
def B_target_11_P_baseLcm : ℚ := (1768471 : ℚ) / 10000
theorem B_scen_le_target_11_P_baseLcm : B_scen_11_P_baseLcm ≤ B_target_11_P_baseLcm := by decide +kernel

def facs_11_P_baseLcm : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
theorem facs_11_P_baseLcm_ok : PddWaste.checkDvdFacs 27720 facs_11_P_baseLcm = true := by decide +kernel

def primes_11_P_baseLcm_p_gt_12 : List ℕ := [13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 191, 197, 199]
def modulus_11_P_baseLcm_p_gt_12 : ℕ := 72415894596839462290353804136225072180843453590961084068356637685903856443320
theorem primes_11_P_baseLcm_p_gt_12_primeCert_ok : checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 177 1 15 100 modulus_11_P_baseLcm_p_gt_12 = true := by
  decide +kernel

def primes_11_P_baseLcm_B47 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 239]
def modulus_11_P_baseLcm_B47 : ℕ := 189186561012153099516137250433118769126813750975425436218082111676341381452520
theorem primes_11_P_baseLcm_B47_primeCert_ok : checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 177 1 15 100 modulus_11_P_baseLcm_B47 = true := by
  decide +kernel

def primes_11_P_baseLcm_B137 : List ℕ := [137, 139, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
def modulus_11_P_baseLcm_B137 : ℕ := 65512801042226502659696094555640275708946576071052234604707411463978441963640
theorem primes_11_P_baseLcm_B137_primeCert_ok : checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 177 1 15 100 modulus_11_P_baseLcm_B137 = true := by
  decide +kernel

def NQ_11_P_baseLcm : ℕ := 2612406009986993589118102602316921795845723434017355125121090825609807231
theorem NQ_11_P_baseLcm_eq : (∏ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q) = NQ_11_P_baseLcm := by decide +kernel

theorem schurSqrt_11_P_baseLcm_i0_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((4289 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (4289 : ℚ) / 50) (e_min_num := 2527) (e_min_den := 4000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i0_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((3531 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (3531 : ℚ) / 50) (e_min_num := 2527) (e_min_den := 4000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i0_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((5863 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (5863 : ℚ) / 100) (e_min_num := 2781) (e_min_den := 5000) sqrtGridOk_11_n550 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i0_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((487 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (487 : ℚ) / 10) (e_min_num := 2781) (e_min_den := 5000) sqrtGridOk_11_n550 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i0_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((809 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (809 : ℚ) / 20) (e_min_num := 2781) (e_min_den := 5000) sqrtGridOk_11_n550 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i0_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((11 : ℚ) / 10 : ℚ) : ℝ) →
      (((677 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 10) (W_hi := (11 : ℚ) / 10) (H_val := (677 : ℚ) / 20) (e_min_num := 1197) (e_min_den := 2500) sqrtGridOk_11_n800 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i0 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 12176093, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 1552310979555897277048822424932373235150900, 11643186117707985321368545039326512068911082995000], (22621 : ℚ) / 128, ⟨353, 18, (29 : ℚ) / 64⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (354025 : ℚ) / 1077444], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 12176093, 32857856], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 1552310979555897277048822424932373235150900, 32104527781472912736269084821536634276934183036700], (20527 : ℚ) / 118, ⟨347, 18, (54 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 18717959, 32857856], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 3726332829916000879888143805768298179632300, 52311894972133177914672640043685068126268722971200], (30829 : ℚ) / 180, ⟨342, 18, (49 : ℚ) / 90⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 512422, 1265727, 2522570, 4483876, 11203265, 19676643, 32857856], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 739129151349366045970988948882017350, 6217982108616459949150388758093500477661800, 81960546603862693895720443253235903711661927763400], (11985 : ℚ) / 71, ⟨337, 18, (43 : ℚ) / 71⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 512422, 1265727, 2522570, 6792087, 12176093, 19676643, 32857856], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 239455015174611817470119846175, 1279976592465215766443461531176843300, 9600528430614974116997505387668472013815000, 126546610156491694825631038983505702998634457595000], (4826 : ℚ) / 29, ⟨332, 18, (24 : ℚ) / 29⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 512422, 1265727, 4025214, 7505022, 12176093, 19676643, 32857856], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642, 1987178291472143859419060660080611582, 14904930134101388624765635433967631201370100, 196465058847708967058812915735474781970705179931300], (28863 : ℚ) / 176, ⟨327, 18, (87 : ℚ) / 88⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 512422, 2268899, 4483876, 7505022, 12176093, 19676643, 32857856], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862, 3228982794630716662788955624064046202, 24219146900267421865081701106073581740411100, 319237733970714644564499164681491474593269416664300], (5969 : ℚ) / 37, ⟨322, 18, (24 : ℚ) / 37⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4289, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156, (354025 : ℚ) / 1077444], [176167, 1213924, 2522570, 4483876, 7505022, 12176093, 19676643, 32857856], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068, 6574284198632262894382711471928429828, 49310747346051219452462246530772784346405400, 649975463957485832512648245980627125073035361750200], (29279 : ℚ) / 186, ⟨314, 18, (77 : ℚ) / 93⟩⟩,
  ⟨3, 7, 27, (19800 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 1552310979555897277048822424932373235150900], (31205 : ℚ) / 184, ⟨339, 18, (17 : ℚ) / 92⟩⟩,
  ⟨3, 7, 45, (33000 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 1552310979555897277048822424932373235150900], (17585 : ℚ) / 102, ⟨344, 18, (41 : ℚ) / 51⟩⟩,
  ⟨3, 7, 125, (275000 : ℚ) / 321, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 4483876, 7505022, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900, 4044926938017668746882730973812600503995900], (23149 : ℚ) / 134, ⟨345, 18, (34 : ℚ) / 67⟩⟩,
  ⟨3, 7, 125, (275000 : ℚ) / 321, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 4483876, 11203265, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 739129151349366045970988948882017350, 6217982108616459949150388758093500477661800], (68837 : ℚ) / 404, ⟨340, 18, (157 : ℚ) / 202⟩⟩,
  ⟨3, 7, 147, (107800 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 2522570, 6792087, 12176093, 19676643], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 239455015174611817470119846175, 1279976592465215766443461531176843300, 9600528430614974116997505387668472013815000], (7769 : ℚ) / 46, ⟨337, 18, (18 : ℚ) / 23⟩⟩,
  ⟨3, 7, 147, (107800 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 1265727, 4025214, 7505022, 12176093, 19676643], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642, 1987178291472143859419060660080611582, 14904930134101388624765635433967631201370100], (14816 : ℚ) / 89, ⟨332, 18, (84 : ℚ) / 89⟩⟩,
  ⟨3, 7, 147, (107800 : ℚ) / 107, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 512422, 2268899, 4483876, 7505022, 12176093, 19676643], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862, 3228982794630716662788955624064046202, 24219146900267421865081701106073581740411100], (15725 : ℚ) / 96, ⟨327, 18, (29 : ℚ) / 48⟩⟩,
  ⟨3, 7, 165, (121000 : ℚ) / 107, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244, (4986289 : ℚ) / 25341156], [176167, 1213924, 2522570, 4483876, 7505022, 12176093, 19676643], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068, 6574284198632262894382711471928429828, 49310747346051219452462246530772784346405400], (17979 : ℚ) / 112, ⟨321, 18, (3 : ℚ) / 56⟩⟩,
  ⟨4, 6, 135, (594000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 2522570, 4483876, 7505022], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900], (7643 : ℚ) / 47, ⟨325, 18, (11 : ℚ) / 47⟩⟩,
  ⟨4, 6, 625, (2750000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 2522570, 4483876, 7505022], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 332324424003809249966190285896397900], (3763 : ℚ) / 22, ⟨342, 18, (1 : ℚ) / 11⟩⟩,
  ⟨4, 6, 875, (3850000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 4483876, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150, 846139704548310335663082268254209550], (6878 : ℚ) / 41, ⟨335, 18, (21 : ℚ) / 41⟩⟩,
  ⟨4, 6, 1225, (5390000 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 2522570, 6792087, 12176093], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 239455015174611817470119846175, 1279976592465215766443461531176843300], (16733 : ℚ) / 100, ⟨334, 18, (33 : ℚ) / 50⟩⟩,
  ⟨4, 6, 1323, (5821200 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 1265727, 4025214, 7505022, 12176093], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642, 1987178291472143859419060660080611582], (64811 : ℚ) / 392, ⟨330, 18, (131 : ℚ) / 196⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 533, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 512422, 2268899, 4483876, 7505022, 12176093], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862, 3228982794630716662788955624064046202], (17717 : ℚ) / 108, ⟨328, 18, (5 : ℚ) / 54⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 533, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196, (53361 : ℚ) / 438244], [176167, 1213924, 2522570, 4483876, 7505022, 12176093], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068, 6574284198632262894382711471928429828], (22419 : ℚ) / 140, ⟨320, 18, (19 : ℚ) / 70⟩⟩,
  ⟨5, 5, 3125, (15125000 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 512422, 1265727, 2522570, 4483876], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150], (13257 : ℚ) / 82, ⟨323, 18, (14 : ℚ) / 41⟩⟩,
  ⟨5, 5, 4375, (21175000 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 512422, 1265727, 2522570, 4483876], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 109999458484895880558632481150], (15371 : ℚ) / 94, ⟨327, 18, (2 : ℚ) / 47⟩⟩,
  ⟨5, 5, 8575, (41503000 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 2522570, 7505022], [176167, 59237034585, 44623554338053425, 56084801904902080837275, 279439833420683182471842498300], (18803 : ℚ) / 116, ⟨324, 18, (11 : ℚ) / 58⟩⟩,
  ⟨5, 5, 16807, (81345880 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 1265727, 4025214, 7505022], [176167, 59237034585, 44623554338053425, 123138118089652031592975, 425422412006185275158322504642], (10463 : ℚ) / 64, ⟨326, 18, (31 : ℚ) / 32⟩⟩,
  ⟨5, 5, 19683, (95265720 : ℚ) / 487, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 512422, 2268899, 4483876, 7505022], [176167, 59237034585, 104048488796757045, 228811342278877869380047, 691272471480462759566051473862], (22959 : ℚ) / 142, ⟨323, 18, (26 : ℚ) / 71⟩⟩,
  ⟨5, 5, 19683, (95265720 : ℚ) / 487, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604, (912025 : ℚ) / 12152196], [176167, 1213924, 2522570, 4483876, 7505022], [176167, 182818537419, 237528067380097543, 465865223720989591671158, 1407446857183772820918952307068], (3471 : ℚ) / 22, ⟨315, 18, (6 : ℚ) / 11⟩⟩,
  ⟨6, 4, 21875, (211750000 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844], [176167, 512422, 1265727, 2522570], [176167, 59237034585, 44623554338053425, 56084801904902080837275], (9258 : ℚ) / 61, ⟨303, 18, (33 : ℚ) / 61⟩⟩,
  ⟨6, 4, 60025, (581042000 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844], [176167, 512422, 1265727, 2522570], [176167, 59237034585, 44623554338053425, 56084801904902080837275], (14159 : ℚ) / 90, ⟨314, 18, (29 : ℚ) / 45⟩⟩,
  ⟨6, 4, 151263, (1464225840 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004, (36481 : ℚ) / 813604], [176167, 512422, 1265727, 4483876], [176167, 59237034585, 44623554338053425, 143605246769452291610325], (12736 : ℚ) / 81, ⟨314, 18, (38 : ℚ) / 81⟩⟩,
  ⟨6, 4, 177147, (1714782960 : ℚ) / 809, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 512422, 2268899, 4483876], [176167, 59237034585, 104048488796757045, 228811342278877869380047], (13221 : ℚ) / 85, ⟨311, 18, (7 : ℚ) / 85⟩⟩,
  ⟨6, 4, 321489, (3112013520 : ℚ) / 809, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844, (36481 : ℚ) / 813604], [176167, 1213924, 2522570, 4483876], [176167, 182818537419, 237528067380097543, 465865223720989591671158], (28813 : ℚ) / 186, ⟨309, 18, (76 : ℚ) / 93⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 677, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004], [176167, 512422, 1265727], [176167, 59237034585, 44623554338053425], (7729 : ℚ) / 52, ⟨297, 18, (7 : ℚ) / 26⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 677, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (383161 : ℚ) / 30272004], [176167, 512422, 1265727], [176167, 59237034585, 44623554338053425], (9001 : ℚ) / 60, ⟨300, 18, (1 : ℚ) / 30⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 677, [(10609 : ℚ) / 6022116, (851929 : ℚ) / 166255236, (2247001 : ℚ) / 89075844], [176167, 512422, 2522570], [176167, 59237034585, 119075206596968580], (33029 : ℚ) / 216, ⟨305, 18, (89 : ℚ) / 108⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 677, [(10609 : ℚ) / 6022116, (383161 : ℚ) / 30272004, (2247001 : ℚ) / 89075844], [176167, 1213924, 2522570], [176167, 182818537419, 237528067380097543], (18627 : ℚ) / 124, ⟨300, 18, (27 : ℚ) / 62⟩⟩
]

theorem cells_11_P_baseLcm_i0_ok_p1_p1 :
    ((cells_11_P_baseLcm_i0.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i0_ok_p1_p2 :
    ((cells_11_P_baseLcm_i0.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i0_ok_p1 :
    (cells_11_P_baseLcm_i0.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i0.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i0_ok_p1_p1 cells_11_P_baseLcm_i0_ok_p1_p2

theorem cells_11_P_baseLcm_i0_ok_p2_p1 :
    ((cells_11_P_baseLcm_i0.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i0_ok_p2_p2 :
    ((cells_11_P_baseLcm_i0.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i0_ok_p2 :
    (cells_11_P_baseLcm_i0.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i0.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i0_ok_p2_p1 cells_11_P_baseLcm_i0_ok_p2_p2

theorem cells_11_P_baseLcm_i0_ok :
    cells_11_P_baseLcm_i0.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i0 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i0_ok_p1 cells_11_P_baseLcm_i0_ok_p2

theorem schurSqrt_11_P_baseLcm_i1_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((4087 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (4087 : ℚ) / 50) (e_min_num := 7313) (e_min_den := 10000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i1_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((1658 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (1658 : ℚ) / 25) (e_min_num := 2637) (e_min_den := 4000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i1_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((2709 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (2709 : ℚ) / 50) (e_min_num := 2637) (e_min_den := 4000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i1_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((2213 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (2213 : ℚ) / 50) (e_min_num := 2637) (e_min_den := 4000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i1_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((1819 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (1819 : ℚ) / 50) (e_min_num := 5831) (e_min_den := 10000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i1_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((11 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((5 : ℚ) / 4 : ℚ) : ℝ) →
      (((599 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (11 : ℚ) / 10) (W_hi := (5 : ℚ) / 4) (H_val := (599 : ℚ) / 20) (e_min_num := 5831) (e_min_den := 10000) sqrtGridOk_11_n400 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i1 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 12103872, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 1616761298940985754357822656152673694175000, 12139245267652127090419153612422362890480133100000], (14141 : ℚ) / 80, ⟨353, 18, (21 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (628849 : ℚ) / 1920996], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 12103872, 32735570], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 1616761298940985754357822656152673694175000, 33356530857838137906212780979299805550762959150000], (13921 : ℚ) / 80, ⟨348, 18, (1 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 18640773, 32735570], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 3894344164049517862299596197720923505312500, 54496135808619707597606832675609159772917578400000], (69553 : ℚ) / 406, ⟨342, 18, (127 : ℚ) / 203⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 563562, 1258893, 2509458, 4472048, 11168186, 19612244, 32735570], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 779884714877907916473853897467454500, 6538139371701003355294584346533912465072000, 85802134408267441558624656414061503334603469472000], (22959 : ℚ) / 136, ⟨337, 18, (43 : ℚ) / 68⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 563562, 1258893, 2509458, 6752832, 12103872, 19612244, 32735570], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 251818563742282637610522298650, 1337822532437794298146244677094203371, 10044869243525026449960915438643157953122012, 131822093710152311261459780559747159488312881251912], (58259 : ℚ) / 350, ⟨332, 18, (159 : ℚ) / 175⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 563562, 1258893, 4003082, 7463598, 12103872, 19612244, 32735570], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071, 2076066350836337156460858209372765454, 15587878458761730488130326875224609697380888, 204564810662707745519873410070133876281490739393488], (13123 : ℚ) / 80, ⟨328, 18, (3 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 563562, 2292190, 4472048, 7463598, 12103872, 19612244, 32735570], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300, 3544220626223952828452843747089510200, 26611326911762393146476135311021959879394400, 349229118355631119801372074906652572656213393774400], (11760 : ℚ) / 73, ⟨322, 18, (14 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900, (628849 : ℚ) / 1920996], [176167, 1208124, 2509458, 4472048, 7463598, 12103872, 19612244, 32735570], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000, 6399072190741759908752271189692394000, 48046614462944089329598107937093059722568000, 630531384793530204045437419441659715076729421168000], (44197 : ℚ) / 280, ⟨315, 18, (97 : ℚ) / 140⟩⟩,
  ⟨3, 7, 27, (163350 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 1616761298940985754357822656152673694175000], (1188 : ℚ) / 7, ⟨339, 18, (3 : ℚ) / 7⟩⟩,
  ⟨3, 7, 45, (272250 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 1616761298940985754357822656152673694175000], (3623 : ℚ) / 21, ⟨345, 18, (1 : ℚ) / 21⟩⟩,
  ⟨3, 7, 125, (756250 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 4472048, 7463598, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500, 4232823468470657297550994786165333052325000], (12618 : ℚ) / 73, ⟨345, 18, (51 : ℚ) / 73⟩⟩,
  ⟨3, 7, 125, (756250 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 4472048, 11168186, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 779884714877907916473853897467454500, 6538139371701003355294584346533912465072000], (22330 : ℚ) / 131, ⟨340, 18, (120 : ℚ) / 131⟩⟩,
  ⟨3, 7, 147, (889350 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 2509458, 6752832, 12103872, 19612244], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 251818563742282637610522298650, 1337822532437794298146244677094203371, 10044869243525026449960915438643157953122012], (14195 : ℚ) / 84, ⟨337, 18, (41 : ℚ) / 42⟩⟩,
  ⟨3, 7, 147, (889350 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 1258893, 4003082, 7463598, 12103872, 19612244], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071, 2076066350836337156460858209372765454, 15587878458761730488130326875224609697380888], (58633 : ℚ) / 352, ⟨333, 18, (25 : ℚ) / 176⟩⟩,
  ⟨3, 7, 147, (889350 : ℚ) / 829, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 563562, 2292190, 4472048, 7463598, 12103872, 19612244], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300, 3544220626223952828452843747089510200, 26611326911762393146476135311021959879394400], (27817 : ℚ) / 170, ⟨327, 18, (22 : ℚ) / 85⟩⟩,
  ⟨3, 7, 165, (998250 : ℚ) / 829, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900, (961 : ℚ) / 4900], [176167, 1208124, 2509458, 4472048, 7463598, 12103872, 19612244], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000, 6399072190741759908752271189692394000, 48046614462944089329598107937093059722568000], (10627 : ℚ) / 66, ⟨322, 18, (1 : ℚ) / 33⟩⟩,
  ⟨4, 6, 135, (363000 : ℚ) / 301, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 2509458, 4472048, 7463598], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500], (17907 : ℚ) / 110, ⟨325, 18, (32 : ℚ) / 55⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 2709, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 2509458, 4472048, 7463598], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 348419360352639898927913018962387500], (7020 : ℚ) / 41, ⟨342, 18, (18 : ℚ) / 41⟩⟩,
  ⟨4, 6, 875, (3025000 : ℚ) / 387, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 4472048, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250, 888862040214579613911056424940116000], (10411 : ℚ) / 62, ⟨335, 18, (26 : ℚ) / 31⟩⟩,
  ⟨4, 6, 1225, (4235000 : ℚ) / 387, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 2509458, 6752832, 12103872], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 251818563742282637610522298650, 1337822532437794298146244677094203371], (11894 : ℚ) / 71, ⟨335, 18, (3 : ℚ) / 71⟩⟩,
  ⟨4, 6, 1323, (508200 : ℚ) / 43, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 1258893, 4003082, 7463598, 12103872], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071, 2076066350836337156460858209372765454], (15063 : ℚ) / 91, ⟨331, 18, (5 : ℚ) / 91⟩⟩,
  ⟨4, 6, 1701, (653400 : ℚ) / 43, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 563562, 2292190, 4472048, 7463598, 12103872], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300, 3544220626223952828452843747089510200], (15413 : ℚ) / 94, ⟨327, 18, (44 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1701, (653400 : ℚ) / 43, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636, (4313929 : ℚ) / 35640900], [176167, 1208124, 2509458, 4472048, 7463598, 12103872], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000, 6399072190741759908752271189692394000], (16554 : ℚ) / 103, ⟨321, 18, (45 : ℚ) / 103⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 563562, 1258893, 2509458, 4472048], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250], (34319 : ℚ) / 212, ⟨323, 18, (81 : ℚ) / 106⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 563562, 1258893, 2509458, 4472048], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 116467837860854707067544590250], (18993 : ℚ) / 116, ⟨327, 18, (27 : ℚ) / 58⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 2509458, 7463598], [176167, 68246214965, 47453708897828415, 59343947467812791804475, 293998223908190064390221776500], (20455 : ℚ) / 126, ⟨324, 18, (43 : ℚ) / 63⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 1258893, 4003082, 7463598], [176167, 68246214965, 47453708897828415, 130221945966622860330435, 447401673012485287821550669071], (28817 : ℚ) / 176, ⟨327, 18, (41 : ℚ) / 88⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 563562, 2292190, 4472048, 7463598], [176167, 68246214965, 117972318082518020, 255317660998276809725666, 763795548759394990134816122300], (25219 : ℚ) / 156, ⟨323, 18, (25 : ℚ) / 78⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2213, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844, (2809 : ℚ) / 37636], [176167, 1208124, 2509458, 4472048, 7463598], [176167, 181796768819, 234880810283412178, 460974729454121906421020, 1379028951898478389153802381000], (15049 : ℚ) / 95, ⟨316, 18, (78 : ℚ) / 95⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500], [176167, 563562, 1258893, 2509458], [176167, 68246214965, 47453708897828415, 59343947467812791804475], (17637 : ℚ) / 116, ⟨304, 18, (5 : ℚ) / 58⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500], [176167, 563562, 1258893, 2509458], [176167, 68246214965, 47453708897828415, 59343947467812791804475], (18281 : ℚ) / 116, ⟨315, 18, (11 : ℚ) / 58⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724, (737881 : ℚ) / 16499844], [176167, 563562, 1258893, 4472048], [176167, 68246214965, 47453708897828415, 152476122013601860799325], (13229 : ℚ) / 84, ⟨314, 18, (41 : ℚ) / 42⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 563562, 2292190, 4472048], [176167, 68246214965, 117972318082518020, 255317660998276809725666], (3577 : ℚ) / 23, ⟨311, 18, (1 : ℚ) / 23⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1819, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500, (737881 : ℚ) / 16499844], [176167, 1208124, 2509458, 4472048], [176167, 181796768819, 234880810283412178, 460974729454121906421020], (3111 : ℚ) / 20, ⟨311, 18, (1 : ℚ) / 10⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 599, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724], [176167, 563562, 1258893], [176167, 68246214965, 47453708897828415], (24431 : ℚ) / 164, ⟨297, 18, (77 : ℚ) / 82⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 599, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (10609 : ℚ) / 842724], [176167, 563562, 1258893], [176167, 68246214965, 47453708897828415], (8119 : ℚ) / 54, ⟨300, 18, (19 : ℚ) / 27⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 599, [(10609 : ℚ) / 6022116, (2809 : ℚ) / 498436, (249001 : ℚ) / 9922500], [176167, 563562, 2509458], [176167, 68246214965, 132800036715533640], (10403 : ℚ) / 68, ⟨305, 18, (33 : ℚ) / 34⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 599, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (249001 : ℚ) / 9922500], [176167, 1208124, 2509458], [176167, 181796768819, 234880810283412178], (22341 : ℚ) / 148, ⟨301, 18, (67 : ℚ) / 74⟩⟩
]

theorem cells_11_P_baseLcm_i1_ok_p1_p1 :
    ((cells_11_P_baseLcm_i1.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i1_ok_p1_p2 :
    ((cells_11_P_baseLcm_i1.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i1_ok_p1 :
    (cells_11_P_baseLcm_i1.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i1.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i1_ok_p1_p1 cells_11_P_baseLcm_i1_ok_p1_p2

theorem cells_11_P_baseLcm_i1_ok_p2_p1 :
    ((cells_11_P_baseLcm_i1.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i1_ok_p2_p2 :
    ((cells_11_P_baseLcm_i1.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i1_ok_p2 :
    (cells_11_P_baseLcm_i1.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i1.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i1_ok_p2_p1 cells_11_P_baseLcm_i1_ok_p2_p2

theorem cells_11_P_baseLcm_i1_ok :
    cells_11_P_baseLcm_i1.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i1 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i1_ok_p1 cells_11_P_baseLcm_i1_ok_p2

theorem schurSqrt_11_P_baseLcm_i2_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((4037 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (4037 : ℚ) / 50) (e_min_num := 7969) (e_min_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i2_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((3253 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (3253 : ℚ) / 50) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 2123) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i2_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((1318 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (1318 : ℚ) / 25) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 2123) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i2_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((43 : ℚ) : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (43 : ℚ)) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 939) (R_hi_den := 2000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i2_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((3513 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (3513 : ℚ) / 100) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 939) (R_hi_den := 2000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i2_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((5 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((27 : ℚ) / 20 : ℚ) : ℝ) →
      (((287 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (5 : ℚ) / 4) (W_hi := (27 : ℚ) / 20) (H_val := (287 : ℚ) / 10) (t0Num := 33) (t0Den := 64) (s2_lo_num := 8349) (s2_lo_den := 5000) (R_hi_num := 939) (R_hi_den := 2000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i2 : List CellRowHkz3 := [
  ⟨2, 8, 9, (19800 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 12067950, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 1626657977832829378353192507066789151164120, 12167652179518150005806146344505671136236896874480], (18389 : ℚ) / 104, ⟨353, 18, (33 : ℚ) / 52⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (1413721 : ℚ) / 4334724], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 12067950, 32613864], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 1626657977832829378353192507066789151164120, 33421174919967218784318154875638642155951009405680], (12533 : ℚ) / 72, ⟨348, 18, (5 : ℚ) / 36⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 18575447, 32613864], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 3915424991905190041930957533316621679879040, 54571967033159653019652450974177396290719175255337], (18851 : ℚ) / 110, ⟨342, 18, (41 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 582670, 1258893, 2502927, 4460253, 11133240, 19548104, 32613864], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 786853617203910462321727086575969484, 6573756389677399996499477152909747952980930, 85891123285991385778263008605402068414140115956800], (6924 : ℚ) / 41, ⟨337, 18, (31 : ℚ) / 41⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 582670, 1258893, 2502927, 6733302, 12067950, 19548104, 32613864], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 254852776126021404958948703250, 1349794658364762740592703679759795970, 10096671912945813473095474800969956864179380, 131920692013290891844231930835521223597720376028800], (13821 : ℚ) / 83, ⟨333, 18, (3 : ℚ) / 83⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 582670, 1258893, 3993965, 7442983, 12067950, 19548104, 32613864], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726, 2097604756025928398203202767559606042, 15690406606206372411533279994572057373490468, 205007087019106972399715068421879804348256817175680], (12307 : ℚ) / 75, ⟨328, 18, (14 : ℚ) / 75⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 582670, 2297630, 4460253, 7442983, 12067950, 19548104, 32613864], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180, 3637627846330321670220754952219440060, 27210016485239140962788461038864053442569240, 355519544992178158425962962703148394907783473222400], (27059 : ℚ) / 168, ⟨322, 18, (11 : ℚ) / 84⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 367, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (1413721 : ℚ) / 4334724], [176167, 1205236, 2502927, 4460253, 7442983, 12067950, 19548104, 32613864], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540, 6306648823452058297856033760989040180, 47174704423340207684941002361397212858587720, 616373366066301551961594751013449247879221088467200], (12169 : ℚ) / 77, ⟨316, 18, (6 : ℚ) / 77⟩⟩,
  ⟨3, 7, 27, (653400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 1626657977832829378353192507066789151164120], (42107 : ℚ) / 248, ⟨339, 18, (71 : ℚ) / 124⟩⟩,
  ⟨3, 7, 45, (1089000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 1626657977832829378353192507066789151164120], (8112 : ℚ) / 47, ⟨345, 18, (9 : ℚ) / 47⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 4460253, 7442983, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360, 4257520463882600113107872128457746348531560], (51531 : ℚ) / 298, ⟨345, 18, (126 : ℚ) / 149⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 4460253, 11133240, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 786853617203910462321727086575969484, 6573756389677399996499477152909747952980930], (25239 : ℚ) / 148, ⟨341, 18, (5 : ℚ) / 74⟩⟩,
  ⟨3, 7, 147, (3557400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 2502927, 6733302, 12067950, 19548104], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 254852776126021404958948703250, 1349794658364762740592703679759795970, 10096671912945813473095474800969956864179380], (7777 : ℚ) / 46, ⟨338, 18, (3 : ℚ) / 23⟩⟩,
  ⟨3, 7, 147, (3557400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 1258893, 3993965, 7442983, 12067950, 19548104], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726, 2097604756025928398203202767559606042, 15690406606206372411533279994572057373490468], (10665 : ℚ) / 64, ⟨333, 18, (9 : ℚ) / 32⟩⟩,
  ⟨3, 7, 147, (3557400 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 582670, 2297630, 4460253, 7442983, 12067950, 19548104], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180, 3637627846330321670220754952219440060, 27210016485239140962788461038864053442569240], (23233 : ℚ) / 142, ⟨327, 18, (16 : ℚ) / 71⟩⟩,
  ⟨3, 7, 165, (3993000 : ℚ) / 3253, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 1205236, 2502927, 4460253, 7442983, 12067950, 19548104], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540, 6306648823452058297856033760989040180, 47174704423340207684941002361397212858587720], (22571 : ℚ) / 140, ⟨322, 18, (31 : ℚ) / 70⟩⟩,
  ⟨4, 6, 135, (816750 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 2502927, 4460253, 7442983], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360], (28017 : ℚ) / 172, ⟨325, 18, (67 : ℚ) / 86⟩⟩,
  ⟨4, 6, 625, (3781250 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 2502927, 4460253, 7442983], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 351712342560028942553145245591328360], (3769 : ℚ) / 22, ⟨342, 18, (7 : ℚ) / 11⟩⟩,
  ⟨4, 6, 875, (5293750 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 4460253, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732, 897071117183554832711889921464367204], (8905 : ℚ) / 53, ⟨336, 18, (2 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1225, (7411250 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 2502927, 6733302, 12067950], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 254852776126021404958948703250, 1349794658364762740592703679759795970], (16427 : ℚ) / 98, ⟨335, 18, (12 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1323, (8004150 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 1258893, 3993965, 7442983, 12067950], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726, 2097604756025928398203202767559606042], (20537 : ℚ) / 124, ⟨331, 18, (15 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 659, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 582670, 2297630, 4460253, 7442983, 12067950], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180, 3637627846330321670220754952219440060], (20005 : ℚ) / 122, ⟨327, 18, (58 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 659, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 1205236, 2502927, 4460253, 7442983, 12067950], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540, 6306648823452058297856033760989040180], (6277 : ℚ) / 39, ⟨321, 18, (35 : ℚ) / 39⟩⟩,
  ⟨5, 5, 3125, (1512500 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 582670, 1258893, 2502927, 4460253], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732], (5993 : ℚ) / 37, ⟨323, 18, (35 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (2117500 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 582670, 1258893, 2502927, 4460253], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 117916252077804207069746589732], (2785 : ℚ) / 17, ⟨327, 18, (11 : ℚ) / 17⟩⟩,
  ⟨5, 5, 8575, (4150300 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 2502927, 7442983], [176167, 71612414001, 48425961432998223, 60243542505338511351582, 297606473614752545033450768592], (10883 : ℚ) / 67, ⟨324, 18, (58 : ℚ) / 67⟩⟩,
  ⟨5, 5, 16807, (8134588 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 1258893, 3993965, 7442983], [176167, 71612414001, 48425961432998223, 132448491188473315777056, 453539399529970353994569640726], (11631 : ℚ) / 71, ⟨327, 18, (45 : ℚ) / 71⟩⟩,
  ⟨5, 5, 19683, (9526572 : ℚ) / 43, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 582670, 2297630, 4460253, 7442983], [176167, 71612414001, 122812425515154960, 263691229464592256318666, 786519740860923260689374638180], (17944 : ℚ) / 111, ⟨323, 18, (35 : ℚ) / 111⟩⟩,
  ⟨5, 5, 19683, (9526572 : ℚ) / 43, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900, (3636649 : ℚ) / 48860100], [176167, 1205236, 2502927, 4460253, 7442983], [176167, 181287998523, 233567763868873273, 457168256982406247947998, 1363609475149132587941932074540], (19353 : ℚ) / 122, ⟨317, 18, (16 : ℚ) / 61⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3513, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124], [176167, 582670, 1258893, 2502927], [176167, 71612414001, 48425961432998223, 60243542505338511351582], (8977 : ℚ) / 59, ⟨304, 18, (18 : ℚ) / 59⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3513, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124], [176167, 582670, 1258893, 2502927], [176167, 71612414001, 48425961432998223, 60243542505338511351582], (29333 : ℚ) / 186, ⟨315, 18, (38 : ℚ) / 93⟩⟩,
  ⟨6, 4, 151263, (2440376400 : ℚ) / 1171, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724, (2948089 : ℚ) / 66096900], [176167, 582670, 1258893, 4460253], [176167, 71612414001, 48425961432998223, 155028935893143191183280], (11504 : ℚ) / 73, ⟨315, 18, (13 : ℚ) / 73⟩⟩,
  ⟨6, 4, 177147, (2857971600 : ℚ) / 1171, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 582670, 2297630, 4460253], [176167, 71612414001, 122812425515154960, 263691229464592256318666], (6377 : ℚ) / 41, ⟨311, 18, (3 : ℚ) / 41⟩⟩,
  ⟨6, 4, 321489, (5186689200 : ℚ) / 1171, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124, (2948089 : ℚ) / 66096900], [176167, 1205236, 2502927, 4460253], [176167, 181287998523, 233567763868873273, 457168256982406247947998], (5141 : ℚ) / 33, ⟨311, 18, (19 : ℚ) / 33⟩⟩,
  ⟨7, 3, 823543, (569421160 : ℚ) / 41, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724], [176167, 582670, 1258893], [176167, 71612414001, 48425961432998223], (8051 : ℚ) / 54, ⟨298, 18, (5 : ℚ) / 27⟩⟩,
  ⟨7, 3, 1058841, (732112920 : ℚ) / 41, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (10609 : ℚ) / 842724], [176167, 582670, 1258893], [176167, 71612414001, 48425961432998223], (23775 : ℚ) / 158, ⟨300, 18, (75 : ℚ) / 79⟩⟩,
  ⟨7, 3, 4782969, (23149569960 : ℚ) / 287, [(10609 : ℚ) / 6022116, (931225 : ℚ) / 159820164, (34969 : ℚ) / 1397124], [176167, 582670, 2502927], [176167, 71612414001, 137514239272318257], (5509 : ℚ) / 36, ⟨306, 18, (1 : ℚ) / 18⟩⟩,
  ⟨7, 3, 5845851, (28293918840 : ℚ) / 287, [(10609 : ℚ) / 6022116, (10609 : ℚ) / 842724, (34969 : ℚ) / 1397124], [176167, 1205236, 2502927], [176167, 181287998523, 233567763868873273], (11795 : ℚ) / 78, ⟨302, 18, (17 : ℚ) / 39⟩⟩
]

theorem cells_11_P_baseLcm_i2_ok_p1_p1 :
    ((cells_11_P_baseLcm_i2.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i2_ok_p1_p2 :
    ((cells_11_P_baseLcm_i2.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i2_ok_p1 :
    (cells_11_P_baseLcm_i2.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i2.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i2_ok_p1_p1 cells_11_P_baseLcm_i2_ok_p1_p2

theorem cells_11_P_baseLcm_i2_ok_p2_p1 :
    ((cells_11_P_baseLcm_i2.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i2_ok_p2_p2 :
    ((cells_11_P_baseLcm_i2.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i2_ok_p2 :
    (cells_11_P_baseLcm_i2.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i2.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i2_ok_p2_p1 cells_11_P_baseLcm_i2_ok_p2_p2

theorem cells_11_P_baseLcm_i2_ok :
    cells_11_P_baseLcm_i2.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i2 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i2_ok_p1 cells_11_P_baseLcm_i2_ok_p2

theorem schurSqrt_11_P_baseLcm_i3_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((2074 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (2074 : ℚ) / 25) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 11337) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i3_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((1668 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (1668 : ℚ) / 25) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 1011) (R_hi_den := 2000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i3_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((5407 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (5407 : ℚ) / 100) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 1011) (R_hi_den := 2000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i3_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((4381 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (4381 : ℚ) / 100) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 1011) (R_hi_den := 2000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i3_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((3569 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (3569 : ℚ) / 100) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 8859) (R_hi_den := 20000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i3_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((27 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 5 : ℚ) : ℝ) →
      (((729 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (27 : ℚ) / 20) (W_hi := (7 : ℚ) / 5) (H_val := (729 : ℚ) / 25) (t0Num := 17) (t0Den := 32) (s2_lo_num := 899) (s2_lo_den := 500) (R_hi_num := 8859) (R_hi_den := 20000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i3 : List CellRowHkz3 := [
  ⟨2, 8, 9, (54450 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 12067950, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 1638196250871341468330437363646936308679610, 12253960238740268369697794367433085217115019459940], (20489 : ℚ) / 116, ⟨353, 18, (15 : ℚ) / 58⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (5650129 : ℚ) / 17388900], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 12067950, 32492733], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 1638196250871341468330437363646936308679610, 33459802935460710409550555447580762719602050774630], (22261 : ℚ) / 128, ⟨347, 18, (53 : ℚ) / 64⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 18521874, 32492733], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 3924222097154908813708912416925735869640530, 54431367725548729551456123562917652238272038214285], (20891 : ℚ) / 122, ⟨342, 18, (29 : ℚ) / 61⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 595102, 1255489, 2502927, 4448490, 11126680, 19548104, 32492733], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 789937548936714407796413908970808900, 6604665752458552530166155711649315081365737, 85494947834581800380012194043531361832384278776573], (9619 : ℚ) / 57, ⟨337, 18, (29 : ℚ) / 57⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 595102, 1255489, 2502927, 6733302, 12067950, 19548104, 32492733], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 257197981378082038964283363750, 1362215733662114453204281248682464668, 10189583469015600075593817199457132816198872, 131900377670939938190933918340791585709419588258488], (7653 : ℚ) / 46, ⟨332, 18, (17 : ℚ) / 23⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 595102, 1255489, 3992066, 7442983, 12067950, 19548104, 32492733], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891, 2113455486203871508472653286235063597, 15808972508949834279587751369644355905353938, 204641283999554784360745714424288049138765841099002], (24921 : ℚ) / 152, ⟨327, 18, (69 : ℚ) / 76⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 595102, 2299361, 4448490, 7442983, 12067950, 19548104, 32492733], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920, 3716839359812359166869754902364120640, 27802530804657857671497464611938586461778560, 359893446527367439492338553842173972532146139354240], (8525 : ℚ) / 53, ⟨321, 18, (37 : ℚ) / 53⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 1037, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116, (5650129 : ℚ) / 17388900], [176167, 1205236, 2502927, 4448490, 7442983, 12067950, 19548104, 32492733], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607, 6293469645307932439089565141992051969, 47076122141228712065985567055132415504123226, 609382935876891281842006684883311664574723130853154], (3317 : ℚ) / 21, ⟨315, 18, (19 : ℚ) / 21⟩⟩,
  ⟨3, 7, 27, (27225 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 1638196250871341468330437363646936308679610], (3901 : ℚ) / 23, ⟨339, 18, (5 : ℚ) / 23⟩⟩,
  ⟨3, 7, 45, (45375 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 1638196250871341468330437363646936308679610], (16897 : ℚ) / 98, ⟨344, 18, (41 : ℚ) / 49⟩⟩,
  ⟨3, 7, 125, (378125 : ℚ) / 417, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 4448490, 7442983, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830, 4287720072066231803698839855477274820741430], (9501 : ℚ) / 55, ⟨345, 18, (27 : ℚ) / 55⟩⟩,
  ⟨3, 7, 125, (378125 : ℚ) / 417, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 4448490, 11126680, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 789937548936714407796413908970808900, 6604665752458552530166155711649315081365737], (29985 : ℚ) / 176, ⟨340, 18, (65 : ℚ) / 88⟩⟩,
  ⟨3, 7, 147, (148225 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 2502927, 6733302, 12067950, 19548104], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 257197981378082038964283363750, 1362215733662114453204281248682464668, 10189583469015600075593817199457132816198872], (31411 : ℚ) / 186, ⟨337, 18, (70 : ℚ) / 93⟩⟩,
  ⟨3, 7, 147, (148225 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 1255489, 3992066, 7442983, 12067950, 19548104], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891, 2113455486203871508472653286235063597, 15808972508949834279587751369644355905353938], (12651 : ℚ) / 76, ⟨332, 18, (35 : ℚ) / 38⟩⟩,
  ⟨3, 7, 147, (148225 : ℚ) / 139, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 595102, 2299361, 4448490, 7442983, 12067950, 19548104], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920, 3716839359812359166869754902364120640, 27802530804657857671497464611938586461778560], (7351 : ℚ) / 45, ⟨326, 18, (32 : ℚ) / 45⟩⟩,
  ⟨3, 7, 165, (166375 : ℚ) / 139, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004, (4977361 : ℚ) / 25462116], [176167, 1205236, 2502927, 4448490, 7442983, 12067950, 19548104], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607, 6293469645307932439089565141992051969, 47076122141228712065985567055132415504123226], (8538 : ℚ) / 53, ⟨322, 18, (10 : ℚ) / 53⟩⟩,
  ⟨4, 6, 135, (6534000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 2502927, 4448490, 7442983], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830], (8461 : ℚ) / 52, ⟨325, 18, (11 : ℚ) / 26⟩⟩,
  ⟨4, 6, 625, (30250000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 2502927, 4448490, 7442983], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 354207122098674751264265747981971830], (28067 : ℚ) / 164, ⟨342, 18, (23 : ℚ) / 82⟩⟩,
  ⟨4, 6, 875, (42350000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 4448490, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310, 901276776584873739984706024064412600], (8057 : ℚ) / 48, ⟨335, 18, (17 : ℚ) / 24⟩⟩,
  ⟨4, 6, 1225, (59290000 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 2502927, 6733302, 12067950], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 257197981378082038964283363750, 1362215733662114453204281248682464668], (11218 : ℚ) / 67, ⟨334, 18, (58 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 1255489, 3992066, 7442983, 12067950], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891, 2113455486203871508472653286235063597], (13897 : ℚ) / 84, ⟨330, 18, (37 : ℚ) / 42⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 595102, 2299361, 4448490, 7442983, 12067950], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920, 3716839359812359166869754902364120640], (20301 : ℚ) / 124, ⟨327, 18, (27 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5407, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100, (29929 : ℚ) / 248004], [176167, 1205236, 2502927, 4448490, 7442983, 12067950], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607, 6293469645307932439089565141992051969], (19781 : ℚ) / 123, ⟨321, 18, (79 : ℚ) / 123⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 595102, 1255489, 2502927, 4448490], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310], (29781 : ℚ) / 184, ⟨323, 18, (65 : ℚ) / 92⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 595102, 1255489, 2502927, 4448490], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 118286174687559714203461403310], (4420 : ℚ) / 27, ⟨327, 18, (11 : ℚ) / 27⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 2502927, 7442983], [176167, 73802522145, 48738226191770115, 60797915404209328715370, 300345106780056719576335860720], (4057 : ℚ) / 25, ⟨324, 18, (14 : ℚ) / 25⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 1255489, 3992066, 7442983], [176167, 73802522145, 48738226191770115, 133375908817195685996355, 456966608886911303036898054891], (26515 : ℚ) / 162, ⟨327, 18, (28 : ℚ) / 81⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 595102, 2299361, 4448490, 7442983], [176167, 73802522145, 125778612588315555, 268374872404033507189440, 803646676789771509044227753920], (11462 : ℚ) / 71, ⟨322, 18, (62 : ℚ) / 71⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4381, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (3636649 : ℚ) / 48860100], [176167, 1205236, 2502927, 4448490, 7442983], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1360759902785886350992248191607], (13793 : ℚ) / 87, ⟨317, 18, (7 : ℚ) / 87⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 595102, 1255489, 2502927], [176167, 73802522145, 48738226191770115, 60797915404209328715370], (10033 : ℚ) / 66, ⟨304, 18, (1 : ℚ) / 33⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 595102, 1255489, 2502927], [176167, 73802522145, 48738226191770115, 60797915404209328715370], (25841 : ℚ) / 164, ⟨315, 18, (11 : ℚ) / 82⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684], [176167, 595102, 1255489, 4448490], [176167, 73802522145, 48738226191770115, 155621204968548168965115], (16693 : ℚ) / 106, ⟨314, 18, (51 : ℚ) / 53⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 595102, 2299361, 4448490], [176167, 73802522145, 125778612588315555, 268374872404033507189440], (24235 : ℚ) / 156, ⟨310, 18, (55 : ℚ) / 78⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3569, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 1205236, 2502927, 4448490], [176167, 181287998523, 233567763868873273, 454420799376016691637699], (14639 : ℚ) / 94, ⟨311, 18, (22 : ℚ) / 47⟩⟩,
  ⟨7, 3, 823543, (9964870300 : ℚ) / 729, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484], [176167, 595102, 1255489], [176167, 73802522145, 48738226191770115], (4916 : ℚ) / 33, ⟨297, 18, (31 : ℚ) / 33⟩⟩,
  ⟨7, 3, 1058841, (1423552900 : ℚ) / 81, [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (1525225 : ℚ) / 121484484], [176167, 595102, 1255489], [176167, 73802522145, 48738226191770115], (8119 : ℚ) / 54, ⟨300, 18, (19 : ℚ) / 27⟩⟩,
  ⟨7, 3, 4782969, (79388100 : ℚ), [(10609 : ℚ) / 6022116, (729 : ℚ) / 122500, (34969 : ℚ) / 1397124], [176167, 595102, 2502927], [176167, 73802522145, 140802296811284625], (8863 : ℚ) / 58, ⟨305, 18, (18 : ℚ) / 29⟩⟩,
  ⟨7, 3, 5845851, (97029900 : ℚ), [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 1205236, 2502927], [176167, 181287998523, 233567763868873273], (3476 : ℚ) / 23, ⟨302, 18, (6 : ℚ) / 23⟩⟩
]

theorem cells_11_P_baseLcm_i3_ok_p1_p1 :
    ((cells_11_P_baseLcm_i3.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i3_ok_p1_p2 :
    ((cells_11_P_baseLcm_i3.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i3_ok_p1 :
    (cells_11_P_baseLcm_i3.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i3.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i3_ok_p1_p1 cells_11_P_baseLcm_i3_ok_p1_p2

theorem cells_11_P_baseLcm_i3_ok_p2_p1 :
    ((cells_11_P_baseLcm_i3.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i3_ok_p2_p2 :
    ((cells_11_P_baseLcm_i3.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i3_ok_p2 :
    (cells_11_P_baseLcm_i3.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i3.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i3_ok_p2_p1 cells_11_P_baseLcm_i3_ok_p2_p2

theorem cells_11_P_baseLcm_i3_ok :
    cells_11_P_baseLcm_i3.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i3 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i3_ok_p1 cells_11_P_baseLcm_i3_ok_p2

theorem schurSqrt_11_P_baseLcm_i4_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((2063 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (2063 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 5443) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i4_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((6629 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (6629 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 5443) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i4_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((2667 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (2667 : ℚ) / 50) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 9629) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i4_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((4323 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (4323 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 9629) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i4_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((3503 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (3503 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 9629) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i4_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((29 : ℚ) / 20 : ℚ) : ℝ) →
      (((57 : ℚ) / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 5) (W_hi := (29 : ℚ) / 20) (H_val := (57 : ℚ) / 2) (t0Num := 35) (t0Den := 64) (s2_lo_num := 149) (s2_lo_den := 80) (R_hi_num := 8359) (R_hi_den := 20000) sqrtGridOk_11_n320 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i4 : List CellRowHkz3 := [
  ⟨2, 8, 9, (108900 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 12032154, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 1626596905341539550884102979967691950392144, 12121507494000905274798693757515918281990982969504], (19439 : ℚ) / 110, ⟨353, 18, (24 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (5650129 : ℚ) / 17388900], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 12032154, 32492733], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 1626596905341539550884102979967691950392144, 33281114482896091962488708865764378598662543291376], (19137 : ℚ) / 110, ⟨347, 18, (52 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 18510412, 32492733], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 3912529143526799560613830168087138632798768, 54313702555573029699999906030813997206328718105856], (17813 : ℚ) / 104, ⟨342, 18, (29 : ℚ) / 52⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 598693, 1255489, 2502927, 4448490, 11098425, 19484220, 32492733], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 789023910898112510770318652654742480, 6569116545492723294137911487183932333881600, 85454437980557182377195845373881517156419134060800], (37133 : ℚ) / 220, ⟨337, 18, (63 : ℚ) / 110⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 598693, 1255489, 2502927, 6717471, 12032154, 19484220, 32492733], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 257026592095830168993702607104, 1356213230894995910446915469629271232, 10106590506702748594380503576098324752765312, 131471713992119292225730507716221546824569347101056], (104177 : ℚ) / 626, ⟨332, 18, (261 : ℚ) / 313⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 598693, 1255489, 3982976, 7422431, 12032154, 19484220, 32492733], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824, 2098979607480891334804510657471354752, 15641734567601695965791310517179928721317632, 203475707465196040793043818149771826110333793001216], (11153 : ℚ) / 68, ⟨328, 18, (1 : ℚ) / 34⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 598693, 2301364, 4448490, 7422431, 12032154, 19484220, 32492733], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624, 3703786974386755913486985027020794152, 27600864983070414593195302562370741393118032, 359046210943516268150970804921533100232014029806416], (7401 : ℚ) / 46, ⟨321, 18, (18 : ℚ) / 23⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 2063, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 1205236, 2502927, 4448490, 7422431, 12032154, 19484220, 32492733], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759, 6229674836924793962313427068383102757, 46423948043302801643561171199777395029945962, 603906531632629058116686861847529840353187435974506], (5057 : ℚ) / 32, ⟨316, 18, (1 : ℚ) / 16⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 1626596905341539550884102979967691950392144], (10181 : ℚ) / 60, ⟨339, 18, (11 : ℚ) / 30⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 1626596905341539550884102979967691950392144], (24149 : ℚ) / 140, ⟨344, 18, (69 : ℚ) / 70⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 4448490, 7422431, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328, 4256149156962928791582230341962310343295792], (17455 : ℚ) / 101, ⟨345, 18, (65 : ℚ) / 101⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 4448490, 11098425, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 789023910898112510770318652654742480, 6569116545492723294137911487183932333881600], (28633 : ℚ) / 168, ⟨340, 18, (73 : ℚ) / 84⟩⟩,
  ⟨3, 7, 147, (1016400 : ℚ) / 947, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 2502927, 6717471, 12032154, 19484220], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 257026592095830168993702607104, 1356213230894995910446915469629271232, 10106590506702748594380503576098324752765312], (19599 : ℚ) / 116, ⟨337, 18, (53 : ℚ) / 58⟩⟩,
  ⟨3, 7, 147, (1016400 : ℚ) / 947, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 1255489, 3982976, 7422431, 12032154, 19484220], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824, 2098979607480891334804510657471354752, 15641734567601695965791310517179928721317632], (18321 : ℚ) / 110, ⟨333, 18, (6 : ℚ) / 55⟩⟩,
  ⟨3, 7, 147, (1016400 : ℚ) / 947, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 598693, 2301364, 4448490, 7422431, 12032154, 19484220], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624, 3703786974386755913486985027020794152, 27600864983070414593195302562370741393118032], (26149 : ℚ) / 160, ⟨326, 18, (69 : ℚ) / 80⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6629, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 1205236, 2502927, 4448490, 7422431, 12032154, 19484220], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759, 6229674836924793962313427068383102757, 46423948043302801643561171199777395029945962], (24181 : ℚ) / 150, ⟨322, 18, (31 : ℚ) / 75⟩⟩,
  ⟨4, 6, 135, (1089000 : ℚ) / 889, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 2502927, 4448490, 7422431], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328], (22793 : ℚ) / 140, ⟨325, 18, (43 : ℚ) / 70⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 2667, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 2502927, 4448490, 7422431], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 352862179645401589397910238851161328], (18151 : ℚ) / 106, ⟨342, 18, (25 : ℚ) / 53⟩⟩,
  ⟨4, 6, 875, (3025000 : ℚ) / 381, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 4448490, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808, 899812137745289768377958255932768512], (24351 : ℚ) / 145, ⟨335, 18, (127 : ℚ) / 145⟩⟩,
  ⟨4, 6, 1225, (4235000 : ℚ) / 381, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 2502927, 6717471, 12032154], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 257026592095830168993702607104, 1356213230894995910446915469629271232], (7874 : ℚ) / 47, ⟨335, 18, (3 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1323, (1524600 : ℚ) / 127, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 1255489, 3982976, 7422431, 12032154], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824, 2098979607480891334804510657471354752], (7781 : ℚ) / 47, ⟨331, 18, (5 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1701, (1960200 : ℚ) / 127, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 598693, 2301364, 4448490, 7422431, 12032154], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624, 3703786974386755913486985027020794152], (13924 : ℚ) / 85, ⟨327, 18, (53 : ℚ) / 85⟩⟩,
  ⟨4, 6, 1701, (1960200 : ℚ) / 127, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 1205236, 2502927, 4448490, 7422431, 12032154], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759, 6229674836924793962313427068383102757], (16739 : ℚ) / 104, ⟨321, 18, (47 : ℚ) / 52⟩⟩,
  ⟨5, 5, 3125, (13750000 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 598693, 1255489, 2502927, 4448490], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808], (26877 : ℚ) / 166, ⟨323, 18, (68 : ℚ) / 83⟩⟩,
  ⟨5, 5, 4375, (19250000 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 598693, 1255489, 2502927, 4448490], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 118651371915381505348596437808], (4094 : ℚ) / 25, ⟨327, 18, (13 : ℚ) / 25⟩⟩,
  ⟨5, 5, 8575, (37730000 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 2502927, 7422431], [176167, 74435137842, 48888700794074232, 60985623141158371817616, 300019016985421174790249182464], (23055 : ℚ) / 142, ⟨324, 18, (51 : ℚ) / 71⟩⟩,
  ⟨5, 5, 16807, (73950800 : ℚ) / 393, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 1255489, 3982976, 7422431], [176167, 74435137842, 48888700794074232, 133343295862727144814984, 455337469839487391065474141824], (7697 : ℚ) / 47, ⟨327, 18, (25 : ℚ) / 47⟩⟩,
  ⟨5, 5, 19683, (28868400 : ℚ) / 131, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 598693, 2301364, 4448490, 7422431], [176167, 74435137842, 126738550584575982, 270171057346893493501464, 803472784457277782957237349624], (7268 : ℚ) / 45, ⟨323, 18, (1 : ℚ) / 45⟩⟩,
  ⟨5, 5, 19683, (28868400 : ℚ) / 131, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684, (908209 : ℚ) / 12236004], [176167, 1205236, 2502927, 4448490, 7422431], [176167, 181287998523, 233567763868873273, 454420799376016691637699, 1351420646517110455945710201759], (24115 : ℚ) / 152, ⟨317, 18, (23 : ℚ) / 76⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 598693, 1255489, 2502927], [176167, 74435137842, 48888700794074232, 60985623141158371817616], (15058 : ℚ) / 99, ⟨304, 18, (20 : ℚ) / 99⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 598693, 1255489, 2502927], [176167, 74435137842, 48888700794074232, 60985623141158371817616], (11351 : ℚ) / 72, ⟨315, 18, (11 : ℚ) / 36⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484, (20449 : ℚ) / 459684], [176167, 598693, 1255489, 4448490], [176167, 74435137842, 48888700794074232, 156101670524179816850232], (35295 : ℚ) / 224, ⟨315, 18, (15 : ℚ) / 112⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 598693, 2301364, 4448490], [176167, 74435137842, 126738550584575982, 270171057346893493501464], (6683 : ℚ) / 43, ⟨310, 18, (36 : ℚ) / 43⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3503, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124, (20449 : ℚ) / 459684], [176167, 1205236, 2502927, 4448490], [176167, 181287998523, 233567763868873273, 454420799376016691637699], (7636 : ℚ) / 49, ⟨311, 18, (33 : ℚ) / 49⟩⟩,
  ⟨7, 3, 823543, (797189624 : ℚ) / 57, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484], [176167, 598693, 1255489], [176167, 74435137842, 48888700794074232], (20871 : ℚ) / 140, ⟨298, 18, (11 : ℚ) / 70⟩⟩,
  ⟨7, 3, 1058841, (341652696 : ℚ) / 19, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (1525225 : ℚ) / 121484484], [176167, 598693, 1255489], [176167, 74435137842, 48888700794074232], (15347 : ℚ) / 102, ⟨300, 18, (47 : ℚ) / 51⟩⟩,
  ⟨7, 3, 4782969, (1543304664 : ℚ) / 19, [(10609 : ℚ) / 6022116, (237169 : ℚ) / 39614436, (34969 : ℚ) / 1397124], [176167, 598693, 2502927], [176167, 74435137842, 141741920273423028], (38072 : ℚ) / 249, ⟨305, 18, (199 : ℚ) / 249⟩⟩,
  ⟨7, 3, 5845851, (1886261256 : ℚ) / 19, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (34969 : ℚ) / 1397124], [176167, 1205236, 2502927], [176167, 181287998523, 233567763868873273], (5899 : ℚ) / 39, ⟨302, 18, (20 : ℚ) / 39⟩⟩
]

theorem cells_11_P_baseLcm_i4_ok_p1_p1 :
    ((cells_11_P_baseLcm_i4.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i4_ok_p1_p2 :
    ((cells_11_P_baseLcm_i4.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i4_ok_p1 :
    (cells_11_P_baseLcm_i4.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i4.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i4_ok_p1_p1 cells_11_P_baseLcm_i4_ok_p1_p2

theorem cells_11_P_baseLcm_i4_ok_p2_p1 :
    ((cells_11_P_baseLcm_i4.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i4_ok_p2_p2 :
    ((cells_11_P_baseLcm_i4.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i4_ok_p2 :
    (cells_11_P_baseLcm_i4.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i4.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i4_ok_p2_p1 cells_11_P_baseLcm_i4_ok_p2_p2

theorem cells_11_P_baseLcm_i4_ok :
    cells_11_P_baseLcm_i4.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i4 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i4_ok_p1 cells_11_P_baseLcm_i4_ok_p2

theorem schurSqrt_11_P_baseLcm_i5_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((2058 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (2058 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 5861) (R_hi_den := 10000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i5_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((6587 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (6587 : ℚ) / 100) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 5227) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i5_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((1323 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (1323 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 5227) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i5_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((213 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (213 : ℚ) / 5) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 9171) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i5_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((863 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (863 : ℚ) / 25) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 9171) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i5_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((29 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((3 : ℚ) / 2 : ℚ) : ℝ) →
      (((1399 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (29 : ℚ) / 20) (W_hi := (3 : ℚ) / 2) (H_val := (1399 : ℚ) / 50) (t0Num := 35) (t0Den := 64) (s2_lo_num := 19273) (s2_lo_den := 10000) (R_hi_num := 9171) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i5 : List CellRowHkz3 := [
  ⟨2, 8, 9, (18150 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 12032154, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 1623317513365220604301859211726324487936000, 12097069248553506047817338768492544021515275776000], (24037 : ℚ) / 136, ⟨353, 18, (33 : ℚ) / 68⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (5650129 : ℚ) / 17388900], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 12032154, 32492733], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 1623317513365220604301859211726324487936000, 33214016224292652026745930248404188565049074944000], (58811 : ℚ) / 338, ⟨347, 18, (168 : ℚ) / 169⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 18510412, 32492733], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 3904641069574204810420828584341502324992000, 54204200367427946066437111560911154654991338349714], (20899 : ℚ) / 122, ⟨342, 18, (37 : ℚ) / 61⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 604113, 1252093, 2496413, 4436761, 11091884, 19484220, 32492733], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 784951686725855690084032940195660800, 6540310153669147237301673058281916901068800, 85079709658037099535352898900410073672473198694400], (29713 : ℚ) / 176, ⟨337, 18, (57 : ℚ) / 88⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 604113, 1252093, 2496413, 6713838, 12032154, 19484220, 32492733], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 256362549118403608802435360000, 1353634057177926404053535446478471314, 10087370333937681306149613680497035811034724, 131221688124842668460904229507723536809310750605412], (9820 : ℚ) / 59, ⟨332, 18, (52 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 604113, 1252093, 3981082, 7422431, 12032154, 19484220, 32492733], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307, 2099679634859298359046776093506453961, 15646951217827392085308272536032266343333426, 203543568327473461697829772292518705146715335455538], (18863 : ℚ) / 115, ⟨328, 18, (6 : ℚ) / 115⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 604113, 2299199, 4436761, 7422431, 12032154, 19484220, 32492733], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130, 3732615012750873496972213639138478990, 27815693427610350857087736204960128573093340, 361840809557083808058986958562794497024756163603420], (24451 : ℚ) / 152, ⟨321, 18, (55 : ℚ) / 76⟩⟩,
  ⟨2, 8, 15, (30250 : ℚ) / 343, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676, (5650129 : ℚ) / 17388900], [176167, 1202355, 2496413, 4436761, 7422431, 12032154, 19484220, 32492733], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680, 6202603943081627317324431257714025640, 46222213955704530156104605144947928194972240, 601282271131563804694578785387922008247362918679120], (16123 : ℚ) / 102, ⟨316, 18, (7 : ℚ) / 51⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 1623317513365220604301859211726324487936000], (20707 : ℚ) / 122, ⟨339, 18, (28 : ℚ) / 61⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 1623317513365220604301859211726324487936000], (22085 : ℚ) / 128, ⟨345, 18, (5 : ℚ) / 64⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 4436761, 7422431, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000, 4247568308598145890228440650240643899648000], (11755 : ℚ) / 68, ⟨345, 18, (25 : ℚ) / 34⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 4436761, 11091884, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 784951686725855690084032940195660800, 6540310153669147237301673058281916901068800], (13469 : ℚ) / 79, ⟨340, 18, (78 : ℚ) / 79⟩⟩,
  ⟨3, 7, 147, (1016400 : ℚ) / 941, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 2496413, 6713838, 12032154, 19484220], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 256362549118403608802435360000, 1353634057177926404053535446478471314, 10087370333937681306149613680497035811034724], (71657 : ℚ) / 424, ⟨338, 18, (1 : ℚ) / 212⟩⟩,
  ⟨3, 7, 147, (1016400 : ℚ) / 941, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 1252093, 3981082, 7422431, 12032154, 19484220], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307, 2099679634859298359046776093506453961, 15646951217827392085308272536032266343333426], (18991 : ℚ) / 114, ⟨333, 18, (10 : ℚ) / 57⟩⟩,
  ⟨3, 7, 147, (1016400 : ℚ) / 941, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 604113, 2299199, 4436761, 7422431, 12032154, 19484220], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130, 3732615012750873496972213639138478990, 27815693427610350857087736204960128573093340], (23533 : ℚ) / 144, ⟨326, 18, (61 : ℚ) / 72⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6587, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324, (1243225 : ℚ) / 6380676], [176167, 1202355, 2496413, 4436761, 7422431, 12032154, 19484220], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680, 6202603943081627317324431257714025640, 46222213955704530156104605144947928194972240], (10321 : ℚ) / 64, ⟨322, 18, (17 : ℚ) / 32⟩⟩,
  ⟨4, 6, 135, (60500 : ℚ) / 49, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 2496413, 4436761, 7422431], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000], (15309 : ℚ) / 94, ⟨325, 18, (34 : ℚ) / 47⟩⟩,
  ⟨4, 6, 625, (7562500 : ℚ) / 1323, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 2496413, 4436761, 7422431], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 352150772045352964657932637541632000], (5310 : ℚ) / 31, ⟨342, 18, (18 : ℚ) / 31⟩⟩,
  ⟨4, 6, 875, (1512500 : ℚ) / 189, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 4436761, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600, 895853697474225078555938516197452800], (29905 : ℚ) / 178, ⟨336, 18, (1 : ℚ) / 89⟩⟩,
  ⟨4, 6, 1225, (302500 : ℚ) / 27, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 2496413, 6713838, 12032154], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 256362549118403608802435360000, 1353634057177926404053535446478471314], (21451 : ℚ) / 128, ⟨335, 18, (11 : ℚ) / 64⟩⟩,
  ⟨4, 6, 1323, (12100 : ℚ), [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 1252093, 3981082, 7422431, 12032154], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307, 2099679634859298359046776093506453961], (19209 : ℚ) / 116, ⟨331, 18, (11 : ℚ) / 58⟩⟩,
  ⟨4, 6, 1701, (108900 : ℚ) / 7, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 604113, 2299199, 4436761, 7422431, 12032154], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130, 3732615012750873496972213639138478990], (33254 : ℚ) / 203, ⟨327, 18, (127 : ℚ) / 203⟩⟩,
  ⟨4, 6, 1701, (108900 : ℚ) / 7, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004, (4305625 : ℚ) / 35784324], [176167, 1202355, 2496413, 4436761, 7422431, 12032154], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680, 6202603943081627317324431257714025640], (24797 : ℚ) / 154, ⟨322, 18, (3 : ℚ) / 77⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 604113, 1252093, 2496413, 4436761], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600], (21063 : ℚ) / 130, ⟨324, 18, (3 : ℚ) / 65⟩⟩,
  ⟨5, 5, 4375, (10587500 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 604113, 1252093, 2496413, 4436761], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 117946984109212660695231769600], (27203 : ℚ) / 166, ⟨327, 18, (62 : ℚ) / 83⟩⟩,
  ⟨5, 5, 8575, (20751500 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 2496413, 7422431], [176167, 75389962982, 48851188213076360, 60786510517295176275200, 299435444965385349644808153600], (11534 : ℚ) / 71, ⟨324, 18, (64 : ℚ) / 71⟩⟩,
  ⟨5, 5, 16807, (40672940 : ℚ) / 213, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 1252093, 3981082, 7422431], [176167, 75389962982, 48851188213076360, 133314355270415042600040, 455489328720901095151872703307], (9503 : ℚ) / 58, ⟨327, 18, (20 : ℚ) / 29⟩⟩,
  ⟨5, 5, 19683, (15877620 : ℚ) / 71, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 604113, 2299199, 4436761, 7422431], [176167, 75389962982, 127792470791306452, 271204296122003639289239, 809726530802582605716702205130], (19709 : ℚ) / 122, ⟨323, 18, (6 : ℚ) / 61⟩⟩,
  ⟨5, 5, 19683, (15877620 : ℚ) / 71, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (908209 : ℚ) / 12236004], [176167, 1202355, 2496413, 4436761, 7422431], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1345548082407907658947062818680], (6509 : ℚ) / 41, ⟨317, 18, (21 : ℚ) / 41⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 604113, 1252093, 2496413], [176167, 75389962982, 48851188213076360, 60786510517295176275200], (57227 : ℚ) / 376, ⟨304, 18, (75 : ℚ) / 188⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 604113, 1252093, 2496413], [176167, 75389962982, 48851188213076360, 60786510517295176275200], (52689 : ℚ) / 334, ⟨315, 18, (84 : ℚ) / 167⟩⟩,
  ⟨6, 4, 151263, (1830282300 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164], [176167, 604113, 1252093, 4436761], [176167, 75389962982, 48851188213076360, 155574815864161465248480], (79779 : ℚ) / 506, ⟨315, 18, (84 : ℚ) / 253⟩⟩,
  ⟨6, 4, 177147, (2143478700 : ℚ) / 863, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 604113, 2299199, 4436761], [176167, 75389962982, 127792470791306452, 271204296122003639289239], (3576 : ℚ) / 23, ⟨310, 18, (22 : ℚ) / 23⟩⟩,
  ⟨6, 4, 321489, (3890016900 : ℚ) / 863, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 1202355, 2496413, 4436761], [176167, 180780461396, 232261801352180123, 450668721730099997302804], (4211 : ℚ) / 27, ⟨311, 18, (25 : ℚ) / 27⟩⟩,
  ⟨7, 3, 823543, (19929740600 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196], [176167, 604113, 1252093], [176167, 75389962982, 48851188213076360], (5669 : ℚ) / 38, ⟨298, 18, (7 : ℚ) / 19⟩⟩,
  ⟨7, 3, 1058841, (25623952200 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (380689 : ℚ) / 30404196], [176167, 604113, 1252093], [176167, 75389962982, 48851188213076360], (12497 : ℚ) / 83, ⟨301, 18, (11 : ℚ) / 83⟩⟩,
  ⟨7, 3, 4782969, (115747849800 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (954529 : ℚ) / 158004900, (2235025 : ℚ) / 89529444], [176167, 604113, 2496413], [176167, 75389962982, 142660426950838600], (4436 : ℚ) / 29, ⟨305, 18, (27 : ℚ) / 29⟩⟩,
  ⟨7, 3, 5845851, (141469594200 : ℚ) / 1399, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 1202355, 2496413], [176167, 180780461396, 232261801352180123], (15593 : ℚ) / 103, ⟨302, 18, (80 : ℚ) / 103⟩⟩
]

theorem cells_11_P_baseLcm_i5_ok_p1_p1 :
    ((cells_11_P_baseLcm_i5.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i5_ok_p1_p2 :
    ((cells_11_P_baseLcm_i5.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i5_ok_p1 :
    (cells_11_P_baseLcm_i5.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i5.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i5_ok_p1_p1 cells_11_P_baseLcm_i5_ok_p1_p2

theorem cells_11_P_baseLcm_i5_ok_p2_p1 :
    ((cells_11_P_baseLcm_i5.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i5_ok_p2_p2 :
    ((cells_11_P_baseLcm_i5.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i5_ok_p2 :
    (cells_11_P_baseLcm_i5.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i5.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i5_ok_p2_p1 cells_11_P_baseLcm_i5_ok_p2_p2

theorem cells_11_P_baseLcm_i5_ok :
    cells_11_P_baseLcm_i5.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i5 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i5_ok_p1 cells_11_P_baseLcm_i5_ok_p2

theorem schurSqrt_11_P_baseLcm_i6_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((823 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (823 : ℚ) / 10) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 11337) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i6_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((6549 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (6549 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 11337) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i6_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((5253 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (5253 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 5019) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i6_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((211 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (211 : ℚ) / 5) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 5019) (R_hi_den := 10000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i6_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((3399 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (3399 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 1747) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i6_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((3 : ℚ) / 2 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((31 : ℚ) / 20 : ℚ) : ℝ) →
      (((551 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (3 : ℚ) / 2) (W_hi := (31 : ℚ) / 20) (H_val := (551 : ℚ) / 20) (t0Num := 9) (t0Den := 16) (s2_lo_num := 4981) (s2_lo_den := 2500) (R_hi_num := 1747) (R_hi_den := 4000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i6 : List CellRowHkz3 := [
  ⟨2, 8, 9, (43560 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 12032154, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 1626185090977626955397007235218833043148800, 12014969347397647124706508739972999590489276723200], (36417 : ℚ) / 206, ⟨353, 18, (58 : ℚ) / 103⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (1089 : ℚ) / 3364], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 12032154, 32372175], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 1626185090977626955397007235218833043148800, 33076638900371842802941190501503003693140498124800], (8179 : ℚ) / 47, ⟨348, 18, (2 : ℚ) / 47⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 18445665, 32372175], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 3878686320191805581886213724978278806937600, 53628977114101664681761025464811057479876843929600], (40099 : ℚ) / 234, ⟨342, 18, (85 : ℚ) / 117⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 609573, 1252093, 2496413, 4436761, 11063743, 19420593, 32372175], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 784934880748545549401664187665100800, 6512515856618964280893774991554614756264228, 84347383143300758639066760092668900494166162608696], (17225 : ℚ) / 102, ⟨337, 18, (38 : ℚ) / 51⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 609573, 1252093, 2496413, 6713838, 12032154, 19420593, 32372175], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 257445662068172750785807040000, 1359353061695629200397018645064404114, 10043497175801392913752148040921000867638046, 130079177239160156036679873028127698259285299088772], (16649 : ℚ) / 100, ⟨332, 18, (49 : ℚ) / 50⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 609573, 1252093, 3972021, 7401943, 12032154, 19420593, 32372175], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000, 2103880766188292153566371353311200000, 15544394704255459090803767195287249216800000, 201324502652530327362190436738672821785820977600000], (9353 : ℚ) / 57, ⟨328, 18, (10 : ℚ) / 57⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 609573, 2302245, 4436761, 7401943, 12032154, 19420593, 32372175], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006, 3760247005010407439205069682913944266, 27782355621452089729712865842959019458740774, 359825456984397699205734018420082863159476751204468], (10619 : ℚ) / 66, ⟨321, 18, (26 : ℚ) / 33⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 823, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 1202355, 2496413, 4436761, 7401943, 12032154, 19420593, 32372175], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328, 6187419401398704772425868042765379208, 45715370814650844890077408056021395590176312, 592086373766357218963118536785021698740606899325584], (13285 : ℚ) / 84, ⟨316, 18, (13 : ℚ) / 42⟩⟩,
  ⟨3, 7, 27, (435600 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 1626185090977626955397007235218833043148800], (51265 : ℚ) / 302, ⟨339, 18, (76 : ℚ) / 151⟩⟩,
  ⟨3, 7, 45, (726000 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 1626185090977626955397007235218833043148800], (7075 : ℚ) / 41, ⟨345, 18, (5 : ℚ) / 41⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6549, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 4436761, 7401943, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800, 4221092611908670297634868261416775121920000], (18331 : ℚ) / 106, ⟨345, 18, (46 : ℚ) / 53⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6549, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 4436761, 11063743, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 784934880748545549401664187665100800, 6512515856618964280893774991554614756264228], (8698 : ℚ) / 51, ⟨341, 18, (5 : ℚ) / 51⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 2496413, 6713838, 12032154, 19420593], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 257445662068172750785807040000, 1359353061695629200397018645064404114, 10043497175801392913752148040921000867638046], (14539 : ℚ) / 86, ⟨338, 18, (5 : ℚ) / 43⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 1252093, 3972021, 7401943, 12032154, 19420593], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000, 2103880766188292153566371353311200000, 15544394704255459090803767195287249216800000], (10166 : ℚ) / 61, ⟨333, 18, (19 : ℚ) / 61⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 609573, 2302245, 4436761, 7401943, 12032154, 19420593], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006, 3760247005010407439205069682913944266, 27782355621452089729712865842959019458740774], (25827 : ℚ) / 158, ⟨326, 18, (73 : ℚ) / 79⟩⟩,
  ⟨3, 7, 165, (2662000 : ℚ) / 2183, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324, (552049 : ℚ) / 2842596], [176167, 1202355, 2496413, 4436761, 7401943, 12032154, 19420593], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328, 6187419401398704772425868042765379208, 45715370814650844890077408056021395590176312], (23881 : ℚ) / 148, ⟨322, 18, (53 : ℚ) / 74⟩⟩,
  ⟨4, 6, 135, (2178000 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 2496413, 4436761, 7401943], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800], (45291 : ℚ) / 278, ⟨325, 18, (116 : ℚ) / 139⟩⟩,
  ⟨4, 6, 625, (30250000 : ℚ) / 5253, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 2496413, 4436761, 7401943], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 351211875868643341609487609791180800], (13879 : ℚ) / 81, ⟨342, 18, (56 : ℚ) / 81⟩⟩,
  ⟨4, 6, 875, (42350000 : ℚ) / 5253, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 4436761, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400, 899638613579052670749151628802099200], (21843 : ℚ) / 130, ⟨336, 18, (3 : ℚ) / 65⟩⟩,
  ⟨4, 6, 1225, (59290000 : ℚ) / 5253, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 2496413, 6713838, 12032154], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 257445662068172750785807040000, 1359353061695629200397018645064404114], (9721 : ℚ) / 58, ⟨335, 18, (6 : ℚ) / 29⟩⟩,
  ⟨4, 6, 1323, (21344400 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 1252093, 3972021, 7401943, 12032154], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000, 2103880766188292153566371353311200000], (29978 : ℚ) / 181, ⟨331, 18, (45 : ℚ) / 181⟩⟩,
  ⟨4, 6, 1701, (27442800 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 609573, 2302245, 4436761, 7401943, 12032154], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006, 3760247005010407439205069682913944266], (48161 : ℚ) / 294, ⟨327, 18, (92 : ℚ) / 147⟩⟩,
  ⟨4, 6, 1701, (27442800 : ℚ) / 1751, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556, (4305625 : ℚ) / 35784324], [176167, 1202355, 2496413, 4436761, 7401943, 12032154], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328, 6187419401398704772425868042765379208], (10953 : ℚ) / 68, ⟨322, 18, (5 : ℚ) / 34⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 609573, 1252093, 2496413, 4436761], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400], (9399 : ℚ) / 58, ⟨324, 18, (3 : ℚ) / 29⟩⟩,
  ⟨5, 5, 4375, (10587500 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 609573, 1252093, 2496413, 4436761], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 118445301458272491067829094400], (28519 : ℚ) / 174, ⟨327, 18, (70 : ℚ) / 87⟩⟩,
  ⟨5, 5, 8575, (20751500 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 2496413, 7401943], [176167, 76351834802, 49057580896981040, 61043329061731447692800, 299449882012195468600461184000], (33963 : ℚ) / 209, ⟨325, 18, (1 : ℚ) / 209⟩⟩,
  ⟨5, 5, 16807, (40672940 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 1252093, 3972021, 7401943], [176167, 76351834802, 49057580896981040, 133433087893963846165120, 454381186124842291974679200000], (16391 : ℚ) / 100, ⟨327, 18, (41 : ℚ) / 50⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 211, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 609573, 2302245, 4436761, 7401943], [176167, 76351834802, 129238612917970944, 273882470413173628101033, 812111371384675004919877233006], (8564 : ℚ) / 53, ⟨323, 18, (9 : ℚ) / 53⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 211, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164, (403225 : ℚ) / 5447556], [176167, 1202355, 2496413, 4436761, 7401943], [176167, 180780461396, 232261801352180123, 450668721730099997302804, 1336314781637101370202322970328], (25733 : ℚ) / 162, ⟨317, 18, (56 : ℚ) / 81⟩⟩,
  ⟨6, 4, 21875, (96250000 : ℚ) / 309, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 609573, 1252093, 2496413], [176167, 76351834802, 49057580896981040, 61043329061731447692800], (9897 : ℚ) / 65, ⟨304, 18, (34 : ℚ) / 65⟩⟩,
  ⟨6, 4, 60025, (264110000 : ℚ) / 309, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 609573, 1252093, 2496413], [176167, 76351834802, 49057580896981040, 61043329061731447692800], (11836 : ℚ) / 75, ⟨315, 18, (47 : ℚ) / 75⟩⟩,
  ⟨6, 4, 151263, (221852400 : ℚ) / 103, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196, (2941225 : ℚ) / 66292164], [176167, 609573, 1252093, 4436761], [176167, 76351834802, 49057580896981040, 156232108040026814694720], (17981 : ℚ) / 114, ⟨315, 18, (26 : ℚ) / 57⟩⟩,
  ⟨6, 4, 177147, (259815600 : ℚ) / 103, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 609573, 2302245, 4436761], [176167, 76351834802, 129238612917970944, 273882470413173628101033], (8242 : ℚ) / 53, ⟨311, 18, (1 : ℚ) / 53⟩⟩,
  ⟨6, 4, 321489, (471517200 : ℚ) / 103, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444, (2941225 : ℚ) / 66292164], [176167, 1202355, 2496413, 4436761], [176167, 180780461396, 232261801352180123, 450668721730099997302804], (16229 : ℚ) / 104, ⟨312, 18, (5 : ℚ) / 52⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 551, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196], [176167, 609573, 1252093], [176167, 76351834802, 49057580896981040], (18805 : ℚ) / 126, ⟨298, 18, (31 : ℚ) / 63⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 551, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (380689 : ℚ) / 30404196], [176167, 609573, 1252093], [176167, 76351834802, 49057580896981040], (22293 : ℚ) / 148, ⟨301, 18, (19 : ℚ) / 74⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 551, [(10609 : ℚ) / 6022116, (60025 : ℚ) / 9847044, (2235025 : ℚ) / 89529444], [176167, 609573, 2496413], [176167, 76351834802, 144063695977805680], (46511 : ℚ) / 304, ⟨305, 18, (151 : ℚ) / 152⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 551, [(10609 : ℚ) / 6022116, (380689 : ℚ) / 30404196, (2235025 : ℚ) / 89529444], [176167, 1202355, 2496413], [176167, 180780461396, 232261801352180123], (2878 : ℚ) / 19, ⟨302, 18, (18 : ℚ) / 19⟩⟩
]

theorem cells_11_P_baseLcm_i6_ok_p1_p1 :
    ((cells_11_P_baseLcm_i6.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i6_ok_p1_p2 :
    ((cells_11_P_baseLcm_i6.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i6_ok_p1 :
    (cells_11_P_baseLcm_i6.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i6.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i6_ok_p1_p1 cells_11_P_baseLcm_i6_ok_p1_p2

theorem cells_11_P_baseLcm_i6_ok_p2_p1 :
    ((cells_11_P_baseLcm_i6.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i6_ok_p2_p2 :
    ((cells_11_P_baseLcm_i6.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i6_ok_p2 :
    (cells_11_P_baseLcm_i6.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i6.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i6_ok_p2_p1 cells_11_P_baseLcm_i6_ok_p2_p2

theorem cells_11_P_baseLcm_i6_ok :
    cells_11_P_baseLcm_i6.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i6 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i6_ok_p1 cells_11_P_baseLcm_i6_ok_p2

theorem schurSqrt_11_P_baseLcm_i7_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((411 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (411 : ℚ) / 5) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 2741) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i7_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((6541 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (6541 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 2741) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i7_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((5209 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (5209 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 9639) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i7_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((837 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (837 : ℚ) / 20) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 9639) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i7_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((1681 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (1681 : ℚ) / 50) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 9639) (R_hi_den := 20000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i7_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((31 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((8 : ℚ) / 5 : ℚ) : ℝ) →
      (((2709 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (31 : ℚ) / 20) (W_hi := (8 : ℚ) / 5) (H_val := (2709 : ℚ) / 100) (t0Num := 9) (t0Den := 16) (s2_lo_num := 1286) (s2_lo_den := 625) (R_hi_num := 8319) (R_hi_den := 20000) sqrtGridOk_11_n265 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i7 : List CellRowHkz3 := [
  ⟨2, 8, 9, (7260 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 11996482, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 1615710052447766373097207543280315407703244, 11995210773188039255941082591350365701799138516084], (13083 : ℚ) / 74, ⟨353, 18, (22 : ℚ) / 37⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (1089 : ℚ) / 3364], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 11996482, 32372175], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 1615710052447766373097207543280315407703244, 32921212005689586153952160059163919690531134848092], (22627 : ℚ) / 130, ⟨348, 18, (7 : ℚ) / 65⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 18445665, 32372175], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 3883621980755534199499414214198806764942312, 53697220432989614018524233656362668651548255972352], (25019 : ℚ) / 146, ⟨342, 18, (53 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 613236, 1255489, 2489916, 4425064, 11057219, 19420593, 32372175], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 783456647552981177894892434121159220, 6505325779449683240543373524403392455317228, 84254260269256487363923226757939538463222414454696], (16213 : ℚ) / 96, ⟨337, 18, (37 : ℚ) / 48⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 613236, 1255489, 2489916, 6694437, 11996482, 19420593, 32372175], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 256662631590139038911103584973, 1351072387562885594056983203564307876, 10030511374301882130579983628397017309598236, 129910990566203519168541365521841498240680940609352], (41959 : ℚ) / 252, ⟨333, 18, (1 : ℚ) / 126⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 613236, 1255489, 3973915, 7401943, 11996482, 19420593, 32372175], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103, 2102117967864036756634607998709258517, 15606357128517041789335316223905391957903387, 202127014071273005132003073569841044184926264808234], (9024 : ℚ) / 55, ⟨328, 18, (8 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 613236, 2299114, 4425064, 7401943, 11996482, 19420593, 32372175], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715, 3747394762966781504354968429179242385, 27821074681084075201078269019722334362144735, 360326930060184248860931689626993430722735231220770], (4505 : ℚ) / 28, ⟨321, 18, (11 : ℚ) / 14⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 137, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 1199481, 2489916, 4425064, 7401943, 11996482, 19420593, 32372175], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768, 6113072169225148412262488994166943952, 45384126335338285804110479428973744430426672, 587796233730493306331372811383666626837714337395104], (21199 : ℚ) / 134, ⟨316, 18, (27 : ℚ) / 67⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 1615710052447766373097207543280315407703244], (27167 : ℚ) / 160, ⟨339, 18, (47 : ℚ) / 80⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 1615710052447766373097207543280315407703244], (10011 : ℚ) / 58, ⟨345, 18, (6 : ℚ) / 29⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 4425064, 7401943, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596, 4226463987323069261143447349134692898415400], (28707 : ℚ) / 166, ⟨345, 18, (72 : ℚ) / 83⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 4425064, 11057219, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 783456647552981177894892434121159220, 6505325779449683240543373524403392455317228], (27631 : ℚ) / 162, ⟨341, 18, (10 : ℚ) / 81⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 2489916, 6694437, 11996482, 19420593], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 256662631590139038911103584973, 1351072387562885594056983203564307876, 10030511374301882130579983628397017309598236], (44635 : ℚ) / 264, ⟨338, 18, (19 : ℚ) / 132⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 1255489, 3973915, 7401943, 11996482, 19420593], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103, 2102117967864036756634607998709258517, 15606357128517041789335316223905391957903387], (10665 : ℚ) / 64, ⟨333, 18, (9 : ℚ) / 32⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 613236, 2299114, 4425064, 7401943, 11996482, 19420593], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715, 3747394762966781504354968429179242385, 27821074681084075201078269019722334362144735], (20923 : ℚ) / 128, ⟨326, 18, (59 : ℚ) / 64⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6541, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 1199481, 2489916, 4425064, 7401943, 11996482, 19420593], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768, 6113072169225148412262488994166943952, 45384126335338285804110479428973744430426672], (6779 : ℚ) / 42, ⟨322, 18, (17 : ℚ) / 21⟩⟩,
  ⟨4, 6, 135, (6534000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 2489916, 4425064, 7401943], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596], (3748 : ℚ) / 23, ⟨325, 18, (21 : ℚ) / 23⟩⟩,
  ⟨4, 6, 625, (30250000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 2489916, 4425064, 7401943], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 351658795898297168246304480880522596], (25365 : ℚ) / 148, ⟨342, 18, (57 : ℚ) / 74⟩⟩,
  ⟨4, 6, 875, (42350000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 4425064, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524, 894411810867251691791671136119219032], (11599 : ℚ) / 69, ⟨336, 18, (14 : ℚ) / 69⟩⟩,
  ⟨4, 6, 1225, (59290000 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 2489916, 6694437, 11996482], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 256662631590139038911103584973, 1351072387562885594056983203564307876], (10061 : ℚ) / 60, ⟨335, 18, (11 : ℚ) / 30⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 1255489, 3973915, 7401943, 11996482], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103, 2102117967864036756634607998709258517], (12757 : ℚ) / 77, ⟨331, 18, (27 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 613236, 2299114, 4425064, 7401943, 11996482], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715, 3747394762966781504354968429179242385], (14749 : ℚ) / 90, ⟨327, 18, (34 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5209, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556, (1075369 : ℚ) / 8964036], [176167, 1199481, 2489916, 4425064, 7401943, 11996482], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768, 6113072169225148412262488994166943952], (16441 : ℚ) / 102, ⟨322, 18, (19 : ℚ) / 51⟩⟩,
  ⟨5, 5, 3125, (30250000 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 613236, 1255489, 2489916, 4425064], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524], (15887 : ℚ) / 98, ⟨324, 18, (11 : ℚ) / 49⟩⟩,
  ⟨5, 5, 4375, (42350000 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 613236, 1255489, 2489916, 4425064], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 118130026748919646464066722524], (21971 : ℚ) / 134, ⟨327, 18, (62 : ℚ) / 67⟩⟩,
  ⟨5, 5, 8575, (83006000 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 2489916, 7401943], [176167, 76997134523, 49451640638800319, 61044440398832361382213, 299851939438955327583187575751], (15929 : ℚ) / 98, ⟨325, 18, (4 : ℚ) / 49⟩⟩,
  ⟨5, 5, 16807, (162691760 : ℚ) / 837, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 1255489, 3973915, 7401943], [176167, 76997134523, 49451640638800319, 134430625655171395977894, 457525329062183770044091039103], (21965 : ℚ) / 134, ⟨327, 18, (56 : ℚ) / 67⟩⟩,
  ⟨5, 5, 19683, (7056720 : ℚ) / 31, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 613236, 2299114, 4425064, 7401943], [176167, 76997134523, 129807775155366194, 273984705929988333841085, 815619317404157741256515273715], (4525 : ℚ) / 28, ⟨323, 18, (3 : ℚ) / 14⟩⟩,
  ⟨5, 5, 19683, (7056720 : ℚ) / 31, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (403225 : ℚ) / 5447556], [176167, 1199481, 2489916, 4425064, 7401943], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1330508277157980030697854342768], (11283 : ℚ) / 71, ⟨317, 18, (59 : ℚ) / 71⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676], [176167, 613236, 1255489, 2489916], [176167, 76997134523, 49451640638800319, 61044440398832361382213], (39299 : ℚ) / 258, ⟨304, 18, (83 : ℚ) / 129⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676], [176167, 613236, 1255489, 2489916], [176167, 76997134523, 49451640638800319, 61044440398832361382213], (23681 : ℚ) / 150, ⟨315, 18, (56 : ℚ) / 75⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484, (734449 : ℚ) / 16597476], [176167, 613236, 1255489, 4425064], [176167, 76997134523, 49451640638800319, 156740683877725521094425], (11675 : ℚ) / 74, ⟨315, 18, (20 : ℚ) / 37⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 613236, 2299114, 4425064], [176167, 76997134523, 129807775155366194, 273984705929988333841085], (5756 : ℚ) / 37, ⟨311, 18, (5 : ℚ) / 37⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1681, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 1199481, 2489916, 4425064], [176167, 180274157438, 230962894067956204, 446947382529817312258192], (2030 : ℚ) / 13, ⟨312, 18, (4 : ℚ) / 13⟩⟩,
  ⟨7, 3, 823543, (5694211600 : ℚ) / 387, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484], [176167, 613236, 1255489], [176167, 76997134523, 49451640638800319], (11645 : ℚ) / 78, ⟨298, 18, (23 : ℚ) / 39⟩⟩,
  ⟨7, 3, 1058841, (813458800 : ℚ) / 43, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (1525225 : ℚ) / 121484484], [176167, 613236, 1255489], [176167, 76997134523, 49451640638800319], (14465 : ℚ) / 96, ⟨301, 18, (17 : ℚ) / 48⟩⟩,
  ⟨7, 3, 4782969, (25721744400 : ℚ) / 301, [(10609 : ℚ) / 6022116, (241081 : ℚ) / 39312900, (6889 : ℚ) / 276676], [176167, 613236, 2489916], [176167, 76997134523, 144498982416623640], (14695 : ℚ) / 96, ⟨306, 18, (7 : ℚ) / 48⟩⟩,
  ⟨7, 3, 5845851, (31437687600 : ℚ) / 301, [(10609 : ℚ) / 6022116, (1525225 : ℚ) / 121484484, (6889 : ℚ) / 276676], [176167, 1199481, 2489916], [176167, 180274157438, 230962894067956204], (10915 : ℚ) / 72, ⟨303, 18, (7 : ℚ) / 36⟩⟩
]

theorem cells_11_P_baseLcm_i7_ok_p1_p1 :
    ((cells_11_P_baseLcm_i7.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i7_ok_p1_p2 :
    ((cells_11_P_baseLcm_i7.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i7_ok_p1 :
    (cells_11_P_baseLcm_i7.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i7.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i7_ok_p1_p1 cells_11_P_baseLcm_i7_ok_p1_p2

theorem cells_11_P_baseLcm_i7_ok_p2_p1 :
    ((cells_11_P_baseLcm_i7.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i7_ok_p2_p2 :
    ((cells_11_P_baseLcm_i7.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i7_ok_p2 :
    (cells_11_P_baseLcm_i7.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i7.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i7_ok_p2_p1 cells_11_P_baseLcm_i7_ok_p2_p2

theorem cells_11_P_baseLcm_i7_ok :
    cells_11_P_baseLcm_i7.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i7 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i7_ok_p1 cells_11_P_baseLcm_i7_ok_p2

theorem schurSqrt_11_P_baseLcm_i8_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((2056 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (2056 : ℚ) / 25) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 12081) (R_hi_den := 20000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i8_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((6527 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (6527 : ℚ) / 100) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 2651) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i8_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((2597 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (2597 : ℚ) / 50) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 2651) (R_hi_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i8_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((2073 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (2073 : ℚ) / 50) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 1157) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i8_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((3331 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (3331 : ℚ) / 100) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 1157) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i8_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((8 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((33 : ℚ) / 20 : ℚ) : ℝ) →
      (((669 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (8 : ℚ) / 5) (W_hi := (33 : ℚ) / 20) (H_val := (669 : ℚ) / 25) (t0Num := 37) (t0Den := 64) (s2_lo_num := 1327) (s2_lo_den := 625) (R_hi_num := 1157) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i8 : List CellRowHkz3 := [
  ⟨2, 8, 9, (27225 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 11996482, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 1624247372379011305448003072881569222441600, 12058592784000114001900879541413859761590129417600], (11313 : ℚ) / 64, ⟨353, 18, (17 : ℚ) / 32⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (1089 : ℚ) / 3364], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 11996482, 32372175], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 1624247372379011305448003072881569222441600, 33095165815651414003337738076091479834718752028800], (7831 : ℚ) / 45, ⟨348, 18, (2 : ℚ) / 45⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 18434274, 32372175], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 3890043322233142334449033329796332433526400, 53829998648766874568828709183519902993636665127902], (21247 : ℚ) / 124, ⟨342, 18, (43 : ℚ) / 62⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 616916, 1262306, 2489916, 4425064, 11057219, 19420593, 32372175], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 789527745820656120479039818487658000, 6555736318684538999145747037467934341454922, 84907156501820938979634072707023023993969421586604], (24313 : ℚ) / 144, ⟨337, 18, (49 : ℚ) / 72⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 616916, 1262306, 2489916, 6694437, 11996482, 19420593, 32372175], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 258651540693011141819957549700, 1361542007365405414508160491503471640, 10108238993843587357309593894736330340712040, 130917686204362716832358504714376950786819924447280], (14149 : ℚ) / 85, ⟨332, 18, (78 : ℚ) / 85⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 616916, 1262306, 3968683, 7381518, 11996482, 19420593, 32372175], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313, 2120716468794791627212515234260035732, 15744434463860569262296333688337508138334252, 203915334002316199367310474063865680329303408186664], (22963 : ℚ) / 140, ⟨328, 18, (3 : ℚ) / 70⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 616916, 2301167, 4425064, 7381518, 11996482, 19420593, 32372175], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792, 3762427507767632583862117943595423488, 27932679447120266509809172308344163066919168, 361772388339092795563647299503648712182575091723776], (35391 : ℚ) / 220, ⟨321, 18, (81 : ℚ) / 110⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 514, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596, (1089 : ℚ) / 3364], [176167, 1199481, 2489916, 4425064, 7381518, 11996482, 19420593, 32372175], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6098118254596598970211900839632557952, 45273106813251410977338845354425309449580672, 586358355286584335888704197393158458211618939023104], (5221 : ℚ) / 33, ⟨316, 18, (14 : ℚ) / 33⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 1624247372379011305448003072881569222441600], (15959 : ℚ) / 94, ⟨339, 18, (26 : ℚ) / 47⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 1624247372379011305448003072881569222441600], (5005 : ℚ) / 29, ⟨345, 18, (5 : ℚ) / 29⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 4425064, 7381518, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400, 4237180600893927998601162998162429433180000], (12624 : ℚ) / 73, ⟨345, 18, (63 : ℚ) / 73⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 4425064, 11057219, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 789527745820656120479039818487658000, 6555736318684538999145747037467934341454922], (43997 : ℚ) / 258, ⟨341, 18, (8 : ℚ) / 129⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 2489916, 6694437, 11996482, 19420593], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 258651540693011141819957549700, 1361542007365405414508160491503471640, 10108238993843587357309593894736330340712040], (12340 : ℚ) / 73, ⟨338, 18, (6 : ℚ) / 73⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 1262306, 3968683, 7381518, 11996482, 19420593], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313, 2120716468794791627212515234260035732, 15744434463860569262296333688337508138334252], (25657 : ℚ) / 154, ⟨333, 18, (16 : ℚ) / 77⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 616916, 2301167, 4425064, 7381518, 11996482, 19420593], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792, 3762427507767632583862117943595423488, 27932679447120266509809172308344163066919168], (19941 : ℚ) / 122, ⟨326, 18, (55 : ℚ) / 61⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6527, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036, (552049 : ℚ) / 2842596], [176167, 1199481, 2489916, 4425064, 7381518, 11996482, 19420593], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6098118254596598970211900839632557952, 45273106813251410977338845354425309449580672], (16143 : ℚ) / 100, ⟨322, 18, (43 : ℚ) / 50⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 2597, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 2489916, 4425064, 7381518], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400], (5052 : ℚ) / 31, ⟨325, 18, (29 : ℚ) / 31⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 2597, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 2489916, 4425064, 7381518], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 351952338605244007417609990648154400], (9084 : ℚ) / 53, ⟨342, 18, (42 : ℚ) / 53⟩⟩,
  ⟨4, 6, 875, (3025000 : ℚ) / 371, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 4425064, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600, 901342713824683006112669366806744800], (29245 : ℚ) / 174, ⟨336, 18, (13 : ℚ) / 87⟩⟩,
  ⟨4, 6, 1225, (605000 : ℚ) / 53, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 2489916, 6694437, 11996482], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 258651540693011141819957549700, 1361542007365405414508160491503471640], (11233 : ℚ) / 67, ⟨335, 18, (21 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1323, (653400 : ℚ) / 53, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 1262306, 3968683, 7381518, 11996482], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313, 2120716468794791627212515234260035732], (45883 : ℚ) / 277, ⟨331, 18, (79 : ℚ) / 277⟩⟩,
  ⟨4, 6, 1701, (5880600 : ℚ) / 371, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 616916, 2301167, 4425064, 7381518, 11996482], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792, 3762427507767632583862117943595423488], (6391 : ℚ) / 39, ⟨327, 18, (29 : ℚ) / 39⟩⟩,
  ⟨4, 6, 1701, (5880600 : ℚ) / 371, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (1075369 : ℚ) / 8964036], [176167, 1199481, 2489916, 4425064, 7381518, 11996482], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6098118254596598970211900839632557952], (8222 : ℚ) / 51, ⟨322, 18, (22 : ℚ) / 51⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 616916, 1262306, 2489916, 4425064], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600], (5350 : ℚ) / 33, ⟨324, 18, (8 : ℚ) / 33⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 616916, 1262306, 2489916, 4425064], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 119045430304426859818420983600], (17381 : ℚ) / 106, ⟨327, 18, (50 : ℚ) / 53⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 2489916, 7381518], [176167, 77645429083, 50111583475877370, 61517480990821818185700, 300919033049665987480806491400], (17883 : ℚ) / 110, ⟨325, 18, (8 : ℚ) / 55⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 2073, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 1262306, 3968683, 7381518], [176167, 77645429083, 50111583475877370, 135620836952694568988490, 459530446780254759779819568313], (9017 : ℚ) / 55, ⟨327, 18, (49 : ℚ) / 55⟩⟩,
  ⟨5, 5, 19683, (158776200 : ℚ) / 691, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 616916, 2301167, 4425064, 7381518], [176167, 77645429083, 130774391578471833, 275758366162771057366048, 815266924675389143634082073792], (9538 : ℚ) / 59, ⟨323, 18, (19 : ℚ) / 59⟩⟩,
  ⟨5, 5, 19683, (158776200 : ℚ) / 691, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 1199481, 2489916, 4425064, 7381518], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168], (31801 : ℚ) / 200, ⟨318, 18, (1 : ℚ) / 100⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676], [176167, 616916, 1262306, 2489916], [176167, 77645429083, 50111583475877370, 61517480990821818185700], (15233 : ℚ) / 100, ⟨304, 18, (33 : ℚ) / 50⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676], [176167, 616916, 1262306, 2489916], [176167, 77645429083, 50111583475877370, 61517480990821818185700], (17367 : ℚ) / 110, ⟨315, 18, (42 : ℚ) / 55⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100, (734449 : ℚ) / 16597476], [176167, 616916, 1262306, 4425064], [176167, 77645429083, 50111583475877370, 158490811530998958986460], (23033 : ℚ) / 146, ⟨315, 18, (38 : ℚ) / 73⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 616916, 2301167, 4425064], [176167, 77645429083, 130774391578471833, 275758366162771057366048], (52587 : ℚ) / 338, ⟨311, 18, (28 : ℚ) / 169⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3331, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 1199481, 2489916, 4425064], [176167, 180274157438, 230962894067956204, 446947382529817312258192], (19057 : ℚ) / 122, ⟨312, 18, (25 : ℚ) / 61⟩⟩,
  ⟨7, 3, 823543, (9964870300 : ℚ) / 669, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100], [176167, 616916, 1262306], [176167, 77645429083, 50111583475877370], (12391 : ℚ) / 83, ⟨298, 18, (48 : ℚ) / 83⟩⟩,
  ⟨7, 3, 1058841, (4270658700 : ℚ) / 223, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (1530169 : ℚ) / 121220100], [176167, 616916, 1262306], [176167, 77645429083, 50111583475877370], (10547 : ℚ) / 70, ⟨301, 18, (12 : ℚ) / 35⟩⟩,
  ⟨7, 3, 4782969, (19291308300 : ℚ) / 223, [(10609 : ℚ) / 6022116, (1681 : ℚ) / 272484, (6889 : ℚ) / 276676], [176167, 616916, 2489916], [176167, 77645429083, 145429888672459000], (18985 : ℚ) / 124, ⟨306, 18, (13 : ℚ) / 62⟩⟩,
  ⟨7, 3, 5845851, (23578265700 : ℚ) / 223, [(10609 : ℚ) / 6022116, (1530169 : ℚ) / 121220100, (6889 : ℚ) / 276676], [176167, 1199481, 2489916], [176167, 180274157438, 230962894067956204], (23053 : ℚ) / 152, ⟨303, 18, (25 : ℚ) / 76⟩⟩
]

theorem cells_11_P_baseLcm_i8_ok_p1_p1 :
    ((cells_11_P_baseLcm_i8.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i8_ok_p1_p2 :
    ((cells_11_P_baseLcm_i8.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i8_ok_p1 :
    (cells_11_P_baseLcm_i8.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i8.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i8_ok_p1_p1 cells_11_P_baseLcm_i8_ok_p1_p2

theorem cells_11_P_baseLcm_i8_ok_p2_p1 :
    ((cells_11_P_baseLcm_i8.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i8_ok_p2_p2 :
    ((cells_11_P_baseLcm_i8.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i8_ok_p2 :
    (cells_11_P_baseLcm_i8.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i8.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i8_ok_p2_p1 cells_11_P_baseLcm_i8_ok_p2_p2

theorem cells_11_P_baseLcm_i8_ok :
    cells_11_P_baseLcm_i8.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i8 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i8_ok_p1 cells_11_P_baseLcm_i8_ok_p2

theorem schurSqrt_11_P_baseLcm_i9_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((8257 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (8257 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 2941) (R_hi_den := 5000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i9_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((6509 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (6509 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 641) (R_hi_den := 1250) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i9_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((5179 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (5179 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 641) (R_hi_den := 1250) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i9_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((4121 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (4121 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 641) (R_hi_den := 1250) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i9_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((1649 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (1649 : ℚ) / 50) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 1111) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i9_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((33 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 10 : ℚ) : ℝ) →
      (((2649 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (33 : ℚ) / 20) (W_hi := (17 : ℚ) / 10) (H_val := (2649 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 2189) (s2_lo_den := 1000) (R_hi_num := 1111) (R_hi_den := 2500) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i9 : List CellRowHkz3 := [
  ⟨2, 8, 9, (435600 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 11960934, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 1624084610445610284383144153544821331640320, 12012192642969710662228783355701258842891324211200], (3005 : ℚ) / 17, ⟨353, 18, (9 : ℚ) / 17⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (5640625 : ℚ) / 17489124], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 11960934, 32252187], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 1624084610445610284383144153544821331640320, 32954711723958321019820326955048816480110638120960], (14792 : ℚ) / 85, ⟨348, 18, (4 : ℚ) / 85⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 18381206, 32252187], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 3901026681241287993448478615617609027829760, 53722801894444165759679343258223138636661951223849], (22959 : ℚ) / 134, ⟨342, 18, (45 : ℚ) / 67⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 620615, 1269156, 2489916, 4425064, 11029191, 19357219, 32252187], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 792214603983778697076409032015221760, 6550245426031319237746331299659894544896000, 84465205160820228568523334226512751039808483328000], (16547 : ℚ) / 98, ⟨337, 18, (34 : ℚ) / 49⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 620615, 1269156, 2489916, 6678715, 11960934, 19357219, 32252187], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 259658631288593879520401821440, 1361732279286477578110467588912069903, 10071760031302384813814779770856508942510355, 129875023307323250497827543072242015405384867393640], (8657 : ℚ) / 52, ⟨332, 18, (25 : ℚ) / 26⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 620615, 1269156, 3972504, 7381518, 11960934, 19357219, 32252187], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709, 2127631194554218405147880930933029944, 15736566689813447276719194511246005379358040, 202922523895010328602981158208292879494649786342720], (6233 : ℚ) / 38, ⟨328, 18, (1 : ℚ) / 19⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 620615, 2303230, 4425064, 7381518, 11960934, 19357219, 32252187], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776, 3757469269868621776147473564436794816, 27791313598690239213592916512540398945658560, 358368099533075476571625823455880043111500870126080], (17377 : ℚ) / 108, ⟨321, 18, (43 : ℚ) / 54⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8257, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 1199481, 2489916, 4425064, 7381518, 11960934, 19357219, 32252187], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6051145860507631017223948463179077888, 44755999360884683678228231658984466096846080, 577127179566628447720875343939191602815915102525440], (21684 : ℚ) / 137, ⟨316, 18, (76 : ℚ) / 137⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 1624084610445610284383144153544821331640320], (8999 : ℚ) / 53, ⟨339, 18, (31 : ℚ) / 53⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 1624084610445610284383144153544821331640320], (18641 : ℚ) / 108, ⟨345, 18, (11 : ℚ) / 54⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 4425064, 7381518, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520, 4247168567651007361702344539729710156523520], (23519 : ℚ) / 136, ⟨345, 18, (59 : ℚ) / 68⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 4425064, 11029191, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 792214603983778697076409032015221760, 6550245426031319237746331299659894544896000], (8357 : ℚ) / 49, ⟨341, 18, (5 : ℚ) / 49⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 2489916, 6678715, 11960934, 19357219], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 259658631288593879520401821440, 1361732279286477578110467588912069903, 10071760031302384813814779770856508942510355], (19951 : ℚ) / 118, ⟨338, 18, (9 : ℚ) / 59⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 1269156, 3972504, 7381518, 11960934, 19357219], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709, 2127631194554218405147880930933029944, 15736566689813447276719194511246005379358040], (13663 : ℚ) / 82, ⟨333, 18, (10 : ℚ) / 41⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 620615, 2303230, 4425064, 7381518, 11960934, 19357219], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776, 3757469269868621776147473564436794816, 27791313598690239213592916512540398945658560], (26159 : ℚ) / 160, ⟨326, 18, (79 : ℚ) / 80⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6509, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 1199481, 2489916, 4425064, 7381518, 11960934, 19357219], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6051145860507631017223948463179077888, 44755999360884683678228231658984466096846080], (9529 : ℚ) / 59, ⟨323, 18, (1 : ℚ) / 59⟩⟩,
  ⟨4, 6, 135, (6534000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 2489916, 4425064, 7381518], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520], (19553 : ℚ) / 120, ⟨325, 18, (53 : ℚ) / 60⟩⟩,
  ⟨4, 6, 625, (30250000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 2489916, 4425064, 7381518], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 354648848334724402496550685402859520], (26391 : ℚ) / 154, ⟨342, 18, (57 : ℚ) / 77⟩⟩,
  ⟨4, 6, 875, (42350000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 4425064, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880, 903984170462384864787911942349465600], (15799 : ℚ) / 94, ⟨336, 18, (7 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1225, (59290000 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 2489916, 6678715, 11960934], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 259658631288593879520401821440, 1361732279286477578110467588912069903], (10731 : ℚ) / 64, ⟨335, 18, (11 : ℚ) / 32⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 1269156, 3972504, 7381518, 11960934], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709, 2127631194554218405147880930933029944], (10601 : ℚ) / 64, ⟨331, 18, (9 : ℚ) / 32⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 620615, 2303230, 4425064, 7381518, 11960934], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776, 3757469269868621776147473564436794816], (32779 : ℚ) / 200, ⟨327, 18, (79 : ℚ) / 100⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5179, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 1199481, 2489916, 4425064, 7381518, 11960934], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168, 6051145860507631017223948463179077888], (9999 : ℚ) / 62, ⟨322, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 620615, 1269156, 2489916, 4425064], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880], (12969 : ℚ) / 80, ⟨324, 18, (9 : ℚ) / 40⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 620615, 1269156, 2489916, 4425064], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 119957505963131644360626170880], (31153 : ℚ) / 190, ⟨327, 18, (88 : ℚ) / 95⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 2489916, 7381518], [176167, 78297070816, 50778860604079456, 61988801871036036706560, 303224547209963619225882309120], (15281 : ℚ) / 94, ⟨325, 18, (6 : ℚ) / 47⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 1269156, 3972504, 7381518], [176167, 78297070816, 50778860604079456, 137272931256316989218688, 464607538287462507260288414709], (18031 : ℚ) / 110, ⟨327, 18, (46 : ℚ) / 55⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 620615, 2303230, 4425064, 7381518], [176167, 78297070816, 131743825811063840, 277532734099904845481244, 820512761860600080042405748776], (13741 : ℚ) / 85, ⟨323, 18, (27 : ℚ) / 85⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476, (14161 : ℚ) / 191844], [176167, 1199481, 2489916, 4425064, 7381518], [176167, 180274157438, 230962894067956204, 446947382529817312258192, 1321379376869808512094980771168], (29263 : ℚ) / 184, ⟨318, 18, (7 : ℚ) / 92⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676], [176167, 620615, 1269156, 2489916], [176167, 78297070816, 50778860604079456, 61988801871036036706560], (5332 : ℚ) / 35, ⟨304, 18, (24 : ℚ) / 35⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676], [176167, 620615, 1269156, 2489916], [176167, 78297070816, 50778860604079456, 61988801871036036706560], (3000 : ℚ) / 19, ⟨315, 18, (15 : ℚ) / 19⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556, (734449 : ℚ) / 16597476], [176167, 620615, 1269156, 4425064], [176167, 78297070816, 50778860604079456, 160253412411299187826048], (18615 : ℚ) / 118, ⟨315, 18, (30 : ℚ) / 59⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 620615, 2303230, 4425064], [176167, 78297070816, 131743825811063840, 277532734099904845481244], (12137 : ℚ) / 78, ⟨311, 18, (8 : ℚ) / 39⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1649, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676, (734449 : ℚ) / 16597476], [176167, 1199481, 2489916, 4425064], [176167, 180274157438, 230962894067956204, 446947382529817312258192], (16251 : ℚ) / 104, ⟨312, 18, (27 : ℚ) / 52⟩⟩,
  ⟨7, 3, 823543, (39859481200 : ℚ) / 2649, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556], [176167, 620615, 1269156], [176167, 78297070816, 50778860604079456], (23585 : ℚ) / 158, ⟨298, 18, (43 : ℚ) / 79⟩⟩,
  ⟨7, 3, 1058841, (17082634800 : ℚ) / 883, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (170569 : ℚ) / 13439556], [176167, 620615, 1269156], [176167, 78297070816, 50778860604079456], (8286 : ℚ) / 55, ⟨301, 18, (17 : ℚ) / 55⟩⟩,
  ⟨7, 3, 4782969, (77165233200 : ℚ) / 883, [(10609 : ℚ) / 6022116, (243049 : ℚ) / 39162564, (6889 : ℚ) / 276676], [176167, 620615, 2489916], [176167, 78297070816, 146360792773419616], (26797 : ℚ) / 175, ⟨306, 18, (44 : ℚ) / 175⟩⟩,
  ⟨7, 3, 5845851, (94313062800 : ℚ) / 883, [(10609 : ℚ) / 6022116, (170569 : ℚ) / 13439556, (6889 : ℚ) / 276676], [176167, 1199481, 2489916], [176167, 180274157438, 230962894067956204], (17903 : ℚ) / 118, ⟨303, 18, (26 : ℚ) / 59⟩⟩
]

theorem cells_11_P_baseLcm_i9_ok_p1_p1 :
    ((cells_11_P_baseLcm_i9.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i9_ok_p1_p2 :
    ((cells_11_P_baseLcm_i9.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i9_ok_p1 :
    (cells_11_P_baseLcm_i9.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i9.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i9_ok_p1_p1 cells_11_P_baseLcm_i9_ok_p1_p2

theorem cells_11_P_baseLcm_i9_ok_p2_p1 :
    ((cells_11_P_baseLcm_i9.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i9_ok_p2_p2 :
    ((cells_11_P_baseLcm_i9.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i9_ok_p2 :
    (cells_11_P_baseLcm_i9.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i9.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i9_ok_p2_p1 cells_11_P_baseLcm_i9_ok_p2_p2

theorem cells_11_P_baseLcm_i9_ok :
    cells_11_P_baseLcm_i9.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i9 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i9_ok_p1 cells_11_P_baseLcm_i9_ok_p2

theorem schurSqrt_11_P_baseLcm_i10_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((8283 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (8283 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 358) (R_hi_den := 625) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i10_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((3257 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (3257 : ℚ) / 50) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 358) (R_hi_den := 625) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i10_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((258 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (258 : ℚ) / 5) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 9919) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i10_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((2053 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (2053 : ℚ) / 50) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 9919) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i10_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((3267 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (3267 : ℚ) / 100) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 9919) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i10_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((7 : ℚ) / 4 : ℚ) : ℝ) →
      (((131 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 10) (W_hi := (7 : ℚ) / 4) (H_val := (131 : ℚ) / 5) (t0Num := 19) (t0Den := 32) (s2_lo_num := 451) (s2_lo_den := 200) (R_hi_num := 1707) (R_hi_den := 4000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i10 : List CellRowHkz3 := [
  ⟨2, 8, 9, (13200 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 11960934, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 1629692300266369013049419493669219979896000, 12053668715075641135682225659733246699005086360000], (12371 : ℚ) / 70, ⟨353, 18, (16 : ℚ) / 35⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (5640625 : ℚ) / 17489124], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 11960934, 32252187], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 1629692300266369013049419493669219979896000, 33068498776856861035146072449174040924724649688000], (13745 : ℚ) / 79, ⟨347, 18, (77 : ℚ) / 79⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 18381206, 32252187], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 3914496267413219510175870244476456164328000, 53908297654571745242312685970472198449845840279428], (26894 : ℚ) / 157, ⟨342, 18, (94 : ℚ) / 157⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 624332, 1276040, 2483435, 4413400, 11022685, 19357219, 32252187], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 792444459546832138697090709643657500, 6557264728504762975741428309359849091134571, 84555718841597606419770494323489354515009376738728], (29713 : ℚ) / 176, ⟨337, 18, (57 : ℚ) / 88⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 624332, 1276040, 2483435, 6675101, 11960934, 19357219, 32252187], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 260406362178951769962496135800, 1366587931904027624968672208969521542, 10107673821922780962141415729118137638271470, 130338130488131958977822767301675053065106180962960], (26631 : ℚ) / 160, ⟨332, 18, (71 : ℚ) / 80⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 624332, 1276040, 3976343, 7381518, 11960934, 19357219, 32252187], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724, 2151048250253116392852650929703465184, 15909765907623370979710169281601793988441440, 205155922266294324835491282160838122223544738673920], (6394 : ℚ) / 39, ⟨327, 18, (35 : ℚ) / 39⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 624332, 2300144, 4413400, 7381518, 11960934, 19357219, 32252187], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078, 3773146953026961834738491336778506448, 27907270211469022413848782396844815563745680, 359863356344246277017862805846277197660402503738240], (23807 : ℚ) / 148, ⟨321, 18, (53 : ℚ) / 74⟩⟩,
  ⟨2, 8, 15, (22000 : ℚ) / 251, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756, (5640625 : ℚ) / 17489124], [176167, 1196615, 2483435, 4413400, 7381518, 11960934, 19357219, 32252187], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990, 6024853669027517720561374329437637840, 44561534819423193903822284532204659191424400, 574619565527347863847583436729674049724323512419200], (13929 : ℚ) / 88, ⟨316, 18, (25 : ℚ) / 44⟩⟩,
  ⟨3, 7, 27, (653400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 1629692300266369013049419493669219979896000], (2207 : ℚ) / 13, ⟨339, 18, (7 : ℚ) / 13⟩⟩,
  ⟨3, 7, 45, (1089000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 1629692300266369013049419493669219979896000], (30719 : ℚ) / 178, ⟨345, 18, (14 : ℚ) / 89⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 4413400, 7381518, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000, 4261833323286693249956969639743140038481000], (9683 : ℚ) / 56, ⟨345, 18, (23 : ℚ) / 28⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 4413400, 11022685, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 792444459546832138697090709643657500, 6557264728504762975741428309359849091134571], (16713 : ℚ) / 98, ⟨341, 18, (4 : ℚ) / 49⟩⟩,
  ⟨3, 7, 147, (3557400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 2483435, 6675101, 11960934, 19357219], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 260406362178951769962496135800, 1366587931904027624968672208969521542, 10107673821922780962141415729118137638271470], (35501 : ℚ) / 210, ⟨338, 18, (11 : ℚ) / 105⟩⟩,
  ⟨3, 7, 147, (3557400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 1276040, 3976343, 7381518, 11960934, 19357219], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724, 2151048250253116392852650929703465184, 15909765907623370979710169281601793988441440], (10160 : ℚ) / 61, ⟨333, 18, (7 : ℚ) / 61⟩⟩,
  ⟨3, 7, 147, (3557400 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 624332, 2300144, 4413400, 7381518, 11960934, 19357219], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078, 3773146953026961834738491336778506448, 27907270211469022413848782396844815563745680], (2452 : ℚ) / 15, ⟨326, 18, (14 : ℚ) / 15⟩⟩,
  ⟨3, 7, 165, (3993000 : ℚ) / 3257, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004, (310249 : ℚ) / 1602756], [176167, 1196615, 2483435, 4413400, 7381518, 11960934, 19357219], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990, 6024853669027517720561374329437637840, 44561534819423193903822284532204659191424400], (22937 : ℚ) / 142, ⟨323, 18, (4 : ℚ) / 71⟩⟩,
  ⟨4, 6, 135, (54450 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 2483435, 4413400, 7381518], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000], (5703 : ℚ) / 35, ⟨325, 18, (31 : ℚ) / 35⟩⟩,
  ⟨4, 6, 625, (756250 : ℚ) / 129, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 2483435, 4413400, 7381518], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 355873390901016420663556115816781000], (5998 : ℚ) / 35, ⟨342, 18, (26 : ℚ) / 35⟩⟩,
  ⟨4, 6, 875, (1058750 : ℚ) / 129, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 4413400, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500, 904939263708758233168793270697153000], (7564 : ℚ) / 45, ⟨336, 18, (8 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1225, (1482250 : ℚ) / 129, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 2483435, 6675101, 11960934], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 260406362178951769962496135800, 1366587931904027624968672208969521542], (9725 : ℚ) / 58, ⟨335, 18, (10 : ℚ) / 29⟩⟩,
  ⟨4, 6, 1323, (533610 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 1276040, 3976343, 7381518, 11960934], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724, 2151048250253116392852650929703465184], (39413 : ℚ) / 238, ⟨331, 18, (24 : ℚ) / 119⟩⟩,
  ⟨4, 6, 1701, (686070 : ℚ) / 43, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 624332, 2300144, 4413400, 7381518, 11960934], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078, 3773146953026961834738491336778506448], (16717 : ℚ) / 102, ⟨327, 18, (40 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1701, (686070 : ℚ) / 43, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844, (477481 : ℚ) / 3992004], [176167, 1196615, 2483435, 4413400, 7381518, 11960934], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990, 6024853669027517720561374329437637840], (3549 : ℚ) / 22, ⟨322, 18, (7 : ℚ) / 11⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 624332, 1276040, 2483435, 4413400], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500], (5999 : ℚ) / 37, ⟨324, 18, (10 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 624332, 1276040, 2483435, 4413400], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 119898666731247349554012379500], (11643 : ℚ) / 71, ⟨327, 18, (69 : ℚ) / 71⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 2483435, 7381518], [176167, 78951883555, 51453574127861940, 62124788134109867046300, 304292368638285259911742242900], (13818 : ℚ) / 85, ⟨325, 18, (11 : ℚ) / 85⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 1276040, 3976343, 7381518], [176167, 78951883555, 51453574127861940, 138940240578187980167820, 469721084577840578984886048724], (6719 : ℚ) / 41, ⟨327, 18, (31 : ℚ) / 41⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 624332, 2300144, 4413400, 7381518], [176167, 78951883555, 132308513884071660, 277595524612258552721221, 823936273321087630985805032078], (35241 : ℚ) / 218, ⟨323, 18, (34 : ℚ) / 109⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 2053, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (14161 : ℚ) / 191844], [176167, 1196615, 2483435, 4413400, 7381518], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1315637991618913355013253726990], (21317 : ℚ) / 134, ⟨318, 18, (11 : ℚ) / 67⟩⟩,
  ⟨6, 4, 21875, (8750000 : ℚ) / 27, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676], [176167, 624332, 1276040, 2483435], [176167, 78951883555, 51453574127861940, 62124788134109867046300], (19505 : ℚ) / 128, ⟨304, 18, (49 : ℚ) / 64⟩⟩,
  ⟨6, 4, 60025, (24010000 : ℚ) / 27, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676], [176167, 624332, 1276040, 2483435], [176167, 78951883555, 51453574127861940, 62124788134109867046300], (9634 : ℚ) / 61, ⟨315, 18, (53 : ℚ) / 61⟩⟩,
  ⟨6, 4, 151263, (6722800 : ℚ) / 3, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196, (326041 : ℚ) / 7387524], [176167, 624332, 1276040, 4413400], [176167, 78951883555, 51453574127861940, 161428385325788936078400], (7415 : ℚ) / 47, ⟨315, 18, (25 : ℚ) / 47⟩⟩,
  ⟨6, 4, 177147, (2624400 : ℚ), [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 624332, 2300144, 4413400], [176167, 78951883555, 132308513884071660, 277595524612258552721221], (7627 : ℚ) / 49, ⟨311, 18, (15 : ℚ) / 49⟩⟩,
  ⟨6, 4, 321489, (4762800 : ℚ), [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 1196615, 2483435, 4413400], [176167, 179769262816, 229670814340947577, 443256633199526890444805], (2189 : ℚ) / 14, ⟨312, 18, (5 : ℚ) / 7⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 131, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196], [176167, 624332, 1276040], [176167, 78951883555, 51453574127861940], (10896 : ℚ) / 73, ⟨298, 18, (38 : ℚ) / 73⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 131, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (1540081 : ℚ) / 120692196], [176167, 624332, 1276040], [176167, 78951883555, 51453574127861940], (20638 : ℚ) / 137, ⟨301, 18, (39 : ℚ) / 137⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 131, [(10609 : ℚ) / 6022116, (61009 : ℚ) / 9771876, (2229049 : ℚ) / 89756676], [176167, 624332, 2483435], [176167, 78951883555, 146779683572751165], (13479 : ℚ) / 88, ⟨306, 18, (15 : ℚ) / 44⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 131, [(10609 : ℚ) / 6022116, (1540081 : ℚ) / 120692196, (2229049 : ℚ) / 89756676], [176167, 1196615, 2483435], [176167, 179769262816, 229670814340947577], (10475 : ℚ) / 69, ⟨303, 18, (43 : ℚ) / 69⟩⟩
]

theorem cells_11_P_baseLcm_i10_ok_p1_p1 :
    ((cells_11_P_baseLcm_i10.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i10_ok_p1_p2 :
    ((cells_11_P_baseLcm_i10.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i10_ok_p1 :
    (cells_11_P_baseLcm_i10.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i10.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i10_ok_p1_p1 cells_11_P_baseLcm_i10_ok_p1_p2

theorem cells_11_P_baseLcm_i10_ok_p2_p1 :
    ((cells_11_P_baseLcm_i10.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i10_ok_p2_p2 :
    ((cells_11_P_baseLcm_i10.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i10_ok_p2 :
    (cells_11_P_baseLcm_i10.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i10.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i10_ok_p2_p1 cells_11_P_baseLcm_i10_ok_p2_p2

theorem cells_11_P_baseLcm_i10_ok :
    cells_11_P_baseLcm_i10.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i10 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i10_ok_p1 cells_11_P_baseLcm_i10_ok_p2

theorem schurSqrt_11_P_baseLcm_i11_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((8303 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 8, speedWeightSqrt (u ⟨2 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (8303 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 2789) (R_hi_den := 5000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i11_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((6529 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 7, speedWeightSqrt (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (6529 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 2789) (R_hi_den := 5000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i11_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((5137 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, speedWeightSqrt (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (5137 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 9593) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i11_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((4087 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 5, speedWeightSqrt (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (4087 : ℚ) / 100) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 9593) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i11_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((813 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 4, speedWeightSqrt (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (813 : ℚ) / 25) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 9593) (R_hi_den := 20000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i11_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((7 : ℚ) / 4 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((9 : ℚ) / 5 : ℚ) : ℝ) →
      (((259 : ℚ) / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 3, speedWeightSqrt (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact schur_W_jensen_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (7 : ℚ) / 4) (W_hi := (9 : ℚ) / 5) (H_val := (259 : ℚ) / 10) (t0Num := 39) (t0Den := 64) (s2_lo_num := 5803) (s2_lo_den := 2500) (R_hi_num := 2049) (R_hi_den := 5000) sqrtGridOk_11_n225 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i11 : List CellRowHkz3 := [
  ⟨2, 8, 9, (435600 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 11960934, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 1637824266218747463506768585226983387920000, 12010435585186001243226612652286031635876366800000], (23329 : ℚ) / 132, ⟨353, 18, (31 : ℚ) / 66⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (1408969 : ℚ) / 4384836], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 11960934, 32132763], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 1637824266218747463506768585226983387920000, 33037911030215050428042276243770635086962905680000], (8351 : ℚ) / 48, ⟨347, 18, (23 : ℚ) / 24⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 18317031, 32132763], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 3901013903857820935433670554029711135000000, 53508645599630249123243117235951782554201795680000], (27755 : ℚ) / 162, ⟨342, 18, (53 : ℚ) / 81⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 628067, 1282957, 2483435, 4413400, 10994769, 19294099, 32132763], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 794978052297765193510516590273110000, 6550443842753899477508967798251735096617959, 84098947547986150081513194548573814322485511966776], (15871 : ℚ) / 94, ⟨337, 18, (32 : ℚ) / 47⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 628067, 1282957, 2483435, 6675101, 11960934, 19294099, 32132763], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 262347019404651414695793756000, 1376772317271620800279146529592905959, 10096098569985145145879027560682162226830235, 129620417250919763519171819498337891623765172206040], (21307 : ℚ) / 128, ⟨332, 18, (59 : ℚ) / 64⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 628067, 1282957, 3971196, 7361156, 11960934, 19294099, 32132763], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877, 2169737156070976445519052555823767306, 15911040572099221986104723035527396576503490, 204276503795549685741011207866196307440478602937360], (8034 : ℚ) / 49, ⟨327, 18, (45 : ℚ) / 49⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 628067, 2302227, 4413400, 7361156, 11960934, 19294099, 32132763], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176, 3787814058256091886162366094901386928, 27776665478511534056389847364317529071867120, 356615275119008805874546303321758345063933806327680], (3057 : ℚ) / 19, ⟨321, 18, (15 : ℚ) / 19⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8303, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900, (1408969 : ℚ) / 4384836], [176167, 1196615, 2483435, 4413400, 7361156, 11960934, 19294099, 32132763], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580, 6010126972294229184543436051181117240, 44073252758784011158072466230259577605264600, 565841683557100967830743281581649349655916830494400], (7126 : ℚ) / 45, ⟨316, 18, (32 : ℚ) / 45⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 1637824266218747463506768585226983387920000], (8147 : ℚ) / 48, ⟨339, 18, (11 : ℚ) / 24⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 1637824266218747463506768585226983387920000], (40029 : ℚ) / 232, ⟨345, 18, (9 : ℚ) / 116⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 4413400, 7361156, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000, 4248914537354876477391050098875257638520000], (14179 : ℚ) / 82, ⟨345, 18, (34 : ℚ) / 41⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 4413400, 10994769, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 794978052297765193510516590273110000, 6550443842753899477508967798251735096617959], (20123 : ℚ) / 118, ⟨341, 18, (4 : ℚ) / 59⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 2483435, 6675101, 11960934, 19294099], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 262347019404651414695793756000, 1376772317271620800279146529592905959, 10096098569985145145879027560682162226830235], (10988 : ℚ) / 65, ⟨338, 18, (6 : ℚ) / 65⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 1282957, 3971196, 7361156, 11960934, 19294099], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877, 2169737156070976445519052555823767306, 15911040572099221986104723035527396576503490], (14989 : ℚ) / 90, ⟨333, 18, (4 : ℚ) / 45⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 628067, 2302227, 4413400, 7361156, 11960934, 19294099], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176, 3787814058256091886162366094901386928, 27776665478511534056389847364317529071867120], (32369 : ℚ) / 198, ⟨326, 18, (95 : ℚ) / 99⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6529, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004, (4959529 : ℚ) / 25704900], [176167, 1196615, 2483435, 4413400, 7361156, 11960934, 19294099], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580, 6010126972294229184543436051181117240, 44073252758784011158072466230259577605264600], (14865 : ℚ) / 92, ⟨323, 18, (7 : ℚ) / 46⟩⟩,
  ⟨4, 6, 135, (594000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 2483435, 4413400, 7361156], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000], (41393 : ℚ) / 254, ⟨325, 18, (118 : ℚ) / 127⟩⟩,
  ⟨4, 6, 625, (2750000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 2483435, 4413400, 7361156], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 356065937577584714633351562885640000], (35307 : ℚ) / 206, ⟨342, 18, (81 : ℚ) / 103⟩⟩,
  ⟨4, 6, 875, (3850000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 4413400, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000, 911683249939512724789812472549460000], (9244 : ℚ) / 55, ⟨336, 18, (8 : ℚ) / 55⟩⟩,
  ⟨4, 6, 1225, (5390000 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 2483435, 6675101, 11960934], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 262347019404651414695793756000, 1376772317271620800279146529592905959], (5365 : ℚ) / 32, ⟨335, 18, (5 : ℚ) / 16⟩⟩,
  ⟨4, 6, 1323, (5821200 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 1282957, 3971196, 7361156, 11960934], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877, 2169737156070976445519052555823767306], (7451 : ℚ) / 45, ⟨331, 18, (7 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 467, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 628067, 2302227, 4413400, 7361156, 11960934], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176, 3787814058256091886162366094901386928], (14095 : ℚ) / 86, ⟨327, 18, (34 : ℚ) / 43⟩⟩,
  ⟨4, 6, 1701, (7484400 : ℚ) / 467, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196, (477481 : ℚ) / 3992004], [176167, 1196615, 2483435, 4413400, 7361156, 11960934], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580, 6010126972294229184543436051181117240], (25817 : ℚ) / 160, ⟨322, 18, (57 : ℚ) / 80⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 628067, 1282957, 2483435, 4413400], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000], (4053 : ℚ) / 25, ⟨324, 18, (6 : ℚ) / 25⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 628067, 1282957, 2483435, 4413400], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 120792201789288093937677190000], (5575 : ℚ) / 34, ⟨327, 18, (16 : ℚ) / 17⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 2483435, 7361156], [176167, 79609867300, 52135705996097000, 62587768062782534366000, 305285670622963686310259886000], (24711 : ℚ) / 152, ⟨325, 18, (11 : ℚ) / 76⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 1282957, 3971196, 7361156], [176167, 79609867300, 52135705996097000, 140153238151241803183000, 471704755331882635535682929877], (15077 : ℚ) / 92, ⟨327, 18, (35 : ℚ) / 46⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 628067, 2302227, 4413400, 7361156], [176167, 79609867300, 133279655438968000, 279357443592830103190946, 823477580495426493661730217176], (21019 : ℚ) / 130, ⟨323, 18, (24 : ℚ) / 65⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4087, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524, (3621409 : ℚ) / 49196196], [176167, 1196615, 2483435, 4413400, 7361156], [176167, 179769262816, 229670814340947577, 443256633199526890444805, 1306612400053704588470016607580], (8753 : ℚ) / 55, ⟨318, 18, (16 : ℚ) / 55⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 813, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676], [176167, 628067, 1282957, 2483435], [176167, 79609867300, 52135705996097000, 62587768062782534366000], (7466 : ℚ) / 49, ⟨304, 18, (36 : ℚ) / 49⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 813, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676], [176167, 628067, 1282957, 2483435], [176167, 79609867300, 52135705996097000, 62587768062782534366000], (5843 : ℚ) / 37, ⟨315, 18, (31 : ℚ) / 37⟩⟩,
  ⟨6, 4, 151263, (610094100 : ℚ) / 271, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676, (326041 : ℚ) / 7387524], [176167, 628067, 1282957, 4413400], [176167, 79609867300, 52135705996097000, 163207855885539880971000], (41641 : ℚ) / 264, ⟨315, 18, (61 : ℚ) / 132⟩⟩,
  ⟨6, 4, 177147, (714492900 : ℚ) / 271, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 628067, 2302227, 4413400], [176167, 79609867300, 133279655438968000, 279357443592830103190946], (24903 : ℚ) / 160, ⟨311, 18, (23 : ℚ) / 80⟩⟩,
  ⟨6, 4, 321489, (1296672300 : ℚ) / 271, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676, (326041 : ℚ) / 7387524], [176167, 1196615, 2483435, 4413400], [176167, 179769262816, 229670814340947577, 443256633199526890444805], (5317 : ℚ) / 34, ⟨312, 18, (13 : ℚ) / 17⟩⟩,
  ⟨7, 3, 823543, (569421160 : ℚ) / 37, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676], [176167, 628067, 1282957], [176167, 79609867300, 52135705996097000], (30298 : ℚ) / 203, ⟨298, 18, (102 : ℚ) / 203⟩⟩,
  ⟨7, 3, 1058841, (732112920 : ℚ) / 37, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (1545049 : ℚ) / 120428676], [176167, 628067, 1282957], [176167, 79609867300, 52135705996097000], (4519 : ℚ) / 30, ⟨301, 18, (4 : ℚ) / 15⟩⟩,
  ⟨7, 3, 4782969, (23149569960 : ℚ) / 259, [(10609 : ℚ) / 6022116, (3025 : ℚ) / 481636, (2229049 : ℚ) / 89756676], [176167, 628067, 2483435], [176167, 79609867300, 147705600272666400], (33091 : ℚ) / 216, ⟨306, 18, (43 : ℚ) / 108⟩⟩,
  ⟨7, 3, 5845851, (28293918840 : ℚ) / 259, [(10609 : ℚ) / 6022116, (1545049 : ℚ) / 120428676, (2229049 : ℚ) / 89756676], [176167, 1196615, 2483435], [176167, 179769262816, 229670814340947577], (1215 : ℚ) / 8, ⟨303, 18, (3 : ℚ) / 4⟩⟩
]

theorem cells_11_P_baseLcm_i11_ok_p1_p1 :
    ((cells_11_P_baseLcm_i11.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i11_ok_p1_p2 :
    ((cells_11_P_baseLcm_i11.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i11_ok_p1 :
    (cells_11_P_baseLcm_i11.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i11.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i11_ok_p1_p1 cells_11_P_baseLcm_i11_ok_p1_p2

theorem cells_11_P_baseLcm_i11_ok_p2_p1 :
    ((cells_11_P_baseLcm_i11.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i11_ok_p2_p2 :
    ((cells_11_P_baseLcm_i11.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i11_ok_p2 :
    (cells_11_P_baseLcm_i11.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i11.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i11_ok_p2_p1 cells_11_P_baseLcm_i11_ok_p2_p2

theorem cells_11_P_baseLcm_i11_ok :
    cells_11_P_baseLcm_i11.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i11 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i11_ok_p1 cells_11_P_baseLcm_i11_ok_p2

theorem schurSqrt_11_P_baseLcm_i12_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((4121 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (4121 : ℚ) / 50) (e_min_num := 11523) (e_min_den := 10000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i12_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((6439 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (6439 : ℚ) / 100) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i12_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((5063 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (5063 : ℚ) / 100) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i12_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((1991 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (1991 : ℚ) / 50) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i12_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((3131 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (3131 : ℚ) / 100) (e_min_num := 10041) (e_min_den := 10000) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i12_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((9 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((39 : ℚ) / 20 : ℚ) : ℝ) →
      (((618 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (9 : ℚ) / 5) (W_hi := (39 : ℚ) / 20) (H_val := (618 : ℚ) / 25) (e_min_num := 4231) (e_min_den := 5000) sqrtGridOk_11_n195 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i12 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 11925511, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 1630193435078596096239940395010353280789824, 11909736782522401072222057342635038170531832993280], (12908 : ℚ) / 73, ⟨353, 18, (47 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (625681 : ℚ) / 1954404], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 11925511, 32013902], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 1630193435078596096239940395010353280789824, 32747963129491954112341552471662425752638773333184], (7659 : ℚ) / 44, ⟨348, 18, (3 : ℚ) / 22⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 18253141, 32013902], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 3880147496084372544462801714900439147711104, 53010663756746549615441506041617388322644140419200], (23313 : ℚ) / 136, ⟨342, 18, (57 : ℚ) / 68⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 631821, 1293397, 2476971, 4401768, 10960476, 19231231, 32013902], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 793483925582217643560999405490856832, 6515621574624303693569941735780226557250688, 83287046948924422718989380697647564386798209227648], (12839 : ℚ) / 76, ⟨337, 18, (33 : ℚ) / 38⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 631821, 1293397, 2476971, 6655829, 11925511, 19231231, 32013902], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 262659139916993862408016715456, 1374198537417894740490622451828231314, 10039509738784661963497150258770546075316080, 128331749992180273725598081195428754971106671649680], (20653 : ℚ) / 124, ⟨333, 18, (7 : ℚ) / 62⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 631821, 1293397, 3968041, 7340857, 11925511, 19231231, 32013902], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787, 2180606127283142567448965003397604698, 15930897796215000317863252604621948594272560, 203639425263641394328141381034775448259498618807760], (9677 : ℚ) / 59, ⟨328, 18, (2 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 631821, 2299176, 4401768, 7340857, 11925511, 19231231, 32013902], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871, 3764737534479360213327818595276605634, 27504118300396551497713310867884203312426480, 351576095379048287329826505144888237039857905528080], (11915 : ℚ) / 74, ⟨322, 18, (1 : ℚ) / 37⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4121, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716, (625681 : ℚ) / 1954404], [176167, 1193756, 2476971, 4401768, 7340857, 11925511, 19231231, 32013902], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054, 5923429283440499887711818128798351316, 43274915784616928839653983939924691176327520, 553169011027465062387708630543341092083597676405920], (30753 : ℚ) / 194, ⟨317, 18, (4 : ℚ) / 97⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 1630193435078596096239940395010353280789824], (25135 : ℚ) / 148, ⟨339, 18, (49 : ℚ) / 74⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 1630193435078596096239940395010353280789824], (11049 : ℚ) / 64, ⟨345, 18, (9 : ℚ) / 32⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 4401768, 7340857, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856, 4227932933527639594881726087591524765166144], (9516 : ℚ) / 55, ⟨346, 18, (2 : ℚ) / 55⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 4401768, 10960476, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 793483925582217643560999405490856832, 6515621574624303693569941735780226557250688], (14675 : ℚ) / 86, ⟨341, 18, (12 : ℚ) / 43⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 2476971, 6655829, 11925511, 19231231], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 262659139916993862408016715456, 1374198537417894740490622451828231314, 10039509738784661963497150258770546075316080], (25373 : ℚ) / 150, ⟨338, 18, (23 : ℚ) / 75⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 1293397, 3968041, 7340857, 11925511, 19231231], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787, 2180606127283142567448965003397604698, 15930897796215000317863252604621948594272560], (26325 : ℚ) / 158, ⟨333, 18, (18 : ℚ) / 79⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 631821, 2299176, 4401768, 7340857, 11925511, 19231231], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871, 3764737534479360213327818595276605634, 27504118300396551497713310867884203312426480], (12598 : ℚ) / 77, ⟨327, 18, (17 : ℚ) / 77⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6439, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500, (137641 : ℚ) / 715716], [176167, 1193756, 2476971, 4401768, 7340857, 11925511, 19231231], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054, 5923429283440499887711818128798351316, 43274915784616928839653983939924691176327520], (26851 : ℚ) / 166, ⟨323, 18, (42 : ℚ) / 83⟩⟩,
  ⟨4, 6, 135, (6534000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 2476971, 4401768, 7340857], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856], (9457 : ℚ) / 58, ⟨326, 18, (3 : ℚ) / 29⟩⟩,
  ⟨4, 6, 625, (30250000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 2476971, 4401768, 7340857], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 355576110013666483062830999898869856], (17491 : ℚ) / 102, ⟨342, 18, (49 : ℚ) / 51⟩⟩,
  ⟨4, 6, 875, (42350000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 4401768, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504, 910235541925594327452687991303469472], (5213 : ℚ) / 31, ⟨336, 18, (10 : ℚ) / 31⟩⟩,
  ⟨4, 6, 1225, (59290000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 2476971, 6655829, 11925511], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 262659139916993862408016715456, 1374198537417894740490622451828231314], (11239 : ℚ) / 67, ⟨335, 18, (33 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 1293397, 3968041, 7340857, 11925511], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787, 2180606127283142567448965003397604698], (16563 : ℚ) / 100, ⟨331, 18, (13 : ℚ) / 50⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 631821, 2299176, 4401768, 7340857, 11925511], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871, 3764737534479360213327818595276605634], (18369 : ℚ) / 112, ⟨328, 18, (1 : ℚ) / 56⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900, (67081 : ℚ) / 562500], [176167, 1193756, 2476971, 4401768, 7340857, 11925511], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054, 5923429283440499887711818128798351316], (5007 : ℚ) / 31, ⟨323, 18, (1 : ℚ) / 31⟩⟩,
  ⟨5, 5, 3125, (6875000 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 631821, 1293397, 2476971, 4401768], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504], (8924 : ℚ) / 55, ⟨324, 18, (28 : ℚ) / 55⟩⟩,
  ⟨5, 5, 4375, (9625000 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 631821, 1293397, 2476971, 4401768], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 120981742986914136680730321504], (26585 : ℚ) / 162, ⟨328, 18, (17 : ℚ) / 81⟩⟩,
  ⟨5, 5, 8575, (18865000 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 2476971, 7340857], [176167, 80271198218, 53105498232271568, 62854286964762588824032, 305716086407891249104965708352], (17247 : ℚ) / 106, ⟨325, 18, (22 : ℚ) / 53⟩⟩,
  ⟨5, 5, 16807, (36975400 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 1293397, 3968041, 7340857], [176167, 80271198218, 53105498232271568, 142038302213955755721792, 475631558517424121307510883787], (22301 : ℚ) / 136, ⟨327, 18, (65 : ℚ) / 68⟩⟩,
  ⟨5, 5, 19683, (43302600 : ℚ) / 181, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 631821, 2299176, 4401768, 7340857], [176167, 80271198218, 133840583704773390, 279392922955558069869639, 821160666536528212015087418871], (21687 : ℚ) / 134, ⟨323, 18, (46 : ℚ) / 67⟩⟩,
  ⟨5, 5, 19683, (43302600 : ℚ) / 181, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100, (100489 : ℚ) / 1368900], [176167, 1193756, 2476971, 4401768, 7340857], [176167, 179265601363, 228385733855502238, 439596175367869141195686, 1292012283465775146327687570054], (27727 : ℚ) / 174, ⟨318, 18, (61 : ℚ) / 87⟩⟩,
  ⟨6, 4, 21875, (1058750000 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900], [176167, 631821, 1293397, 2476971], [176167, 80271198218, 53105498232271568, 62854286964762588824032], (26239 : ℚ) / 172, ⟨305, 18, (9 : ℚ) / 86⟩⟩,
  ⟨6, 4, 60025, (2905210000 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900], [176167, 631821, 1293397, 2476971], [176167, 80271198218, 53105498232271568, 62854286964762588824032], (7589 : ℚ) / 48, ⟨316, 18, (5 : ℚ) / 24⟩⟩,
  ⟨6, 4, 151263, (7321129200 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484, (11449 : ℚ) / 260100], [176167, 631821, 1293397, 4401768], [176167, 80271198218, 53105498232271568, 165071590645744206095728], (19261 : ℚ) / 122, ⟨315, 18, (46 : ℚ) / 61⟩⟩,
  ⟨6, 4, 177147, (8573914800 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 631821, 2299176, 4401768], [176167, 80271198218, 133840583704773390, 279392922955558069869639], (19949 : ℚ) / 128, ⟨311, 18, (45 : ℚ) / 64⟩⟩,
  ⟨6, 4, 321489, (15560067600 : ℚ) / 3131, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900, (11449 : ℚ) / 260100], [176167, 1193756, 2476971, 4401768], [176167, 179265601363, 228385733855502238, 439596175367869141195686], (40099 : ℚ) / 256, ⟨313, 18, (35 : ℚ) / 128⟩⟩,
  ⟨7, 3, 823543, (4982435150 : ℚ) / 309, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484], [176167, 631821, 1293397], [176167, 80271198218, 53105498232271568], (4781 : ℚ) / 32, ⟨298, 18, (13 : ℚ) / 16⟩⟩,
  ⟨7, 3, 1058841, (2135329350 : ℚ) / 103, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (388129 : ℚ) / 30008484], [176167, 631821, 1293397], [176167, 80271198218, 53105498232271568], (7841 : ℚ) / 52, ⟨301, 18, (15 : ℚ) / 26⟩⟩,
  ⟨7, 3, 4782969, (9645654150 : ℚ) / 103, [(10609 : ℚ) / 6022116, (961 : ℚ) / 152100, (139129 : ℚ) / 5616900], [176167, 631821, 2476971], [176167, 80271198218, 148112401391942700], (12889 : ℚ) / 84, ⟨306, 18, (37 : ℚ) / 42⟩⟩,
  ⟨7, 3, 5845851, (11789132850 : ℚ) / 103, [(10609 : ℚ) / 6022116, (388129 : ℚ) / 30008484, (139129 : ℚ) / 5616900], [176167, 1193756, 2476971], [176167, 179265601363, 228385733855502238], (23433 : ℚ) / 154, ⟨304, 18, (25 : ℚ) / 77⟩⟩
]

theorem cells_11_P_baseLcm_i12_ok_p1_p1 :
    ((cells_11_P_baseLcm_i12.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i12_ok_p1_p2 :
    ((cells_11_P_baseLcm_i12.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i12_ok_p1 :
    (cells_11_P_baseLcm_i12.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i12.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i12_ok_p1_p1 cells_11_P_baseLcm_i12_ok_p1_p2

theorem cells_11_P_baseLcm_i12_ok_p2_p1 :
    ((cells_11_P_baseLcm_i12.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i12_ok_p2_p2 :
    ((cells_11_P_baseLcm_i12.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i12_ok_p2 :
    (cells_11_P_baseLcm_i12.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i12.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i12_ok_p2_p1 cells_11_P_baseLcm_i12_ok_p2_p2

theorem cells_11_P_baseLcm_i12_ok :
    cells_11_P_baseLcm_i12.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i12 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i12_ok_p1 cells_11_P_baseLcm_i12_ok_p2

theorem schurSqrt_11_P_baseLcm_i13_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((4201 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (4201 : ℚ) / 50) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i13_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((6513 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (6513 : ℚ) / 100) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i13_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((1262 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (1262 : ℚ) / 25) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i13_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((3913 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (3913 : ℚ) / 100) (e_min_num := 23493) (e_min_den := 20000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i13_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((767 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (767 : ℚ) / 25) (e_min_num := 123) (e_min_den := 125) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i13_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((39 : ℚ) / 20 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((23 : ℚ) / 10 : ℚ) : ℝ) →
      (((2413 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (39 : ℚ) / 20) (W_hi := (23 : ℚ) / 10) (H_val := (2413 : ℚ) / 100) (e_min_num := 123) (e_min_den := 125) sqrtGridOk_11_n170 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i13 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 11819976, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 1603328661346983244033706243827046719140000, 11682283921984022254522228759503451871221488660000], (7957 : ℚ) / 45, ⟨353, 18, (29 : ℚ) / 45⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (5621641 : ℚ) / 17690436], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 11819976, 31777854], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 1603328661346983244033706243827046719140000, 31999037817066407252468937102138451520896384920000], (13579 : ℚ) / 78, ⟨348, 18, (7 : ℚ) / 39⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 18126205, 31777854], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 3840499326856049519753905249586981660280000, 52052951887538307962373820407979380195509152246530], (27769 : ℚ) / 162, ⟨342, 18, (67 : ℚ) / 81⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 641285, 1318057, 2464092, 4367067, 10885845, 19106245, 31777854], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 788364833124326326000645081561146000, 6434173172792958027106407819406067871768489, 81531326683921802072903801282056304298512431128801], (15543 : ℚ) / 92, ⟨337, 18, (41 : ℚ) / 46⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 641285, 1318057, 2464092, 6601971, 11819976, 19106245, 31777854], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 262969727369081136842382237480, 1362331480459386669748192796620521482, 9926313633795334850799494980039410438130658, 125782365178823669253404537784522213662510389088722], (6829 : ℚ) / 41, ⟨333, 18, (5 : ℚ) / 41⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 641285, 1318057, 3963921, 7300447, 11819976, 19106245, 31777854], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518, 2196634878932614092655385793671057022, 16005272622685459152278065191465818976630918, 202812556613074668363139101382764994936647130207062], (37049 : ℚ) / 226, ⟨327, 18, (98 : ℚ) / 113⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 641285, 2289107, 4367067, 7300447, 11819976, 19106245, 31777854], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140, 3692914528316425601330349718232041060, 26907568647321594049779685911112855582205140, 340962189039518137055534716008430860811170891870260], (19007 : ℚ) / 118, ⟨322, 18, (9 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124, (5621641 : ℚ) / 17690436], [176167, 1188060, 2464092, 4367067, 7300447, 11819976, 19106245, 31777854], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500, 5697546512281145240183215357538767500, 41513856528492227848044516379958637933457500, 526047358011150870829331526160931296065341458117500], (14917 : ℚ) / 94, ⟨317, 18, (18 : ℚ) / 47⟩⟩,
  ⟨3, 7, 27, (435600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 1603328661346983244033706243827046719140000], (9682 : ℚ) / 57, ⟨339, 18, (41 : ℚ) / 57⟩⟩,
  ⟨3, 7, 45, (726000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 1603328661346983244033706243827046719140000], (21411 : ℚ) / 124, ⟨345, 18, (21 : ℚ) / 62⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 4188174100326138429125389195635399286680000], (23529 : ℚ) / 136, ⟨346, 18, (1 : ℚ) / 68⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 4367067, 10885845, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 788364833124326326000645081561146000, 6434173172792958027106407819406067871768489], (8191 : ℚ) / 48, ⟨341, 18, (7 : ℚ) / 24⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 2464092, 6601971, 11819976, 19106245], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 262969727369081136842382237480, 1362331480459386669748192796620521482, 9926313633795334850799494980039410438130658], (12179 : ℚ) / 72, ⟨338, 18, (11 : ℚ) / 36⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 1318057, 3963921, 7300447, 11819976, 19106245], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518, 2196634878932614092655385793671057022, 16005272622685459152278065191465818976630918], (9825 : ℚ) / 59, ⟨333, 18, (3 : ℚ) / 59⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 641285, 2289107, 4367067, 7300447, 11819976, 19106245], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140, 3692914528316425601330349718232041060, 26907568647321594049779685911112855582205140], (33061 : ℚ) / 202, ⟨327, 18, (34 : ℚ) / 101⟩⟩,
  ⟨3, 7, 165, (2662000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324, (19321 : ℚ) / 101124], [176167, 1188060, 2464092, 4367067, 7300447, 11819976, 19106245], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500, 5697546512281145240183215357538767500, 41513856528492227848044516379958637933457500], (13925 : ℚ) / 86, ⟨323, 18, (36 : ℚ) / 43⟩⟩,
  ⟨4, 6, 135, (816750 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (22179 : ℚ) / 136, ⟨326, 18, (11 : ℚ) / 68⟩⟩,
  ⟨4, 6, 625, (3781250 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (17837 : ℚ) / 104, ⟨343, 18, (1 : ℚ) / 52⟩⟩,
  ⟨4, 6, 875, (5293750 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 4367067, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 901336317953424674683988584083213000], (13795 : ℚ) / 82, ⟨336, 18, (19 : ℚ) / 41⟩⟩,
  ⟨4, 6, 1225, (7411250 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 2464092, 6601971, 11819976], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 262969727369081136842382237480, 1362331480459386669748192796620521482], (9733 : ℚ) / 58, ⟨335, 18, (18 : ℚ) / 29⟩⟩,
  ⟨4, 6, 1323, (8004150 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 1318057, 3963921, 7300447, 11819976], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518, 2196634878932614092655385793671057022], (5465 : ℚ) / 33, ⟨331, 18, (7 : ℚ) / 33⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 641285, 2289107, 4367067, 7300447, 11819976], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140, 3692914528316425601330349718232041060], (10012 : ℚ) / 61, ⟨328, 18, (16 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (4280761 : ℚ) / 36216324], [176167, 1188060, 2464092, 4367067, 7300447, 11819976], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500, 5697546512281145240183215357538767500], (21027 : ℚ) / 130, ⟨323, 18, (32 : ℚ) / 65⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (25327 : ℚ) / 156, ⟨324, 18, (55 : ℚ) / 78⟩⟩,
  ⟨5, 5, 4375, (30250000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (10509 : ℚ) / 64, ⟨328, 18, (13 : ℚ) / 32⟩⟩,
  ⟨5, 5, 8575, (59290000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 307359146028700307953262902600], (5046 : ℚ) / 31, ⟨325, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 16807, (116208400 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 3963921, 7300447], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518], (25577 : ℚ) / 156, ⟨327, 18, (71 : ℚ) / 78⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 2289107, 4367067, 7300447], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140], (4859 : ℚ) / 30, ⟨323, 18, (14 : ℚ) / 15⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 1188060, 2464092, 4367067, 7300447], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500], (8777 : ℚ) / 55, ⟨319, 18, (9 : ℚ) / 55⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (8851 : ℚ) / 58, ⟨305, 18, (6 : ℚ) / 29⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (9173 : ℚ) / 58, ⟨316, 18, (9 : ℚ) / 29⟩⟩,
  ⟨6, 4, 151263, (1830282300 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 4367067], [176167, 81938442706, 55453643747025032, 169078714321116792818320], (67247 : ℚ) / 426, ⟨315, 18, (152 : ℚ) / 213⟩⟩,
  ⟨6, 4, 177147, (2143478700 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 2289107, 4367067], [176167, 81938442706, 135019968536686332, 278552943515051356590353], (15442 : ℚ) / 99, ⟨311, 18, (95 : ℚ) / 99⟩⟩,
  ⟨6, 4, 321489, (3890016900 : ℚ) / 767, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 1188060, 2464092, 4367067], [176167, 178262154131, 225836062071315765, 429760380220162117900875], (18511 : ℚ) / 118, ⟨313, 18, (44 : ℚ) / 59⟩⟩,
  ⟨7, 3, 823543, (39859481200 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (12392 : ℚ) / 83, ⟨298, 18, (50 : ℚ) / 83⟩⟩,
  ⟨7, 3, 1058841, (51247904400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (9041 : ℚ) / 60, ⟨301, 18, (11 : ℚ) / 30⟩⟩,
  ⟨7, 3, 4782969, (231495699600 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516], [176167, 641285, 2464092], [176167, 81938442706, 149357966933595742], (8444 : ℚ) / 55, ⟨307, 18, (3 : ℚ) / 55⟩⟩,
  ⟨7, 3, 5845851, (282939188400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 1188060, 2464092], [176167, 178262154131, 225836062071315765], (36718 : ℚ) / 241, ⟨304, 18, (172 : ℚ) / 241⟩⟩
]

theorem cells_11_P_baseLcm_i13_ok_p1_p1 :
    ((cells_11_P_baseLcm_i13.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i13_ok_p1_p2 :
    ((cells_11_P_baseLcm_i13.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i13_ok_p1 :
    (cells_11_P_baseLcm_i13.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i13.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i13_ok_p1_p1 cells_11_P_baseLcm_i13_ok_p1_p2

theorem cells_11_P_baseLcm_i13_ok_p2_p1 :
    ((cells_11_P_baseLcm_i13.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i13_ok_p2_p2 :
    ((cells_11_P_baseLcm_i13.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i13_ok_p2 :
    (cells_11_P_baseLcm_i13.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i13.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i13_ok_p2_p1 cells_11_P_baseLcm_i13_ok_p2_p2

theorem cells_11_P_baseLcm_i13_ok :
    cells_11_P_baseLcm_i13.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i13 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i13_ok_p1 cells_11_P_baseLcm_i13_ok_p2

def bPrior_11_P_baseLcm_i13_s2 : ℚ := (10151 : ℚ) / 56
def prevCells_11_P_baseLcm_i13_s2 : List CellRowHkz3 := [
  ⟨2, 8, 9, (217800 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 4188822, 6363765, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 109609724664562523250719007600, 236684336864045061765286260652879219, 649148686977268517867230025508656817729263, 5205695994421452198203070257740704324084475980958], (10151 : ℚ) / 56, ⟨362, 18, (15 : ℚ) / 28⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (1 : ℚ) / 4], [176167, 641285, 1318057, 2464092, 4188822, 6363765, 9106442, 24999999], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 109609724664562523250719007600, 236684336864045061765286260652879219, 649148686977268517867230025508656817729263, 10317281657948374893028338842533291126018652058491], (13163 : ℚ) / 73, ⟨360, 18, (46 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 15128526, 25000000], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 2777055623271458429843492793047988862140000, 27216930332830796719599055397768049367416319332244], (8749 : ℚ) / 50, ⟨349, 18, (24 : ℚ) / 25⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 641285, 1318057, 2464092, 4367067, 9106442, 16135774, 25000000], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 573168250397329696039550247519375000, 4028989923901962346921083820495863307500000, 35457617741199350626385726287430591453728206734693], (27417 : ℚ) / 158, ⟨347, 18, (4 : ℚ) / 79⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 641285, 1318057, 2464092, 5401841, 9106442, 16135774, 25000000], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 186699285698975426946406981880, 686683555037751350239671068070048979, 4826926687300626774282927508258973529652028, 42479957650860570760227945268391962227699831416168], (19151 : ℚ) / 111, ⟨345, 18, (7 : ℚ) / 111⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 641285, 1318057, 3340362, 5890558, 9106442, 16135774, 25000000], [176167, 81938442706, 55453643747025032, 112144181017827457338760, 283937577247533931075619917967, 913110289854588658691094180233550367, 6418555380004135405374386436129463068364844, 56487280289471146274044402698459565708021147902021], (33167 : ℚ) / 194, ⟨341, 18, (90 : ℚ) / 97⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 641285, 2464092, 4367067, 7300447, 9106442, 17125708, 25000000], [176167, 81938442706, 149357966933595742, 278552943515051356590353, 817101633448181348395009683140, 1423933441455426261431074919225655433, 11418901033326490333801330443199044941572178, 88088074698898554040107680548298941482534484370109], (24941 : ℚ) / 148, ⟨337, 18, (3 : ℚ) / 74⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 4201, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924, (1 : ℚ) / 4], [176167, 1188060, 2464092, 4188822, 6363765, 9106442, 16135774, 25000000], [176167, 178262154131, 225836062071315765, 389506231336260439368450, 841075227133032971971472923024, 2306797680727545472467803442100695248, 16215246754663918671073049705268564329014336, 142704258850384493387385330939432608975782178209536], (41135 : ℚ) / 248, ⟨331, 18, (91 : ℚ) / 124⟩⟩,
  ⟨3, 7, 27, (435600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 4188822, 6363765, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 109609724664562523250719007600, 236684336864045061765286260652879219, 649148686977268517867230025508656817729263], (37589 : ℚ) / 215, ⟨349, 18, (143 : ℚ) / 215⟩⟩,
  ⟨3, 7, 45, (726000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 4188822, 6363765, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 109609724664562523250719007600, 236684336864045061765286260652879219, 649148686977268517867230025508656817729263], (16876 : ℚ) / 95, ⟨355, 18, (27 : ℚ) / 95⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 4367067, 7300447, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000, 3485567316088628247602317994403924142260000], (10093 : ℚ) / 58, ⟨348, 18, (1 : ℚ) / 29⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6513, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 4367067, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 573168250397329696039550247519375000, 4596388662690792522240299955223708278750000], (40019 : ℚ) / 232, ⟨344, 18, (115 : ℚ) / 116⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 2464092, 5401841, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 186699285698975426946406981880, 686683555037751350239671068070048979, 5506698085673368119431086047357829395629414], (16205 : ℚ) / 94, ⟨344, 18, (37 : ℚ) / 47⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 1318057, 3340362, 5890558, 9106442, 17125708], [176167, 81938442706, 55453643747025032, 112144181017827457338760, 283937577247533931075619917967, 913110289854588658691094180233550367, 7322474301681047774627096062344782517370622], (32457 : ℚ) / 190, ⟨341, 18, (62 : ℚ) / 95⟩⟩,
  ⟨3, 7, 147, (2371600 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 641285, 2464092, 4367067, 7300447, 9106442, 17125708], [176167, 81938442706, 149357966933595742, 278552943515051356590353, 817101633448181348395009683140, 1423933441455426261431074919225655433, 11418901033326490333801330443199044941572178], (5725 : ℚ) / 34, ⟨336, 18, (13 : ℚ) / 17⟩⟩,
  ⟨3, 7, 165, (2662000 : ℚ) / 2171, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364, (133225 : ℚ) / 777924], [176167, 1188060, 2464092, 4188822, 6363765, 9106442, 17125708], [176167, 178262154131, 225836062071315765, 389506231336260439368450, 841075227133032971971472923024, 2306797680727545472467803442100695248, 18498824209937260670814992237921073978647968], (19631 : ℚ) / 118, ⟨332, 18, (43 : ℚ) / 59⟩⟩,
  ⟨4, 6, 135, (816750 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (22179 : ℚ) / 136, ⟨326, 18, (11 : ℚ) / 68⟩⟩,
  ⟨4, 6, 625, (3781250 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 4367067, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 354755697185919869976209079270660000], (17837 : ℚ) / 104, ⟨343, 18, (1 : ℚ) / 52⟩⟩,
  ⟨4, 6, 875, (5293750 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 4367067, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000, 573168250397329696039550247519375000], (23901 : ℚ) / 140, ⟨341, 18, (31 : ℚ) / 70⟩⟩,
  ⟨4, 6, 1225, (7411250 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 2464092, 5401841, 9106442], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 186699285698975426946406981880, 686683555037751350239671068070048979], (10981 : ℚ) / 64, ⟨343, 18, (5 : ℚ) / 32⟩⟩,
  ⟨4, 6, 1323, (8004150 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 1318057, 3340362, 5890558, 9106442], [176167, 81938442706, 55453643747025032, 112144181017827457338760, 283937577247533931075619917967, 913110289854588658691094180233550367], (12953 : ℚ) / 76, ⟨340, 18, (33 : ℚ) / 38⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 641285, 2464092, 4367067, 7300447, 9106442], [176167, 81938442706, 149357966933595742, 278552943515051356590353, 817101633448181348395009683140, 1423933441455426261431074919225655433], (8638 : ℚ) / 51, ⟨338, 18, (38 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1701, (10291050 : ℚ) / 631, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564, (3916441 : ℚ) / 43007364], [176167, 1188060, 2464092, 4188822, 6363765, 9106442], [176167, 178262154131, 225836062071315765, 389506231336260439368450, 841075227133032971971472923024, 2306797680727545472467803442100695248], (9503 : ℚ) / 57, ⟨333, 18, (25 : ℚ) / 57⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (25327 : ℚ) / 156, ⟨324, 18, (55 : ℚ) / 78⟩⟩,
  ⟨5, 5, 4375, (30250000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 2464092, 4367067], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 120937518216501056793258657000], (10509 : ℚ) / 64, ⟨328, 18, (13 : ℚ) / 32⟩⟩,
  ⟨5, 5, 8575, (59290000 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 2464092, 7300447], [176167, 81938442706, 55453643747025032, 63551816611621832548120, 307359146028700307953262902600], (5046 : ℚ) / 31, ⟨325, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 16807, (116208400 : ℚ) / 559, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 1318057, 3963921, 7300447], [176167, 81938442706, 55453643747025032, 146722799659078639267648, 486031814140945680989188429518], (25577 : ℚ) / 156, ⟨327, 18, (71 : ℚ) / 78⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 641285, 2289107, 4367067, 7300447], [176167, 81938442706, 135019968536686332, 278552943515051356590353, 817101633448181348395009683140], (4859 : ℚ) / 30, ⟨323, 18, (14 : ℚ) / 15⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 3913, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684, (225625 : ℚ) / 3090564], [176167, 1188060, 2464092, 4367067, 7300447], [176167, 178262154131, 225836062071315765, 429760380220162117900875, 1260650504130219153408068707500], (8777 : ℚ) / 55, ⟨319, 18, (9 : ℚ) / 55⟩⟩,
  ⟨6, 4, 21875, (264687500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (8851 : ℚ) / 58, ⟨305, 18, (6 : ℚ) / 29⟩⟩,
  ⟨6, 4, 60025, (726302500 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 641285, 1318057, 2464092], [176167, 81938442706, 55453643747025032, 63551816611621832548120], (9173 : ℚ) / 58, ⟨316, 18, (9 : ℚ) / 29⟩⟩,
  ⟨6, 4, 151263, (1830282300 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396, (2920681 : ℚ) / 66879684], [176167, 641285, 1318057, 4367067], [176167, 81938442706, 55453643747025032, 169078714321116792818320], (67247 : ℚ) / 426, ⟨315, 18, (152 : ℚ) / 213⟩⟩,
  ⟨6, 4, 177147, (2143478700 : ℚ) / 767, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 641285, 2289107, 4367067], [176167, 81938442706, 135019968536686332, 278552943515051356590353], (15442 : ℚ) / 99, ⟨311, 18, (95 : ℚ) / 99⟩⟩,
  ⟨6, 4, 321489, (3890016900 : ℚ) / 767, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516, (2920681 : ℚ) / 66879684], [176167, 1188060, 2464092, 4367067], [176167, 178262154131, 225836062071315765, 429760380220162117900875], (18511 : ℚ) / 118, ⟨313, 18, (44 : ℚ) / 59⟩⟩,
  ⟨7, 3, 823543, (39859481200 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (12392 : ℚ) / 83, ⟨298, 18, (50 : ℚ) / 83⟩⟩,
  ⟨7, 3, 1058841, (51247904400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (1570009 : ℚ) / 119115396], [176167, 641285, 1318057], [176167, 81938442706, 55453643747025032], (9041 : ℚ) / 60, ⟨301, 18, (11 : ℚ) / 30⟩⟩,
  ⟨7, 3, 4782969, (231495699600 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (994009 : ℚ) / 155002500, (555025 : ℚ) / 22524516], [176167, 641285, 2464092], [176167, 81938442706, 149357966933595742], (8444 : ℚ) / 55, ⟨307, 18, (3 : ℚ) / 55⟩⟩,
  ⟨7, 3, 5845851, (282939188400 : ℚ) / 2413, [(10609 : ℚ) / 6022116, (1570009 : ℚ) / 119115396, (555025 : ℚ) / 22524516], [176167, 1188060, 2464092], [176167, 178262154131, 225836062071315765], (36718 : ℚ) / 241, ⟨304, 18, (172 : ℚ) / 241⟩⟩
]

theorem prevCells_11_P_baseLcm_i13_s2_ok_p1_p1 :
    ((prevCells_11_P_baseLcm_i13_s2.take 19).take 9).all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_P_baseLcm_i13_s2_ok_p1_p2 :
    ((prevCells_11_P_baseLcm_i13_s2.take 19).drop 9).all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_P_baseLcm_i13_s2_ok_p1 :
    (prevCells_11_P_baseLcm_i13_s2.take 19).all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 9 (prevCells_11_P_baseLcm_i13_s2.take 19) (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) prevCells_11_P_baseLcm_i13_s2_ok_p1_p1 prevCells_11_P_baseLcm_i13_s2_ok_p1_p2

theorem prevCells_11_P_baseLcm_i13_s2_ok_p2_p1 :
    ((prevCells_11_P_baseLcm_i13_s2.drop 19).take 9).all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_P_baseLcm_i13_s2_ok_p2_p2 :
    ((prevCells_11_P_baseLcm_i13_s2.drop 19).drop 9).all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem prevCells_11_P_baseLcm_i13_s2_ok_p2 :
    (prevCells_11_P_baseLcm_i13_s2.drop 19).all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 9 (prevCells_11_P_baseLcm_i13_s2.drop 19) (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) prevCells_11_P_baseLcm_i13_s2_ok_p2_p1 prevCells_11_P_baseLcm_i13_s2_ok_p2_p2

theorem prevCells_11_P_baseLcm_i13_s2_ok :
    prevCells_11_P_baseLcm_i13_s2.all (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 19 prevCells_11_P_baseLcm_i13_s2 (checkCellRowHkz3 11 bPrior_11_P_baseLcm_i13_s2) prevCells_11_P_baseLcm_i13_s2_ok_p1 prevCells_11_P_baseLcm_i13_s2_ok_p2

def lamList_11_P_baseLcm_i13_s2 : List (ℕ × ℚ) := [(2, (17288754490551532 : ℚ)), (3, (6932156053421361 : ℚ)), (4, (1783936707109076 : ℚ)), (5, (361757051452629 : ℚ)), (6, (94450486548363 : ℚ)), (7, (32023527758158 : ℚ))]
theorem lamList_11_P_baseLcm_i13_s2_ok_p1_p1 :
    ((prevCells_11_P_baseLcm_i13_s2.take 19).take 9).all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_P_baseLcm_i13_s2_ok_p1_p2 :
    ((prevCells_11_P_baseLcm_i13_s2.take 19).drop 9).all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_P_baseLcm_i13_s2_ok_p1 :
    (prevCells_11_P_baseLcm_i13_s2.take 19).all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 9 (prevCells_11_P_baseLcm_i13_s2.take 19) (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) lamList_11_P_baseLcm_i13_s2_ok_p1_p1 lamList_11_P_baseLcm_i13_s2_ok_p1_p2

theorem lamList_11_P_baseLcm_i13_s2_ok_p2_p1 :
    ((prevCells_11_P_baseLcm_i13_s2.drop 19).take 9).all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_P_baseLcm_i13_s2_ok_p2_p2 :
    ((prevCells_11_P_baseLcm_i13_s2.drop 19).drop 9).all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true := by
  decide +kernel

theorem lamList_11_P_baseLcm_i13_s2_ok_p2 :
    (prevCells_11_P_baseLcm_i13_s2.drop 19).all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 9 (prevCells_11_P_baseLcm_i13_s2.drop 19) (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) lamList_11_P_baseLcm_i13_s2_ok_p2_p1 lamList_11_P_baseLcm_i13_s2_ok_p2_p2

theorem lamList_11_P_baseLcm_i13_s2_ok :
    prevCells_11_P_baseLcm_i13_s2.all (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) = true :=
  LinearMetricW.list_all_of_split 19 prevCells_11_P_baseLcm_i13_s2 (checkCellRowLamHkz3 lamList_11_P_baseLcm_i13_s2) lamList_11_P_baseLcm_i13_s2_ok_p1 lamList_11_P_baseLcm_i13_s2_ok_p2

def pdW_11_P_baseLcm_i13_s2 : List PddWitnessLin := [
  ⟨7, 3, 277, (1136 : ℚ), ⟨351, 18, (24 : ℚ) / 83⟩, 182, 1, 73, 100⟩,
  ⟨7, 4, 277, (2649 : ℚ), ⟨347, 18, (14 : ℚ) / 37⟩, 182, 1, 73, 100⟩,
  ⟨8, 2, 176, (717 : ℚ), ⟨357, 18, (49 : ℚ) / 55⟩, 182, 1, 73, 100⟩,
  ⟨8, 3, 176, (1812 : ℚ), ⟨351, 18, (14 : ℚ) / 59⟩, 182, 1, 73, 100⟩,
  ⟨9, 2, 67, (693 : ℚ), ⟨358, 18, (2 : ℚ) / 55⟩, 182, 1, 73, 100⟩
]

theorem pdW_11_P_baseLcm_i13_s2_ok :
    pdW_11_P_baseLcm_i13_s2.all (checkPddWitnessRowLinQ 256 11 bPrior_11_P_baseLcm_i13_s2 sharpMSqrt_11 lamList_11_P_baseLcm_i13_s2 NQ_11_P_baseLcm facs_11_P_baseLcm) = true := by
  decide +kernel

theorem schurSqrt_11_P_baseLcm_i14_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((8857 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (8857 : ℚ) / 100) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i14_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((6697 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (6697 : ℚ) / 100) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i14_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((5063 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (5063 : ℚ) / 100) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i14_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((957 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (957 : ℚ) / 25) (e_min_num := 3023) (e_min_den := 2000) sqrtGridOk_11_n130 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i14_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((1469 : ℚ) / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (1469 : ℚ) / 50) (e_min_num := 11377) (e_min_den := 10000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i14_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((23 : ℚ) / 10 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((17 : ℚ) / 5 : ℚ) : ℝ) →
      (((2277 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (23 : ℚ) / 10) (W_hi := (17 : ℚ) / 5) (H_val := (2277 : ℚ) / 100) (e_min_num := 11377) (e_min_den := 10000) sqrtGridOk_11_n150 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i14 : List CellRowHkz3 := [
  ⟨2, 8, 9, (435600 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 11612176, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 1558513434147896409926342915802996268382700, 11104454973706786357617491065383822502114788981000], (15913 : ℚ) / 90, ⟨353, 18, (28 : ℚ) / 45⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1399489 : ℚ) / 4485924], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 11612176, 31197340], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 1558513434147896409926342915802996268382700, 30523741203989751443418653926239873607663194262800], (20539 : ℚ) / 118, ⟨348, 18, (7 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 17802672, 31197340], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 3735660135875609222040455285816769377209452, 49678888770689818448376419725746543726931363628976], (15767 : ℚ) / 92, ⟨342, 18, (35 : ℚ) / 46⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 658616, 1372343, 2464092, 4321248, 10697073, 18737206, 31197340], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 784179838572788721404066043841053300, 6259670407104361284155918561472899325601728, 77996332068354893584994822169039562965507161511552], (23477 : ℚ) / 139, ⟨337, 18, (111 : ℚ) / 139⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 658616, 1372343, 2464092, 6510066, 11612176, 18737206, 31197340], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 267950138509788632676285827166, 1357301571102484701848356333316485494, 9670814413152336575210594325569958639314820, 120499643477009476140225083516241311020320325385880], (11822 : ℚ) / 71, ⟨333, 18, (1 : ℚ) / 71⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 658616, 1372343, 3941238, 7180701, 11612176, 18737206, 31197340], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397, 2220998769194419956567737867750045575, 15824682860473318023143829339855107223242250, 197177668949000845992987214847726176585966349461500], (20311 : ℚ) / 124, ⟨327, 18, (37 : ℚ) / 62⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 658616, 2278509, 4321248, 7180701, 11612176, 18737206, 31197340], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354, 3538172252857855688257188949979142150, 25209583446779807514503118984269887193014500, 314114787831058270124915805961946686589844533943000], (9513 : ℚ) / 59, ⟨322, 18, (28 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 8857, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844, (1399489 : ℚ) / 4485924], [176167, 1188060, 2464092, 4321248, 7180701, 11612176, 18737206, 31197340], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020, 5314628893408415824541955863087479500, 37866890304401765002336171783174184061885000, 471826527356146781765619013465369278751751392590000], (345029 : ℚ) / 2170, ⟨317, 18, (1084 : ℚ) / 1085⟩⟩,
  ⟨3, 7, 27, (1306800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 1558513434147896409926342915802996268382700], (13589 : ℚ) / 80, ⟨339, 18, (29 : ℚ) / 40⟩⟩,
  ⟨3, 7, 45, (2178000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 1558513434147896409926342915802996268382700], (11051 : ℚ) / 64, ⟨345, 18, (11 : ℚ) / 32⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 4321248, 7180701, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812, 4064328083605872898029624794947936159077060], (8997 : ℚ) / 52, ⟨346, 18, (1 : ℚ) / 26⟩⟩,
  ⟨3, 7, 125, (6050000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 4321248, 10697073, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 784179838572788721404066043841053300, 6259670407104361284155918561472899325601728], (22525 : ℚ) / 132, ⟨341, 18, (19 : ℚ) / 66⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 2464092, 6510066, 11612176, 18737206], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 267950138509788632676285827166, 1357301571102484701848356333316485494, 9670814413152336575210594325569958639314820], (67319 : ℚ) / 398, ⟨338, 18, (57 : ℚ) / 199⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 1372343, 3941238, 7180701, 11612176, 18737206], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397, 2220998769194419956567737867750045575, 15824682860473318023143829339855107223242250], (27961 : ℚ) / 168, ⟨332, 18, (73 : ℚ) / 84⟩⟩,
  ⟨3, 7, 147, (7114800 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 658616, 2278509, 4321248, 7180701, 11612176, 18737206], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354, 3538172252857855688257188949979142150, 25209583446779807514503118984269887193014500], (12946 : ℚ) / 79, ⟨327, 18, (59 : ℚ) / 79⟩⟩,
  ⟨3, 7, 165, (7986000 : ℚ) / 6697, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916, (1229881 : ℚ) / 6563844], [176167, 1188060, 2464092, 4321248, 7180701, 11612176, 18737206], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020, 5314628893408415824541955863087479500, 37866890304401765002336171783174184061885000], (9574 : ℚ) / 59, ⟨324, 18, (32 : ℚ) / 59⟩⟩,
  ⟨4, 6, 135, (6534000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 2464092, 4321248, 7180701], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812], (15985 : ℚ) / 98, ⟨326, 18, (11 : ℚ) / 49⟩⟩,
  ⟨4, 6, 625, (30250000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 2464092, 4321248, 7180701], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 351691803326859885236031550624339812], (16811 : ℚ) / 98, ⟨343, 18, (4 : ℚ) / 49⟩⟩,
  ⟨4, 6, 875, (42350000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 4321248, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004, 896730813986554732441543554424715712], (13123 : ℚ) / 78, ⟨336, 18, (19 : ℚ) / 39⟩⟩,
  ⟨4, 6, 1225, (59290000 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 2464092, 6510066, 11612176], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 267950138509788632676285827166, 1357301571102484701848356333316485494], (11747 : ℚ) / 70, ⟨335, 18, (22 : ℚ) / 35⟩⟩,
  ⟨4, 6, 1323, (64033200 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 1372343, 3941238, 7180701, 11612176], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397, 2220998769194419956567737867750045575], (22843 : ℚ) / 138, ⟨331, 18, (4 : ℚ) / 69⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 658616, 2278509, 4321248, 7180701, 11612176], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354, 3538172252857855688257188949979142150], (48319 : ℚ) / 294, ⟨328, 18, (103 : ℚ) / 147⟩⟩,
  ⟨4, 6, 1701, (82328400 : ℚ) / 5063, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156, (4255969 : ℚ) / 36650916], [176167, 1188060, 2464092, 4321248, 7180701, 11612176], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020, 5314628893408415824541955863087479500], (12969 : ℚ) / 80, ⟨324, 18, (9 : ℚ) / 40⟩⟩,
  ⟨5, 5, 3125, (3437500 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 658616, 1372343, 2464092, 4321248], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004], (21759 : ℚ) / 134, ⟨324, 18, (51 : ℚ) / 67⟩⟩,
  ⟨5, 5, 4375, (4812500 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 658616, 1372343, 2464092, 4321248], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 122992685428597667188805534004], (22007 : ℚ) / 134, ⟨328, 18, (31 : ℚ) / 67⟩⟩,
  ⟨5, 5, 8575, (9432500 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 2464092, 7180701], [176167, 84991592983, 60660794684977641, 66226361936529654584109, 312363854747093197578299766381], (26049 : ℚ) / 160, ⟨325, 18, (49 : ℚ) / 80⟩⟩,
  ⟨5, 5, 16807, (18487700 : ℚ) / 87, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 1372343, 3941238, 7180701], [176167, 84991592983, 60660794684977641, 155831212162265637076695, 501187250112980431248678570397], (7048 : ℚ) / 43, ⟨327, 18, (35 : ℚ) / 43⟩⟩,
  ⟨5, 5, 19683, (7217100 : ℚ) / 29, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 658616, 2278509, 4321248, 7180701], [176167, 84991592983, 137677286532010819, 279220760856555581041418, 798418642293560425875625824354], (46069 : ℚ) / 284, ⟨324, 18, (61 : ℚ) / 142⟩⟩,
  ⟨5, 5, 19683, (7217100 : ℚ) / 29, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804, (896809 : ℚ) / 12489156], [176167, 1188060, 2464092, 4321248, 7180701], [176167, 178262154131, 225836062071315765, 419412797692116500864340, 1199291182599115604746039606020], (20797 : ℚ) / 130, ⟨319, 18, (62 : ℚ) / 65⟩⟩,
  ⟨6, 4, 21875, (529375000 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516], [176167, 658616, 1372343, 2464092], [176167, 84991592983, 60660794684977641, 66226361936529654584109], (22587 : ℚ) / 148, ⟨305, 18, (17 : ℚ) / 74⟩⟩,
  ⟨6, 4, 60025, (1452605000 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516], [176167, 658616, 1372343, 2464092], [176167, 84991592983, 60660794684977641, 66226361936529654584109], (949 : ℚ) / 6, ⟨316, 18, (1 : ℚ) / 3⟩⟩,
  ⟨6, 4, 151263, (3660564600 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436, (2907025 : ℚ) / 67272804], [176167, 658616, 1372343, 4321248], [176167, 84991592983, 60660794684977641, 178882920750503990433105], (14674 : ℚ) / 93, ⟨315, 18, (53 : ℚ) / 93⟩⟩,
  ⟨6, 4, 177147, (4286957400 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 658616, 2278509, 4321248], [176167, 84991592983, 137677286532010819, 279220760856555581041418], (19057 : ℚ) / 122, ⟨312, 18, (25 : ℚ) / 61⟩⟩,
  ⟨6, 4, 321489, (7780033800 : ℚ) / 1469, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516, (2907025 : ℚ) / 67272804], [176167, 1188060, 2464092, 4321248], [176167, 178262154131, 225836062071315765, 419412797692116500864340], (16039 : ℚ) / 102, ⟨314, 18, (25 : ℚ) / 51⟩⟩,
  ⟨7, 3, 823543, (3623589200 : ℚ) / 207, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436], [176167, 658616, 1372343], [176167, 84991592983, 60660794684977641], (22369 : ℚ) / 150, ⟨298, 18, (19 : ℚ) / 75⟩⟩,
  ⟨7, 3, 1058841, (517655600 : ℚ) / 23, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (100489 : ℚ) / 7322436], [176167, 658616, 1372343], [176167, 84991592983, 60660794684977641], (8579 : ℚ) / 57, ⟨301, 18, (1 : ℚ) / 57⟩⟩,
  ⟨7, 3, 4782969, (2338340400 : ℚ) / 23, [(10609 : ℚ) / 6022116, (253009 : ℚ) / 38415204, (555025 : ℚ) / 22524516], [176167, 658616, 2464092], [176167, 84991592983, 153450281332574908], (6609 : ℚ) / 43, ⟨307, 18, (17 : ℚ) / 43⟩⟩,
  ⟨7, 3, 5845851, (2857971600 : ℚ) / 23, [(10609 : ℚ) / 6022116, (100489 : ℚ) / 7322436, (555025 : ℚ) / 22524516], [176167, 1188060, 2464092], [176167, 178262154131, 225836062071315765], (16489 : ℚ) / 108, ⟨305, 18, (19 : ℚ) / 54⟩⟩
]

theorem cells_11_P_baseLcm_i14_ok_p1_p1 :
    ((cells_11_P_baseLcm_i14.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i14_ok_p1_p2 :
    ((cells_11_P_baseLcm_i14.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i14_ok_p1 :
    (cells_11_P_baseLcm_i14.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i14.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i14_ok_p1_p1 cells_11_P_baseLcm_i14_ok_p1_p2

theorem cells_11_P_baseLcm_i14_ok_p2_p1 :
    ((cells_11_P_baseLcm_i14.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i14_ok_p2_p2 :
    ((cells_11_P_baseLcm_i14.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i14_ok_p2 :
    (cells_11_P_baseLcm_i14.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i14.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i14_ok_p2_p1 cells_11_P_baseLcm_i14_ok_p2_p2

theorem cells_11_P_baseLcm_i14_ok :
    cells_11_P_baseLcm_i14.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i14 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i14_ok_p1 cells_11_P_baseLcm_i14_ok_p2

theorem schurSqrt_11_P_baseLcm_i15_r2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((531 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 9, speedWeightSqrt (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (531 : ℚ) / 5) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i15_r3 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((386 : ℚ) / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 8, speedWeightSqrt (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (386 : ℚ) / 5) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i15_r4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((1403 : ℚ) / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 7, speedWeightSqrt (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (1403 : ℚ) / 25) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i15_r5 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((4079 : ℚ) / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 6, speedWeightSqrt (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (4079 : ℚ) / 100) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i15_r6 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((593 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 5, speedWeightSqrt (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (593 : ℚ) / 20) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

theorem schurSqrt_11_P_baseLcm_i15_r7 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (((17 : ℚ) / 5 : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (((77 : ℚ) / 10 : ℚ) : ℝ) →
      (((431 : ℚ) / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / ((11 : ℕ) : ℝ)) ≤
        totalWSqrt u * ∏ j : Fin 4, speedWeightSqrt (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hWlo hWhi
  exact direct_W_sqrt_neg_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega) (W_lo := (17 : ℚ) / 5) (W_hi := (77 : ℚ) / 10) (H_val := (431 : ℚ) / 20) (e_min_num := 373) (e_min_den := 160) sqrtGridOk_11_n115 (by decide +kernel) u hu0 hu hWlo hWhi

def cells_11_P_baseLcm_i15 : List CellRowHkz3 := [
  ⟨2, 8, 9, (2420 : ℚ) / 59, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 11442273, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 1716944532666980982126863062533969920635008, 11703257092464857143938836245316050121182182810624], (3686 : ℚ) / 21, ⟨351, 18, (1 : ℚ) / 21⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (616225 : ℚ) / 2056356], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 11442273, 29966844], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 1716944532666980982126863062533969920635008, 31805660898451308559058805809187965706667570781568], (42863 : ℚ) / 248, ⟨345, 18, (83 : ℚ) / 124⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 17225521, 29966844], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 4015113253010017881434443281366738746128512, 50790780162096713509576042634261560674283260011331], (12429 : ℚ) / 73, ⟨340, 18, (38 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 690385, 1491071, 2657480, 4355564, 10504537, 18258601, 29966844], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 883378218155863007505416190039944208, 6800621803408582813302954806600063345189834, 79623332625405915863774627493691545460875457601662], (13423 : ℚ) / 80, ⟨335, 18, (23 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 690385, 1491071, 2657480, 6542779, 11442273, 18258601, 29966844], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 328707320972977712267909376156, 1598943660511483214861118640651615923, 10898924443566917358987859101595547861190744, 127607255823921255199948088411242362076951500102792], (24779 : ℚ) / 150, ⟨330, 18, (29 : ℚ) / 75⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 690385, 1491071, 3981339, 7121652, 11442273, 18258601, 29966844], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524, 2433166495621918122596762621052613404, 16585260912769557912763745763234318218860512, 194184264985107787045210736986167863645746057600416], (11239 : ℚ) / 69, ⟨325, 18, (53 : ℚ) / 69⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 690385, 2311404, 4355564, 7121652, 11442273, 18258601, 29966844], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024, 3561718101294359356921784337431171904, 24277838821959577926647952389193545122048512, 284250836442336474542630402025108600320408636284416], (8361 : ℚ) / 52, ⟨321, 18, (15 : ℚ) / 26⟩⟩,
  ⟨2, 8, 15, (12100 : ℚ) / 177, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396, (616225 : ℚ) / 2056356], [176167, 1491071, 2657480, 4355564, 7121652, 11442273, 18258601, 29966844], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880, 5363220631537458274594368177804543480, 36557470960926459885949280452678088249941440, 428023753475970497474446461215105058005759115289920], (8561 : ℚ) / 54, ⟨317, 18, (2 : ℚ) / 27⟩⟩,
  ⟨3, 7, 27, (32670 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 1716944532666980982126863062533969920635008], (17529 : ℚ) / 104, ⟨337, 18, (5 : ℚ) / 52⟩⟩,
  ⟨3, 7, 45, (54450 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 1716944532666980982126863062533969920635008], (21077 : ℚ) / 123, ⟨342, 18, (88 : ℚ) / 123⟩⟩,
  ⟨3, 7, 125, (151250 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 4355564, 7121652, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248, 4425642447264178270187731221374111215412352], (31949 : ℚ) / 186, ⟨343, 18, (50 : ℚ) / 93⟩⟩,
  ⟨3, 7, 125, (151250 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 4355564, 10504537, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 883378218155863007505416190039944208, 6800621803408582813302954806600063345189834], (5421 : ℚ) / 32, ⟨338, 18, (13 : ℚ) / 16⟩⟩,
  ⟨3, 7, 147, (177870 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 2657480, 6542779, 11442273, 18258601], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 328707320972977712267909376156, 1598943660511483214861118640651615923, 10898924443566917358987859101595547861190744], (4528 : ℚ) / 27, ⟨335, 18, (11 : ℚ) / 27⟩⟩,
  ⟨3, 7, 147, (177870 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 1491071, 3981339, 7121652, 11442273, 18258601], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524, 2433166495621918122596762621052613404, 16585260912769557912763745763234318218860512], (29771 : ℚ) / 180, ⟨330, 18, (71 : ℚ) / 90⟩⟩,
  ⟨3, 7, 147, (177870 : ℚ) / 193, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 690385, 2311404, 4355564, 7121652, 11442273, 18258601], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024, 3561718101294359356921784337431171904, 24277838821959577926647952389193545122048512], (12574 : ℚ) / 77, ⟨326, 18, (46 : ℚ) / 77⟩⟩,
  ⟨3, 7, 165, (199650 : ℚ) / 193, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196, (1221025 : ℚ) / 6687396], [176167, 1491071, 2657480, 4355564, 7121652, 11442273, 18258601], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880, 5363220631537458274594368177804543480, 36557470960926459885949280452678088249941440], (6629 : ℚ) / 41, ⟨323, 18, (15 : ℚ) / 41⟩⟩,
  ⟨4, 6, 135, (1633500 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 2657480, 4355564, 7121652], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248], (23148 : ℚ) / 143, ⟨323, 18, (107 : ℚ) / 143⟩⟩,
  ⟨4, 6, 625, (7562500 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 2657480, 4355564, 7121652], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 397383740130638855416122604258501248], (24183 : ℚ) / 142, ⟨340, 18, (43 : ℚ) / 71⟩⟩,
  ⟨4, 6, 875, (10587500 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 4355564, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696, 1018095927402692738780232156280696464], (8015 : ℚ) / 48, ⟨333, 18, (23 : ℚ) / 24⟩⟩,
  ⟨4, 6, 1225, (14822500 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 2657480, 6542779, 11442273], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 328707320972977712267909376156, 1598943660511483214861118640651615923], (8151 : ℚ) / 49, ⟨332, 18, (34 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1323, (16008300 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 1491071, 3981339, 7121652, 11442273], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524, 2433166495621918122596762621052613404], (25327 : ℚ) / 154, ⟨328, 18, (71 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1701, (20582100 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 690385, 2311404, 4355564, 7121652, 11442273], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024, 3561718101294359356921784337431171904], (31767 : ℚ) / 194, ⟨327, 18, (48 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1701, (20582100 : ℚ) / 1403, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396, (117649 : ℚ) / 1028196], [176167, 1491071, 2657480, 4355564, 7121652, 11442273], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880, 5363220631537458274594368177804543480], (41989 : ℚ) / 260, ⟨322, 18, (129 : ℚ) / 130⟩⟩,
  ⟨5, 5, 3125, (151250000 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 690385, 1491071, 2657480, 4355564], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696], (15473 : ℚ) / 96, ⟨322, 18, (17 : ℚ) / 48⟩⟩,
  ⟨5, 5, 4375, (211750000 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 690385, 1491071, 2657480, 4355564], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 143662725166603107137633583696], (17770 : ℚ) / 109, ⟨326, 18, (6 : ℚ) / 109⟩⟩,
  ⟨5, 5, 8575, (415030000 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 2657480, 7121652], [176167, 90588242406, 72532737459090516, 84602837766920309677044, 377681619479628172691588867568], (12913 : ℚ) / 80, ⟨322, 18, (33 : ℚ) / 40⟩⟩,
  ⟨5, 5, 16807, (813458800 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 1491071, 3981339, 7121652], [176167, 90588242406, 72532737459090516, 180625955046774421098288, 563152031993067228668462848524], (1955 : ℚ) / 12, ⟨325, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 690385, 2311404, 4355564, 7121652], [176167, 90588242406, 146845262116731714, 298021350702779967024648, 824353281922751233427274537024], (4689 : ℚ) / 29, ⟨323, 18, (11 : ℚ) / 29⟩⟩,
  ⟨5, 5, 19683, (952657200 : ℚ) / 4079, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116, (3575881 : ℚ) / 50211396], [176167, 1491071, 2657480, 4355564, 7121652], [176167, 231642692968, 265627372547903711, 448759337845113025984635, 1241307819301312999819787057880], (11639 : ℚ) / 73, ⟨318, 18, (64 : ℚ) / 73⟩⟩,
  ⟨6, 4, 21875, (211750000 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124], [176167, 690385, 1491071, 2657480], [176167, 90588242406, 72532737459090516, 84602837766920309677044], (18751 : ℚ) / 124, ⟨302, 18, (27 : ℚ) / 62⟩⟩,
  ⟨6, 4, 60025, (581042000 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124], [176167, 690385, 1491071, 2657480], [176167, 90588242406, 72532737459090516, 84602837766920309677044], (31981 : ℚ) / 204, ⟨313, 18, (55 : ℚ) / 102⟩⟩,
  ⟨6, 4, 151263, (1464225840 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116, (182329 : ℚ) / 4186116], [176167, 690385, 1491071, 4355564], [176167, 90588242406, 72532737459090516, 207769518722402569448388], (19457 : ℚ) / 124, ⟨313, 18, (51 : ℚ) / 62⟩⟩,
  ⟨6, 4, 177147, (1714782960 : ℚ) / 593, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 690385, 2311404, 4355564], [176167, 90588242406, 146845262116731714, 298021350702779967024648], (23681 : ℚ) / 152, ⟨311, 18, (45 : ℚ) / 76⟩⟩,
  ⟨6, 4, 321489, (3112013520 : ℚ) / 593, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124, (182329 : ℚ) / 4186116], [176167, 1491071, 2657480, 4355564], [176167, 231642692968, 265627372547903711, 448759337845113025984635], (12389 : ℚ) / 79, ⟨313, 18, (51 : ℚ) / 79⟩⟩,
  ⟨7, 3, 823543, (7971896240 : ℚ) / 431, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116], [176167, 690385, 1491071], [176167, 90588242406, 72532737459090516], (8313 : ℚ) / 56, ⟨296, 18, (25 : ℚ) / 28⟩⟩,
  ⟨7, 3, 1058841, (10249580880 : ℚ) / 431, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (187489 : ℚ) / 12574116], [176167, 690385, 1491071], [176167, 90588242406, 72532737459090516], (5244 : ℚ) / 35, ⟨299, 18, (23 : ℚ) / 35⟩⟩,
  ⟨7, 3, 4782969, (46299139920 : ℚ) / 431, [(10609 : ℚ) / 6022116, (261121 : ℚ) / 37822500, (2307361 : ℚ) / 86825124], [176167, 690385, 2657480], [176167, 90588242406, 178195678695630570], (15471 : ℚ) / 101, ⟨306, 18, (36 : ℚ) / 101⟩⟩,
  ⟨7, 3, 5845851, (56587837680 : ℚ) / 431, [(10609 : ℚ) / 6022116, (187489 : ℚ) / 12574116, (2307361 : ℚ) / 86825124], [176167, 1273591, 2657480], [176167, 193329893808, 265627372547903711], (12319 : ℚ) / 81, ⟨304, 18, (14 : ℚ) / 81⟩⟩
]

theorem cells_11_P_baseLcm_i15_ok_p1_p1 :
    ((cells_11_P_baseLcm_i15.take 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i15_ok_p1_p2 :
    ((cells_11_P_baseLcm_i15.take 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i15_ok_p1 :
    (cells_11_P_baseLcm_i15.take 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i15.take 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i15_ok_p1_p1 cells_11_P_baseLcm_i15_ok_p1_p2

theorem cells_11_P_baseLcm_i15_ok_p2_p1 :
    ((cells_11_P_baseLcm_i15.drop 19).take 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i15_ok_p2_p2 :
    ((cells_11_P_baseLcm_i15.drop 19).drop 9).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  decide +kernel

theorem cells_11_P_baseLcm_i15_ok_p2 :
    (cells_11_P_baseLcm_i15.drop 19).all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 9 (cells_11_P_baseLcm_i15.drop 19) (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i15_ok_p2_p1 cells_11_P_baseLcm_i15_ok_p2_p2

theorem cells_11_P_baseLcm_i15_ok :
    cells_11_P_baseLcm_i15.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true :=
  LinearMetricW.list_all_of_split 19 cells_11_P_baseLcm_i15 (checkCellRowHkz3 11 B_scen_11_P_baseLcm) cells_11_P_baseLcm_i15_ok_p1 cells_11_P_baseLcm_i15_ok_p2

def tables_11_P_baseLcm : List WIntervalCellsLinHkz3 := [
  ⟨(7 : ℚ) / 10, (11 : ℚ) / 10, cells_11_P_baseLcm_i0⟩,
  ⟨(11 : ℚ) / 10, (5 : ℚ) / 4, cells_11_P_baseLcm_i1⟩,
  ⟨(5 : ℚ) / 4, (27 : ℚ) / 20, cells_11_P_baseLcm_i2⟩,
  ⟨(27 : ℚ) / 20, (7 : ℚ) / 5, cells_11_P_baseLcm_i3⟩,
  ⟨(7 : ℚ) / 5, (29 : ℚ) / 20, cells_11_P_baseLcm_i4⟩,
  ⟨(29 : ℚ) / 20, (3 : ℚ) / 2, cells_11_P_baseLcm_i5⟩,
  ⟨(3 : ℚ) / 2, (31 : ℚ) / 20, cells_11_P_baseLcm_i6⟩,
  ⟨(31 : ℚ) / 20, (8 : ℚ) / 5, cells_11_P_baseLcm_i7⟩,
  ⟨(8 : ℚ) / 5, (33 : ℚ) / 20, cells_11_P_baseLcm_i8⟩,
  ⟨(33 : ℚ) / 20, (17 : ℚ) / 10, cells_11_P_baseLcm_i9⟩,
  ⟨(17 : ℚ) / 10, (7 : ℚ) / 4, cells_11_P_baseLcm_i10⟩,
  ⟨(7 : ℚ) / 4, (9 : ℚ) / 5, cells_11_P_baseLcm_i11⟩,
  ⟨(9 : ℚ) / 5, (39 : ℚ) / 20, cells_11_P_baseLcm_i12⟩,
  ⟨(39 : ℚ) / 20, (23 : ℚ) / 10, cells_11_P_baseLcm_i13⟩,
  ⟨(23 : ℚ) / 10, (17 : ℚ) / 5, cells_11_P_baseLcm_i14⟩,
  ⟨(17 : ℚ) / 5, (77 : ℚ) / 10, cells_11_P_baseLcm_i15⟩
]

theorem tables_11_P_baseLcm_cover :
    checkWCoverLin 11 (tables_11_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_P_baseLcm_all_ok :
    ∀ t ∈ tables_11_P_baseLcm, t.rows.all (checkCellRowHkz3 11 B_scen_11_P_baseLcm) = true := by
  intro t ht
  simp only [tables_11_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_11_P_baseLcm_i0_ok
  · exact cells_11_P_baseLcm_i1_ok
  · exact cells_11_P_baseLcm_i2_ok
  · exact cells_11_P_baseLcm_i3_ok
  · exact cells_11_P_baseLcm_i4_ok
  · exact cells_11_P_baseLcm_i5_ok
  · exact cells_11_P_baseLcm_i6_ok
  · exact cells_11_P_baseLcm_i7_ok
  · exact cells_11_P_baseLcm_i8_ok
  · exact cells_11_P_baseLcm_i9_ok
  · exact cells_11_P_baseLcm_i10_ok
  · exact cells_11_P_baseLcm_i11_ok
  · exact cells_11_P_baseLcm_i12_ok
  · exact cells_11_P_baseLcm_i13_ok
  · exact cells_11_P_baseLcm_i14_ok
  · exact cells_11_P_baseLcm_i15_ok

/-- End-to-end `LonelyRunnerPosInt 11` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `P/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 176.8222`, `B_target = 176.8471`, `38` primes in `[13..199]`). -/
theorem lonelyRunnerPosInt_WSqrtHkz_11_P_baseLcm_p_gt_12
    (hD : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_P_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) tables_11_P_baseLcm B_target_11_P_baseLcm B_scen_11_P_baseLcm 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 177 1 15 100 modulus_11_P_baseLcm_p_gt_12 primes_11_P_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `P/baseLcm/B47`
(`D = 27720`, `B_scen = 176.8222`, `B_target = 176.8471`, `35` primes in `[47..239]`). -/
theorem lonelyRunnerPosInt_WSqrtHkz_11_P_baseLcm_B47
    (hD : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_11_P_baseLcm_B47.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_P_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes_11_P_baseLcm_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) tables_11_P_baseLcm B_target_11_P_baseLcm B_scen_11_P_baseLcm 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 177 1 15 100 modulus_11_P_baseLcm_B47 primes_11_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `P/baseLcm/B137`
(`D = 27720`, `B_scen = 176.8222`, `B_target = 176.8471`, `31` primes in `[137..311]`). -/
theorem lonelyRunnerPosInt_WSqrtHkz_11_P_baseLcm_B137
    (hD : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_11_P_baseLcm_B137.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_P_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes_11_P_baseLcm_B137.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) tables_11_P_baseLcm B_target_11_P_baseLcm B_scen_11_P_baseLcm 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 177 1 15 100 modulus_11_P_baseLcm_B137 primes_11_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂

end Track_11_P_baseLcm

end LonelyRunner.StagedCellsWSqrt12
