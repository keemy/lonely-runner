module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 13..13)

Generated deterministically by `tools/wbounds` (`lr-wbounds schur-w`).

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932`).

All theorems are verified purely in the Lean kernel (`by decide +kernel`), with
zero `sorry`, zero `native_decide`, zero warnings, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.SchurShapeWCertsLow

open scoped BigOperators
open LonelyRunner.SchurShapeW

/-! ## §1  Pre-Verified 1D Exponential Grids (`checkBotGridOk`) -/

section Grids

def botGrid_13_c1 : List GridPt := [
    ⟨133, 4096, 1, 2, 1, 1⟩,
    ⟨199, 4096, 1, 2, 1, 1⟩,
    ⟨15, 256, 1, 2, 1, 1⟩,
    ⟨67, 1024, 1, 2, 1, 1⟩,
    ⟨289, 4096, 1, 2, 1, 1⟩,
    ⟨305, 4096, 1, 2, 1, 1⟩,
    ⟨159, 2048, 1, 2, 1, 1⟩,
    ⟨41, 512, 1, 2, 1, 1⟩,
    ⟨169, 2048, 1, 2, 1, 1⟩,
    ⟨345, 4096, 1, 2, 1, 1⟩,
    ⟨11, 128, 1, 2, 1, 1⟩,
    ⟨179, 2048, 1, 2, 1, 1⟩,
    ⟨91, 1024, 1, 2, 1, 1⟩,
    ⟨369, 4096, 1, 2, 1, 1⟩,
    ⟨373, 4096, 1, 2, 1, 1⟩,
    ⟨377, 4096, 1, 2, 1, 1⟩,
    ⟨381, 4096, 1, 2, 1, 1⟩,
    ⟨385, 4096, 1, 2, 1, 1⟩,
    ⟨97, 1024, 1, 2, 1, 1⟩,
    ⟨391, 4096, 1, 2, 1, 1⟩,
    ⟨197, 2048, 1, 2, 1, 1⟩,
    ⟨397, 4096, 1, 2, 1, 1⟩,
    ⟨25, 256, 1, 2, 1, 1⟩,
    ⟨403, 4096, 1, 2, 1, 1⟩,
    ⟨203, 2048, 1, 2, 1, 1⟩,
    ⟨409, 4096, 1, 2, 1, 1⟩,
    ⟨411, 4096, 1, 2, 1, 1⟩,
    ⟨207, 2048, 1, 2, 1, 1⟩,
    ⟨13, 128, 1, 2, 1, 1⟩,
    ⟨419, 4096, 1, 2, 1, 1⟩,
    ⟨211, 2048, 1, 2, 1, 1⟩,
    ⟨53, 512, 1, 2, 1, 1⟩,
    ⟨427, 4096, 1, 2, 1, 1⟩,
    ⟨215, 2048, 1, 2, 1, 1⟩,
    ⟨27, 256, 1, 2, 1, 1⟩,
    ⟨435, 4096, 1, 2, 1, 1⟩,
    ⟨219, 2048, 1, 2, 1, 1⟩,
    ⟨441, 4096, 1, 2, 1, 1⟩,
    ⟨111, 1024, 1, 2, 1, 1⟩,
    ⟨7, 64, 1, 2, 1, 1⟩,
    ⟨451, 4096, 1, 2, 1, 1⟩,
    ⟨455, 4096, 1, 2, 1, 1⟩,
    ⟨459, 4096, 1, 2, 1, 1⟩,
    ⟨463, 4096, 1, 2, 1, 1⟩,
    ⟨117, 1024, 1, 2, 1, 1⟩,
    ⟨473, 4096, 1, 2, 1, 1⟩,
    ⟨239, 2048, 1, 2, 1, 1⟩,
    ⟨121, 1024, 1, 2, 1, 1⟩,
    ⟨491, 4096, 1, 2, 1, 1⟩,
    ⟨499, 4096, 1, 2, 1, 1⟩,
    ⟨507, 4096, 1, 2, 1, 1⟩,
    ⟨259, 2048, 1, 2, 1, 1⟩,
    ⟨265, 2048, 1, 2, 1, 1⟩,
    ⟨17, 128, 1, 2, 1, 1⟩,
    ⟨561, 4096, 1, 2, 1, 1⟩,
    ⟨73, 512, 1, 2, 1, 1⟩,
    ⟨153, 1024, 1, 2, 1, 1⟩,
    ⟨651, 4096, 1, 2, 1, 1⟩,
    ⟨705, 4096, 1, 2, 1, 1⟩,
    ⟨197, 1024, 1, 2, 1, 1⟩,
    ⟨463, 2048, 1, 2, 1, 1⟩,
    ⟨595, 2048, 1, 2, 1, 1⟩,
    ⟨1831, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_13_c1 : checkBotGridOk 13 1 1 21169 12500 botGrid_13_c1 = true := by
  decide +kernel

def botGrid_13_copt : List GridPt := [
    ⟨17, 512, 1, 800, 25011, 25000⟩,
    ⟨51, 1024, 1, 400, 50043, 50000⟩,
    ⟨247, 4096, 7, 2000, 50059, 50000⟩,
    ⟨69, 1024, 17, 4000, 6259, 6250⟩,
    ⟨299, 4096, 19, 4000, 626, 625⟩,
    ⟨79, 1024, 21, 4000, 50089, 50000⟩,
    ⟨165, 2048, 23, 4000, 50097, 50000⟩,
    ⟨171, 2048, 1, 160, 25053, 25000⟩,
    ⟨11, 128, 13, 2000, 5011, 5000⟩,
    ⟨361, 4096, 27, 4000, 25057, 25000⟩,
    ⟨23, 256, 7, 1000, 25059, 25000⟩,
    ⟨375, 4096, 29, 4000, 50123, 50000⟩,
    ⟨381, 4096, 3, 400, 50127, 50000⟩,
    ⟨387, 4096, 31, 4000, 50131, 50000⟩,
    ⟨49, 512, 31, 4000, 50131, 50000⟩,
    ⟨397, 4096, 1, 125, 10027, 10000⟩,
    ⟨401, 4096, 33, 4000, 50139, 50000⟩,
    ⟨203, 2048, 17, 2000, 3134, 3125⟩,
    ⟨205, 2048, 17, 2000, 3134, 3125⟩,
    ⟨207, 2048, 7, 800, 12537, 12500⟩,
    ⟨417, 4096, 7, 800, 12537, 12500⟩,
    ⟨421, 4096, 9, 1000, 6269, 6250⟩,
    ⟨425, 4096, 9, 1000, 6269, 6250⟩,
    ⟨107, 1024, 37, 4000, 12539, 12500⟩,
    ⟨431, 4096, 37, 4000, 12539, 12500⟩,
    ⟨435, 4096, 19, 2000, 50161, 50000⟩,
    ⟨219, 2048, 39, 4000, 10033, 10000⟩,
    ⟨221, 2048, 39, 4000, 10033, 10000⟩,
    ⟨445, 4096, 1, 100, 50169, 50000⟩,
    ⟨7, 64, 1, 100, 50169, 50000⟩,
    ⟨113, 1024, 41, 4000, 50173, 50000⟩,
    ⟨455, 4096, 41, 4000, 50173, 50000⟩,
    ⟨459, 4096, 21, 2000, 50177, 50000⟩,
    ⟨231, 2048, 21, 2000, 50177, 50000⟩,
    ⟨233, 2048, 43, 4000, 25091, 25000⟩,
    ⟨235, 2048, 11, 1000, 25093, 25000⟩,
    ⟨237, 2048, 11, 1000, 25093, 25000⟩,
    ⟨479, 4096, 9, 800, 5019, 5000⟩,
    ⟨483, 4096, 23, 2000, 25097, 25000⟩,
    ⟨61, 512, 47, 4000, 50199, 50000⟩,
    ⟨247, 2048, 3, 250, 50203, 50000⟩,
    ⟨499, 4096, 49, 4000, 50207, 50000⟩,
    ⟨253, 2048, 1, 80, 50211, 50000⟩,
    ⟨513, 4096, 51, 4000, 10043, 10000⟩,
    ⟨65, 512, 53, 4000, 3139, 3125⟩,
    ⟨529, 4096, 27, 2000, 12557, 12500⟩,
    ⟨269, 2048, 7, 500, 50237, 50000⟩,
    ⟨549, 4096, 29, 2000, 10049, 10000⟩,
    ⟨281, 2048, 3, 200, 50253, 50000⟩,
    ⟨577, 4096, 63, 4000, 25133, 25000⟩,
    ⟨595, 4096, 67, 4000, 50283, 50000⟩,
    ⟨77, 512, 71, 4000, 503, 500⟩,
    ⟨643, 4096, 77, 4000, 2013, 2000⟩,
    ⟨339, 2048, 17, 800, 50359, 50000⟩,
    ⟨181, 1024, 19, 800, 25201, 25000⟩,
    ⟨787, 4096, 11, 400, 10093, 10000⟩,
    ⟨439, 2048, 133, 4000, 50563, 50000⟩,
    ⟨1017, 4096, 43, 1000, 50729, 50000⟩,
    ⟨1245, 4096, 61, 1000, 51037, 50000⟩,
    ⟨1639, 4096, 391, 4000, 6459, 6250⟩,
    ⟨1155, 2048, 703, 4000, 26523, 25000⟩,
    ⟨805, 1024, 253, 800, 27807, 25000⟩,
    ⟨977, 1024, 1823, 4000, 58287, 50000⟩,
    ⟨1, 1, 1, 2, 59161, 50000⟩
  ]

theorem botGridOk_13_copt : checkBotGridOk 13 7 5 84389 50000 botGrid_13_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_13_r3_w5_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6133 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (6133 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 21411) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w21_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2581 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (2581 / 10 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 11263) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w11_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5421 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (5421 / 20 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 2957) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w23_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28417 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (28417 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 24801) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w3_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7437 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (7437 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 25963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w25_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31093 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (31093 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 27137) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w13_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32453 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (32453 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7081) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w27_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16913 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (16913 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 14761) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w7_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((35703 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (35703 / 100 : ℚ))
    (R_lo_num := 3807) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w29_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7553 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (7553 / 20 : ℚ))
    (R_lo_num := 972) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w15_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9974 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (9974 / 25 : ℚ))
    (R_lo_num := 7941) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w31_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42103 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (42103 / 100 : ℚ))
    (R_lo_num := 811) (R_lo_den := 500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w2_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((22193 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (22193 / 50 : ℚ))
    (R_lo_num := 3313) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w33_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23373 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (23373 / 50 : ℚ))
    (R_lo_num := 16917) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w17_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12296 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (12296 / 25 : ℚ))
    (R_lo_num := 4319) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w35_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51707 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (51707 / 100 : ℚ))
    (R_lo_num := 17643) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w9_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27157 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (27157 / 50 : ℚ))
    (R_lo_num := 9009) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w37_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5701 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (5701 / 10 : ℚ))
    (R_lo_num := 18401) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w19_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11959 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (11959 / 20 : ℚ))
    (R_lo_num := 2349) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w39_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2507 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (2507 / 4 : ℚ))
    (R_lo_num := 2399) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13129 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (13129 / 20 : ℚ))
    (R_lo_num := 19599) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w41_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34359 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (34359 / 50 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17972 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (17972 / 25 : ℚ))
    (R_lo_num := 20441) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w43_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37583 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (37583 / 50 : ℚ))
    (R_lo_num := 5219) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1571 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1571 / 2 : ℚ))
    (R_lo_num := 533) (R_lo_den := 250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w45_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41021 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (41021 / 50 : ℚ))
    (R_lo_num := 21773) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17129 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (17129 / 20 : ℚ))
    (R_lo_num := 4447) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w47_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((89369 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (89369 / 100 : ℚ))
    (R_lo_num := 5677) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((93211 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (93211 / 100 : ℚ))
    (R_lo_num := 23191) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w49_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24293 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (24293 / 25 : ℚ))
    (R_lo_num := 23683) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w25_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20253 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (20253 / 20 : ℚ))
    (R_lo_num := 24187) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w51_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21097 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (21097 / 20 : ℚ))
    (R_lo_num := 24701) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5492 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5492 / 5 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w53_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11433 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (11433 / 10 : ℚ))
    (R_lo_num := 12881) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w27_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5948 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5948 / 5 : ℚ))
    (R_lo_num := 26309) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w55_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24747 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (24747 / 20 : ℚ))
    (R_lo_num := 6717) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25733 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (25733 / 20 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w57_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2675 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (2675 / 2 : ℚ))
    (R_lo_num := 28023) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w29_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27797 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (27797 / 20 : ℚ))
    (R_lo_num := 14309) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w59_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28877 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (28877 / 20 : ℚ))
    (R_lo_num := 14613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7498 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7498 / 5 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w61_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31139 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (31139 / 20 : ℚ))
    (R_lo_num := 15241) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w31_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16161 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (16161 / 10 : ℚ))
    (R_lo_num := 3113) (R_lo_den := 1000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w63_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33541 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (33541 / 20 : ℚ))
    (R_lo_num := 31791) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((17399 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (17399 / 10 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w65_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36093 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (36093 / 20 : ℚ))
    (R_lo_num := 33157) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w33_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9357 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (9357 / 5 : ℚ))
    (R_lo_num := 16931) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w67_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38801 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (38801 / 20 : ℚ))
    (R_lo_num := 34581) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w17_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20109 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (20109 / 10 : ℚ))
    (R_lo_num := 8829) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w69_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41677 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (41677 / 20 : ℚ))
    (R_lo_num := 36067) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w35_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43179 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (43179 / 20 : ℚ))
    (R_lo_num := 36833) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w71_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44727 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (44727 / 20 : ℚ))
    (R_lo_num := 2351) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2316 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (2316 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((60897 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (60897 / 20 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((79261 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (79261 / 20 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((102309 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (102309 / 20 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w13_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19163 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (19163 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7081) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w27_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9987 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (9987 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 14761) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w7_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20791 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (20791 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 3073) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w29_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5404 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (5404 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 639) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w15_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22449 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (22449 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1659) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w31_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11643 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (11643 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 17209) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w2_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((24129 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (24129 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 2229) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w33_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24979 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (24979 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 923) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w17_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12917 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (12917 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 38183) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w35_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26693 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (26693 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 39453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w9_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6889 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (6889 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 40729) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w37_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28547 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (28547 / 100 : ℚ))
    (R_lo_num := 18401) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w19_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14971 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (14971 / 50 : ℚ))
    (R_lo_num := 2349) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w39_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7846 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (7846 / 25 : ℚ))
    (R_lo_num := 2399) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32871 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (32871 / 100 : ℚ))
    (R_lo_num := 19599) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w41_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3441 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (3441 / 10 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17999 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (17999 / 50 : ℚ))
    (R_lo_num := 20441) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w43_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37639 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (37639 / 100 : ℚ))
    (R_lo_num := 5219) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19667 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (19667 / 50 : ℚ))
    (R_lo_num := 533) (R_lo_den := 250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w45_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20541 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (20541 / 50 : ℚ))
    (R_lo_num := 21773) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21443 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (21443 / 50 : ℚ))
    (R_lo_num := 4447) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w47_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44751 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (44751 / 100 : ℚ))
    (R_lo_num := 5677) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((1867 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (1867 / 4 : ℚ))
    (R_lo_num := 23191) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w49_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48659 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (48659 / 100 : ℚ))
    (R_lo_num := 23683) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w25_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12677 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (12677 / 25 : ℚ))
    (R_lo_num := 24187) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w51_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26411 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (26411 / 50 : ℚ))
    (R_lo_num := 24701) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27501 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (27501 / 50 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w53_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57251 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (57251 / 100 : ℚ))
    (R_lo_num := 12881) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w27_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5957 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5957 / 10 : ℚ))
    (R_lo_num := 26309) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w55_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30981 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (30981 / 50 : ℚ))
    (R_lo_num := 6717) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((64429 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (64429 / 100 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w57_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16744 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (16744 / 25 : ℚ))
    (R_lo_num := 28023) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w29_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34799 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (34799 / 50 : ℚ))
    (R_lo_num := 14309) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w59_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36151 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (36151 / 50 : ℚ))
    (R_lo_num := 14613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18773 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (18773 / 25 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w61_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15593 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15593 / 20 : ℚ))
    (R_lo_num := 15241) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w31_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20232 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (20232 / 25 : ℚ))
    (R_lo_num := 3113) (R_lo_den := 1000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w63_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((83979 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (83979 / 100 : ℚ))
    (R_lo_num := 31791) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((43563 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (43563 / 50 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w65_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22592 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (22592 / 25 : ℚ))
    (R_lo_num := 33157) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w33_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9371 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (9371 / 10 : ℚ))
    (R_lo_num := 16931) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w67_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1943 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1943 / 2 : ℚ))
    (R_lo_num := 34581) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w17_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20139 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (20139 / 20 : ℚ))
    (R_lo_num := 8829) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w69_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20869 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (20869 / 20 : ℚ))
    (R_lo_num := 36067) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w35_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21621 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (21621 / 20 : ℚ))
    (R_lo_num := 36833) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w71_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22397 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (22397 / 20 : ℚ))
    (R_lo_num := 2351) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11597 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (11597 / 10 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15247 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15247 / 10 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39689 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (39689 / 20 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((51231 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (51231 / 20 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w33_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((295 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (295 / 2 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 923) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w17_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7627 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (7627 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 38183) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w35_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7881 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (7881 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 39453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w9_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16271 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (16271 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 40729) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w37_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4196 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (4196 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 10503) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w19_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8649 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (8649 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 433) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w39_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3563 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (3563 / 20 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 22297) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8457 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (8457 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w41_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17337 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (17337 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9013 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (9013 / 50 : ℚ))
    (R_lo_num := 20441) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w43_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4712 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (4712 / 25 : ℚ))
    (R_lo_num := 5219) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4924 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4924 / 25 : ℚ))
    (R_lo_num := 533) (R_lo_den := 250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w45_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5143 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (5143 / 25 : ℚ))
    (R_lo_num := 21773) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((859 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (859 / 4 : ℚ))
    (R_lo_num := 4447) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w47_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22409 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (22409 / 100 : ℚ))
    (R_lo_num := 5677) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5843 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5843 / 25 : ℚ))
    (R_lo_num := 23191) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w49_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4873 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (4873 / 20 : ℚ))
    (R_lo_num := 23683) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w25_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6348 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (6348 / 25 : ℚ))
    (R_lo_num := 24187) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w51_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((529 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (529 / 2 : ℚ))
    (R_lo_num := 24701) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13771 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13771 / 50 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w53_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7167 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (7167 / 25 : ℚ))
    (R_lo_num := 12881) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w27_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29829 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (29829 / 100 : ℚ))
    (R_lo_num := 26309) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w55_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31027 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (31027 / 100 : ℚ))
    (R_lo_num := 6717) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32263 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (32263 / 100 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w57_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16769 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (16769 / 50 : ℚ))
    (R_lo_num := 28023) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w29_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34851 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (34851 / 100 : ℚ))
    (R_lo_num := 14309) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w59_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7241 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (7241 / 20 : ℚ))
    (R_lo_num := 14613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18801 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (18801 / 50 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w61_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39041 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (39041 / 100 : ℚ))
    (R_lo_num := 15241) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w31_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10131 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (10131 / 25 : ℚ))
    (R_lo_num := 3113) (R_lo_den := 1000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w63_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10513 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (10513 / 25 : ℚ))
    (R_lo_num := 31791) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10907 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10907 / 25 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w65_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11313 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (11313 / 25 : ℚ))
    (R_lo_num := 33157) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w33_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1877 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (1877 / 4 : ℚ))
    (R_lo_num := 16931) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w67_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48647 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (48647 / 100 : ℚ))
    (R_lo_num := 34581) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w17_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((50423 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (50423 / 100 : ℚ))
    (R_lo_num := 8829) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w69_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13063 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (13063 / 25 : ℚ))
    (R_lo_num := 36067) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w35_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10827 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (10827 / 20 : ℚ))
    (R_lo_num := 36833) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w71_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14019 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (14019 / 25 : ℚ))
    (R_lo_num := 2351) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29037 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (29037 / 50 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1527 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1527 / 2 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((99373 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (99373 / 100 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((25653 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (25653 / 20 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9987 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (9987 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w41_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10237 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (10237 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10487 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (10487 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w43_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2684 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2684 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5493 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5493 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w45_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2809 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2809 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5743 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5743 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w47_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2347 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (2347 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((2397 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (2397 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w49_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2447 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2447 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w25_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2543 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (2543 / 20 : ℚ))
    (R_lo_num := 24187) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w51_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2649 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2649 / 20 : ℚ))
    (R_lo_num := 24701) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13791 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13791 / 100 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w53_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2871 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2871 / 20 : ℚ))
    (R_lo_num := 12881) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w27_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14937 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (14937 / 100 : ℚ))
    (R_lo_num := 26309) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w55_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15537 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (15537 / 100 : ℚ))
    (R_lo_num := 6717) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3231 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3231 / 20 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w57_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8397 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (8397 / 50 : ℚ))
    (R_lo_num := 28023) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w29_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17451 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (17451 / 100 : ℚ))
    (R_lo_num := 14309) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w59_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18129 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (18129 / 100 : ℚ))
    (R_lo_num := 14613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18829 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (18829 / 100 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w61_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19549 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (19549 / 100 : ℚ))
    (R_lo_num := 15241) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w31_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5073 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5073 / 25 : ℚ))
    (R_lo_num := 3113) (R_lo_den := 1000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w63_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21057 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (21057 / 100 : ℚ))
    (R_lo_num := 31791) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((21847 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (21847 / 100 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w65_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22659 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (22659 / 100 : ℚ))
    (R_lo_num := 33157) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w33_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23497 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (23497 / 100 : ℚ))
    (R_lo_num := 16931) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w67_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1218 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1218 / 5 : ℚ))
    (R_lo_num := 34581) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w17_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25249 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (25249 / 100 : ℚ))
    (R_lo_num := 8829) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w69_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5233 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (5233 / 20 : ℚ))
    (R_lo_num := 36067) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w35_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6777 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (6777 / 25 : ℚ))
    (R_lo_num := 36833) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w71_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1404 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (1404 / 5 : ℚ))
    (R_lo_num := 2351) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1454 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1454 / 5 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((9558 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (9558 / 25 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((49761 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (49761 / 100 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((64231 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (64231 / 100 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5897 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (5897 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w41_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1209 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1209 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1548 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1548 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w43_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((317 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (317 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6487 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6487 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w45_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3317 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (3317 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3391 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3391 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w47_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6929 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (6929 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7077 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7077 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w49_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1806 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1806 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w25_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1843 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (1843 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w51_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7519 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (7519 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3833 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3833 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w53_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3907 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (3907 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w27_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7961 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (7961 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w55_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8109 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (8109 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2064 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2064 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w57_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8409 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (8409 / 100 : ℚ))
    (R_lo_num := 28023) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w29_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4369 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (4369 / 50 : ℚ))
    (R_lo_num := 14309) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w59_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4539 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (4539 / 50 : ℚ))
    (R_lo_num := 14613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2357 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (2357 / 25 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w61_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9789 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (9789 / 100 : ℚ))
    (R_lo_num := 15241) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w31_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10161 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (10161 / 100 : ℚ))
    (R_lo_num := 3113) (R_lo_den := 1000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w63_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2636 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2636 / 25 : ℚ))
    (R_lo_num := 31791) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10939 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10939 / 100 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w65_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5673 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (5673 / 50 : ℚ))
    (R_lo_num := 33157) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w33_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5883 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (5883 / 50 : ℚ))
    (R_lo_num := 16931) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w67_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6099 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (6099 / 50 : ℚ))
    (R_lo_num := 34581) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w17_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12643 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (12643 / 100 : ℚ))
    (R_lo_num := 8829) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w69_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6551 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (6551 / 50 : ℚ))
    (R_lo_num := 36067) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w35_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6787 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (6787 / 50 : ℚ))
    (R_lo_num := 36833) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w71_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14061 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (14061 / 100 : ℚ))
    (R_lo_num := 2351) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7281 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7281 / 50 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((4786 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (4786 / 25 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24917 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (24917 / 100 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((32163 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (32163 / 100 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1741 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1741 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w41_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3569 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (3569 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((914 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (914 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w43_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3743 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (3743 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((383 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (383 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w45_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3917 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (3917 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1001 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1001 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w47_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4091 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (4091 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((4179 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (4179 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w49_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2133 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2133 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w25_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4353 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (4353 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w51_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((222 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (222 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4527 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (4527 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w53_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2307 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2307 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w27_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4701 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (4701 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w55_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1197 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (1197 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((195 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (195 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w57_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2481 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (2481 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w29_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5049 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (5049 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w59_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1284 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (1284 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5223 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5223 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w61_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((531 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (531 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w31_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5397 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5397 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w63_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1371 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (1371 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1393 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1393 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w65_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5681 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (5681 / 100 : ℚ))
    (R_lo_num := 33157) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w33_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1473 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (1473 / 25 : ℚ))
    (R_lo_num := 16931) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w67_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1527 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1527 / 25 : ℚ))
    (R_lo_num := 34581) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w17_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6331 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (6331 / 100 : ℚ))
    (R_lo_num := 8829) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w69_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6561 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (6561 / 100 : ℚ))
    (R_lo_num := 36067) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w35_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6797 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (6797 / 100 : ℚ))
    (R_lo_num := 36833) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w71_16 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7041 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (7041 / 100 : ℚ))
    (R_lo_num := 2351) (R_lo_den := 625)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7291 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7291 / 100 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((4793 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (4793 / 50 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12477 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (12477 / 100 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((3221 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (3221 / 20 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low13 : List SchurWEntry := [
    ⟨13, 3, (5 / 4 : ℚ), (6133 / 25 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (21 / 16 : ℚ), (2581 / 10 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (11 / 8 : ℚ), (5421 / 20 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (23 / 16 : ℚ), (28417 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (3 / 2 : ℚ), (7437 / 25 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (25 / 16 : ℚ), (31093 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (13 / 8 : ℚ), (32453 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (27 / 16 : ℚ), (16913 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (7 / 4 : ℚ), (35703 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (29 / 16 : ℚ), (7553 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (15 / 8 : ℚ), (9974 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (31 / 16 : ℚ), (42103 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (2 : ℚ), (22193 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (33 / 16 : ℚ), (23373 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (17 / 8 : ℚ), (12296 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (35 / 16 : ℚ), (51707 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (9 / 4 : ℚ), (27157 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (37 / 16 : ℚ), (5701 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (19 / 8 : ℚ), (11959 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (39 / 16 : ℚ), (2507 / 4 : ℚ), .directW⟩,
    ⟨13, 3, (5 / 2 : ℚ), (13129 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (41 / 16 : ℚ), (34359 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (21 / 8 : ℚ), (17972 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (43 / 16 : ℚ), (37583 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (11 / 4 : ℚ), (1571 / 2 : ℚ), .directW⟩,
    ⟨13, 3, (45 / 16 : ℚ), (41021 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (23 / 8 : ℚ), (17129 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (47 / 16 : ℚ), (89369 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (3 : ℚ), (93211 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (49 / 16 : ℚ), (24293 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (25 / 8 : ℚ), (20253 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (51 / 16 : ℚ), (21097 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (13 / 4 : ℚ), (5492 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (53 / 16 : ℚ), (11433 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (27 / 8 : ℚ), (5948 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (55 / 16 : ℚ), (24747 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (7 / 2 : ℚ), (25733 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (57 / 16 : ℚ), (2675 / 2 : ℚ), .directW⟩,
    ⟨13, 3, (29 / 8 : ℚ), (27797 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (59 / 16 : ℚ), (28877 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (15 / 4 : ℚ), (7498 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (61 / 16 : ℚ), (31139 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (31 / 8 : ℚ), (16161 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (63 / 16 : ℚ), (33541 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (4 : ℚ), (17399 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (65 / 16 : ℚ), (36093 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (33 / 8 : ℚ), (9357 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (67 / 16 : ℚ), (38801 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (17 / 4 : ℚ), (20109 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (69 / 16 : ℚ), (41677 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (35 / 8 : ℚ), (43179 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (71 / 16 : ℚ), (44727 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (9 / 2 : ℚ), (2316 : ℚ), .directW⟩,
    ⟨13, 3, (5 : ℚ), (60897 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (11 / 2 : ℚ), (79261 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (6 : ℚ), (102309 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (13 / 8 : ℚ), (19163 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (27 / 16 : ℚ), (9987 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (7 / 4 : ℚ), (20791 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (29 / 16 : ℚ), (5404 / 25 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (15 / 8 : ℚ), (22449 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (31 / 16 : ℚ), (11643 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (2 : ℚ), (24129 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (33 / 16 : ℚ), (24979 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (17 / 8 : ℚ), (12917 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (35 / 16 : ℚ), (26693 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (9 / 4 : ℚ), (6889 / 25 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (37 / 16 : ℚ), (28547 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (19 / 8 : ℚ), (14971 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (39 / 16 : ℚ), (7846 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (5 / 2 : ℚ), (32871 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (41 / 16 : ℚ), (3441 / 10 : ℚ), .directW⟩,
    ⟨13, 4, (21 / 8 : ℚ), (17999 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (43 / 16 : ℚ), (37639 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (11 / 4 : ℚ), (19667 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (45 / 16 : ℚ), (20541 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (23 / 8 : ℚ), (21443 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (47 / 16 : ℚ), (44751 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (3 : ℚ), (1867 / 4 : ℚ), .directW⟩,
    ⟨13, 4, (49 / 16 : ℚ), (48659 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (25 / 8 : ℚ), (12677 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (51 / 16 : ℚ), (26411 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (13 / 4 : ℚ), (27501 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (53 / 16 : ℚ), (57251 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (27 / 8 : ℚ), (5957 / 10 : ℚ), .directW⟩,
    ⟨13, 4, (55 / 16 : ℚ), (30981 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (7 / 2 : ℚ), (64429 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (57 / 16 : ℚ), (16744 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (29 / 8 : ℚ), (34799 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (59 / 16 : ℚ), (36151 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (15 / 4 : ℚ), (18773 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (61 / 16 : ℚ), (15593 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (31 / 8 : ℚ), (20232 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (63 / 16 : ℚ), (83979 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (4 : ℚ), (43563 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (65 / 16 : ℚ), (22592 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (33 / 8 : ℚ), (9371 / 10 : ℚ), .directW⟩,
    ⟨13, 4, (67 / 16 : ℚ), (1943 / 2 : ℚ), .directW⟩,
    ⟨13, 4, (17 / 4 : ℚ), (20139 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (69 / 16 : ℚ), (20869 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (35 / 8 : ℚ), (21621 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (71 / 16 : ℚ), (22397 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (9 / 2 : ℚ), (11597 / 10 : ℚ), .directW⟩,
    ⟨13, 4, (5 : ℚ), (15247 / 10 : ℚ), .directW⟩,
    ⟨13, 4, (11 / 2 : ℚ), (39689 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (6 : ℚ), (51231 / 20 : ℚ), .directW⟩,
    ⟨13, 5, (33 / 16 : ℚ), (295 / 2 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (17 / 8 : ℚ), (7627 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (35 / 16 : ℚ), (7881 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (9 / 4 : ℚ), (16271 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (37 / 16 : ℚ), (4196 / 25 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (19 / 8 : ℚ), (8649 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (39 / 16 : ℚ), (3563 / 20 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (5 / 2 : ℚ), (8457 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (41 / 16 : ℚ), (17337 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (21 / 8 : ℚ), (9013 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (43 / 16 : ℚ), (4712 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (11 / 4 : ℚ), (4924 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (45 / 16 : ℚ), (5143 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (23 / 8 : ℚ), (859 / 4 : ℚ), .directW⟩,
    ⟨13, 5, (47 / 16 : ℚ), (22409 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (3 : ℚ), (5843 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (49 / 16 : ℚ), (4873 / 20 : ℚ), .directW⟩,
    ⟨13, 5, (25 / 8 : ℚ), (6348 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (51 / 16 : ℚ), (529 / 2 : ℚ), .directW⟩,
    ⟨13, 5, (13 / 4 : ℚ), (13771 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (53 / 16 : ℚ), (7167 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (27 / 8 : ℚ), (29829 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (55 / 16 : ℚ), (31027 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (7 / 2 : ℚ), (32263 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (57 / 16 : ℚ), (16769 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (29 / 8 : ℚ), (34851 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (59 / 16 : ℚ), (7241 / 20 : ℚ), .directW⟩,
    ⟨13, 5, (15 / 4 : ℚ), (18801 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (61 / 16 : ℚ), (39041 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (31 / 8 : ℚ), (10131 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (63 / 16 : ℚ), (10513 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (4 : ℚ), (10907 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (65 / 16 : ℚ), (11313 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (33 / 8 : ℚ), (1877 / 4 : ℚ), .directW⟩,
    ⟨13, 5, (67 / 16 : ℚ), (48647 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (17 / 4 : ℚ), (50423 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (69 / 16 : ℚ), (13063 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (35 / 8 : ℚ), (10827 / 20 : ℚ), .directW⟩,
    ⟨13, 5, (71 / 16 : ℚ), (14019 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (9 / 2 : ℚ), (29037 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (5 : ℚ), (1527 / 2 : ℚ), .directW⟩,
    ⟨13, 5, (11 / 2 : ℚ), (99373 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (6 : ℚ), (25653 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (5 / 2 : ℚ), (9987 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (41 / 16 : ℚ), (10237 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (21 / 8 : ℚ), (10487 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (43 / 16 : ℚ), (2684 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (11 / 4 : ℚ), (5493 / 50 : ℚ), .directW⟩,
    ⟨13, 6, (45 / 16 : ℚ), (2809 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (23 / 8 : ℚ), (5743 / 50 : ℚ), .directW⟩,
    ⟨13, 6, (47 / 16 : ℚ), (2347 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (3 : ℚ), (2397 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (49 / 16 : ℚ), (2447 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (25 / 8 : ℚ), (2543 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (51 / 16 : ℚ), (2649 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (13 / 4 : ℚ), (13791 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (53 / 16 : ℚ), (2871 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (27 / 8 : ℚ), (14937 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (55 / 16 : ℚ), (15537 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (7 / 2 : ℚ), (3231 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (57 / 16 : ℚ), (8397 / 50 : ℚ), .directW⟩,
    ⟨13, 6, (29 / 8 : ℚ), (17451 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (59 / 16 : ℚ), (18129 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (15 / 4 : ℚ), (18829 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (61 / 16 : ℚ), (19549 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (31 / 8 : ℚ), (5073 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (63 / 16 : ℚ), (21057 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (4 : ℚ), (21847 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (65 / 16 : ℚ), (22659 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (33 / 8 : ℚ), (23497 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (67 / 16 : ℚ), (1218 / 5 : ℚ), .directW⟩,
    ⟨13, 6, (17 / 4 : ℚ), (25249 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (69 / 16 : ℚ), (5233 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (35 / 8 : ℚ), (6777 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (71 / 16 : ℚ), (1404 / 5 : ℚ), .directW⟩,
    ⟨13, 6, (9 / 2 : ℚ), (1454 / 5 : ℚ), .directW⟩,
    ⟨13, 6, (5 : ℚ), (9558 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (11 / 2 : ℚ), (49761 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (6 : ℚ), (64231 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (5 / 2 : ℚ), (5897 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (41 / 16 : ℚ), (1209 / 20 : ℚ), .directW⟩,
    ⟨13, 7, (21 / 8 : ℚ), (1548 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (43 / 16 : ℚ), (317 / 5 : ℚ), .directW⟩,
    ⟨13, 7, (11 / 4 : ℚ), (6487 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (45 / 16 : ℚ), (3317 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (23 / 8 : ℚ), (3391 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (47 / 16 : ℚ), (6929 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (3 : ℚ), (7077 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (49 / 16 : ℚ), (1806 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (25 / 8 : ℚ), (1843 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (51 / 16 : ℚ), (7519 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (13 / 4 : ℚ), (3833 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (53 / 16 : ℚ), (3907 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (27 / 8 : ℚ), (7961 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (55 / 16 : ℚ), (8109 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (7 / 2 : ℚ), (2064 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (57 / 16 : ℚ), (8409 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (29 / 8 : ℚ), (4369 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (59 / 16 : ℚ), (4539 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (15 / 4 : ℚ), (2357 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (61 / 16 : ℚ), (9789 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (31 / 8 : ℚ), (10161 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (63 / 16 : ℚ), (2636 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (4 : ℚ), (10939 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (65 / 16 : ℚ), (5673 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (33 / 8 : ℚ), (5883 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (67 / 16 : ℚ), (6099 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (17 / 4 : ℚ), (12643 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (69 / 16 : ℚ), (6551 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (35 / 8 : ℚ), (6787 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (71 / 16 : ℚ), (14061 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (9 / 2 : ℚ), (7281 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (5 : ℚ), (4786 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (11 / 2 : ℚ), (24917 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (6 : ℚ), (32163 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (5 / 2 : ℚ), (1741 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (41 / 16 : ℚ), (3569 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (21 / 8 : ℚ), (914 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (43 / 16 : ℚ), (3743 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (11 / 4 : ℚ), (383 / 10 : ℚ), .directW⟩,
    ⟨13, 8, (45 / 16 : ℚ), (3917 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (23 / 8 : ℚ), (1001 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (47 / 16 : ℚ), (4091 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (3 : ℚ), (4179 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (49 / 16 : ℚ), (2133 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (25 / 8 : ℚ), (4353 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (51 / 16 : ℚ), (222 / 5 : ℚ), .directW⟩,
    ⟨13, 8, (13 / 4 : ℚ), (4527 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (53 / 16 : ℚ), (2307 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (27 / 8 : ℚ), (4701 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (55 / 16 : ℚ), (1197 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (7 / 2 : ℚ), (195 / 4 : ℚ), .directW⟩,
    ⟨13, 8, (57 / 16 : ℚ), (2481 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (29 / 8 : ℚ), (5049 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (59 / 16 : ℚ), (1284 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (15 / 4 : ℚ), (5223 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (61 / 16 : ℚ), (531 / 10 : ℚ), .directW⟩,
    ⟨13, 8, (31 / 8 : ℚ), (5397 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (63 / 16 : ℚ), (1371 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (4 : ℚ), (1393 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (65 / 16 : ℚ), (5681 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (33 / 8 : ℚ), (1473 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (67 / 16 : ℚ), (1527 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (17 / 4 : ℚ), (6331 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (69 / 16 : ℚ), (6561 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (35 / 8 : ℚ), (6797 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (71 / 16 : ℚ), (7041 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (9 / 2 : ℚ), (7291 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (5 : ℚ), (4793 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (11 / 2 : ℚ), (12477 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (6 : ℚ), (3221 / 20 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
