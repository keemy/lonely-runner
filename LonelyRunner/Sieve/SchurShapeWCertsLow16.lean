module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 16..16)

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

def botGrid_16_c1 : List GridPt := [
    ⟨105, 4096, 1, 2, 1, 1⟩,
    ⟨39, 1024, 1, 2, 1, 1⟩,
    ⟨187, 4096, 1, 2, 1, 1⟩,
    ⟨13, 256, 1, 2, 1, 1⟩,
    ⟨7, 128, 1, 2, 1, 1⟩,
    ⟨59, 1024, 1, 2, 1, 1⟩,
    ⟨123, 2048, 1, 2, 1, 1⟩,
    ⟨253, 4096, 1, 2, 1, 1⟩,
    ⟨65, 1024, 1, 2, 1, 1⟩,
    ⟨133, 2048, 1, 2, 1, 1⟩,
    ⟨271, 4096, 1, 2, 1, 1⟩,
    ⟨275, 4096, 1, 2, 1, 1⟩,
    ⟨279, 4096, 1, 2, 1, 1⟩,
    ⟨283, 4096, 1, 2, 1, 1⟩,
    ⟨143, 2048, 1, 2, 1, 1⟩,
    ⟨289, 4096, 1, 2, 1, 1⟩,
    ⟨73, 1024, 1, 2, 1, 1⟩,
    ⟨147, 2048, 1, 2, 1, 1⟩,
    ⟨297, 4096, 1, 2, 1, 1⟩,
    ⟨299, 4096, 1, 2, 1, 1⟩,
    ⟨301, 4096, 1, 2, 1, 1⟩,
    ⟨19, 256, 1, 2, 1, 1⟩,
    ⟨153, 2048, 1, 2, 1, 1⟩,
    ⟨77, 1024, 1, 2, 1, 1⟩,
    ⟨155, 2048, 1, 2, 1, 1⟩,
    ⟨311, 4096, 1, 2, 1, 1⟩,
    ⟨313, 4096, 1, 2, 1, 1⟩,
    ⟨315, 4096, 1, 2, 1, 1⟩,
    ⟨317, 4096, 1, 2, 1, 1⟩,
    ⟨319, 4096, 1, 2, 1, 1⟩,
    ⟨321, 4096, 1, 2, 1, 1⟩,
    ⟨323, 4096, 1, 2, 1, 1⟩,
    ⟨81, 1024, 1, 2, 1, 1⟩,
    ⟨163, 2048, 1, 2, 1, 1⟩,
    ⟨41, 512, 1, 2, 1, 1⟩,
    ⟨165, 2048, 1, 2, 1, 1⟩,
    ⟨83, 1024, 1, 2, 1, 1⟩,
    ⟨335, 4096, 1, 2, 1, 1⟩,
    ⟨337, 4096, 1, 2, 1, 1⟩,
    ⟨339, 4096, 1, 2, 1, 1⟩,
    ⟨171, 2048, 1, 2, 1, 1⟩,
    ⟨43, 512, 1, 2, 1, 1⟩,
    ⟨347, 4096, 1, 2, 1, 1⟩,
    ⟨175, 2048, 1, 2, 1, 1⟩,
    ⟨353, 4096, 1, 2, 1, 1⟩,
    ⟨357, 4096, 1, 2, 1, 1⟩,
    ⟨361, 4096, 1, 2, 1, 1⟩,
    ⟨365, 4096, 1, 2, 1, 1⟩,
    ⟨185, 2048, 1, 2, 1, 1⟩,
    ⟨375, 4096, 1, 2, 1, 1⟩,
    ⟨381, 4096, 1, 2, 1, 1⟩,
    ⟨97, 1024, 1, 2, 1, 1⟩,
    ⟨397, 4096, 1, 2, 1, 1⟩,
    ⟨407, 4096, 1, 2, 1, 1⟩,
    ⟨419, 4096, 1, 2, 1, 1⟩,
    ⟨435, 4096, 1, 2, 1, 1⟩,
    ⟨455, 4096, 1, 2, 1, 1⟩,
    ⟨241, 2048, 1, 2, 1, 1⟩,
    ⟨261, 2048, 1, 2, 1, 1⟩,
    ⟨291, 2048, 1, 2, 1, 1⟩,
    ⟨171, 1024, 1, 2, 1, 1⟩,
    ⟨445, 2048, 1, 2, 1, 1⟩,
    ⟨361, 1024, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_16_c1 : checkBotGridOk 16 1 1 15801 10000 botGrid_16_c1 = true := by
  decide +kernel

def botGrid_16_copt : List GridPt := [
    ⟨107, 4096, 3, 4000, 25009, 25000⟩,
    ⟨5, 128, 3, 2000, 12509, 12500⟩,
    ⟨3, 64, 9, 4000, 50053, 50000⟩,
    ⟨215, 4096, 1, 400, 50059, 50000⟩,
    ⟨29, 512, 3, 1000, 50071, 50000⟩,
    ⟨245, 4096, 13, 4000, 50077, 50000⟩,
    ⟨255, 4096, 7, 2000, 50083, 50000⟩,
    ⟨33, 512, 3, 800, 50089, 50000⟩,
    ⟨271, 4096, 1, 250, 10019, 10000⟩,
    ⟨277, 4096, 17, 4000, 501, 500⟩,
    ⟨283, 4096, 17, 4000, 501, 500⟩,
    ⟨9, 128, 9, 2000, 25053, 25000⟩,
    ⟨73, 1024, 9, 2000, 25053, 25000⟩,
    ⟨37, 512, 19, 4000, 3132, 3125⟩,
    ⟨75, 1024, 19, 4000, 3132, 3125⟩,
    ⟨19, 256, 1, 200, 25059, 25000⟩,
    ⟨307, 4096, 1, 200, 25059, 25000⟩,
    ⟨155, 2048, 1, 200, 25059, 25000⟩,
    ⟨313, 4096, 21, 4000, 12531, 12500⟩,
    ⟨79, 1024, 21, 4000, 12531, 12500⟩,
    ⟨159, 2048, 21, 4000, 12531, 12500⟩,
    ⟨321, 4096, 11, 2000, 5013, 5000⟩,
    ⟨323, 4096, 11, 2000, 5013, 5000⟩,
    ⟨163, 2048, 11, 2000, 5013, 5000⟩,
    ⟨41, 512, 23, 4000, 6267, 6250⟩,
    ⟨331, 4096, 23, 4000, 6267, 6250⟩,
    ⟨333, 4096, 23, 4000, 6267, 6250⟩,
    ⟨335, 4096, 3, 500, 25071, 25000⟩,
    ⟨169, 2048, 3, 500, 25071, 25000⟩,
    ⟨85, 1024, 3, 500, 25071, 25000⟩,
    ⟨171, 2048, 1, 160, 12537, 12500⟩,
    ⟨345, 4096, 1, 160, 12537, 12500⟩,
    ⟨347, 4096, 1, 160, 12537, 12500⟩,
    ⟨175, 2048, 13, 2000, 50153, 50000⟩,
    ⟨353, 4096, 13, 2000, 50153, 50000⟩,
    ⟨355, 4096, 13, 2000, 50153, 50000⟩,
    ⟨179, 2048, 27, 4000, 50159, 50000⟩,
    ⟨361, 4096, 27, 4000, 50159, 50000⟩,
    ⟨91, 1024, 7, 1000, 10033, 10000⟩,
    ⟨23, 256, 7, 1000, 10033, 10000⟩,
    ⟨93, 1024, 29, 4000, 50171, 50000⟩,
    ⟨375, 4096, 29, 4000, 50171, 50000⟩,
    ⟨95, 1024, 3, 400, 50177, 50000⟩,
    ⟨3, 32, 3, 400, 50177, 50000⟩,
    ⟨195, 2048, 31, 4000, 50183, 50000⟩,
    ⟨395, 4096, 1, 125, 50189, 50000⟩,
    ⟨201, 2048, 33, 4000, 10039, 10000⟩,
    ⟨409, 4096, 17, 2000, 50201, 50000⟩,
    ⟨209, 2048, 7, 800, 50207, 50000⟩,
    ⟨107, 1024, 37, 4000, 25109, 25000⟩,
    ⟨55, 512, 39, 4000, 5023, 5000⟩,
    ⟨455, 4096, 41, 4000, 25121, 25000⟩,
    ⟨237, 2048, 11, 1000, 2513, 2500⟩,
    ⟨497, 4096, 3, 250, 50283, 50000⟩,
    ⟨529, 4096, 27, 2000, 50319, 50000⟩,
    ⟨143, 1024, 31, 2000, 25183, 25000⟩,
    ⟨159, 1024, 3, 160, 50443, 50000⟩,
    ⟨735, 4096, 49, 2000, 2529, 2500⟩,
    ⟨905, 4096, 141, 4000, 12709, 12500⟩,
    ⟨1221, 4096, 59, 1000, 25703, 25000⟩,
    ⟨1835, 4096, 237, 2000, 3304, 3125⟩,
    ⟨355, 512, 1009, 4000, 28147, 25000⟩,
    ⟨1887, 2048, 213, 500, 15271, 12500⟩,
    ⟨1, 1, 1, 2, 31623, 25000⟩
  ]

theorem botGridOk_16_copt : checkBotGridOk 16 8 5 4924 3125 botGrid_16_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_16_r4_w25_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40629 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (40629 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 3313) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w13_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1695 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (1695 / 4 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 27643) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w27_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11034 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (11034 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 3599) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w7_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22959 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (22959 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 14977) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w29_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47717 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (47717 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 3891) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w15_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12382 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (12382 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 32309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w31_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10271 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (10271 / 20 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 33501) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w2_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((53199 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (53199 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 2169) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w33_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((55051 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (55051 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 4489) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w17_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((56921 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (56921 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 9283) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w35_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29401 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (29401 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 38359) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((60691 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (60691 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w37_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6273 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (6273 / 10 : ℚ))
    (R_lo_num := 293) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33173 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (33173 / 50 : ℚ))
    (R_lo_num := 24139) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w39_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3506 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (3506 / 5 : ℚ))
    (R_lo_num := 12429) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14813 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (14813 / 20 : ℚ))
    (R_lo_num := 64) (R_lo_den := 25)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w41_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((78179 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (78179 / 100 : ℚ))
    (R_lo_num := 26363) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((41237 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (41237 / 50 : ℚ))
    (R_lo_num := 27149) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w43_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43477 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (43477 / 50 : ℚ))
    (R_lo_num := 13979) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((91627 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (91627 / 100 : ℚ))
    (R_lo_num := 28791) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w45_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19301 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (19301 / 20 : ℚ))
    (R_lo_num := 593) (R_lo_den := 200)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10159 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (10159 / 10 : ℚ))
    (R_lo_num := 15267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w47_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10689 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (10689 / 10 : ℚ))
    (R_lo_num := 7861) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5621 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5621 / 5 : ℚ))
    (R_lo_num := 32381) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w49_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23637 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (23637 / 20 : ℚ))
    (R_lo_num := 33347) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w25_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12419 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (12419 / 10 : ℚ))
    (R_lo_num := 34341) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w51_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2609 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2609 / 2 : ℚ))
    (R_lo_num := 8841) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5479 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5479 / 4 : ℚ))
    (R_lo_num := 36419) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w53_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14377 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (14377 / 10 : ℚ))
    (R_lo_num := 2344) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w27_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30169 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (30169 / 20 : ℚ))
    (R_lo_num := 19311) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w55_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6329 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (6329 / 4 : ℚ))
    (R_lo_num := 19887) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33181 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (33181 / 20 : ℚ))
    (R_lo_num := 512) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w57_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1739 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (1739 : ℚ))
    (R_lo_num := 42181) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w29_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7289 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (7289 / 4 : ℚ))
    (R_lo_num := 21719) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w59_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38179 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (38179 / 20 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9996 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (9996 / 5 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w61_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20931 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (20931 / 10 : ℚ))
    (R_lo_num := 593) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w31_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10954 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (10954 / 5 : ℚ))
    (R_lo_num := 24427) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w63_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4585 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (4585 / 2 : ℚ))
    (R_lo_num := 5031) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((23983 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (23983 / 10 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w65_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12542 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (12542 / 5 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w33_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26229 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (26229 / 10 : ℚ))
    (R_lo_num := 10989) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w67_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((54841 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (54841 / 20 : ℚ))
    (R_lo_num := 56583) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w17_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((57319 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (57319 / 20 : ℚ))
    (R_lo_num := 5827) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w69_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11979 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (11979 / 4 : ℚ))
    (R_lo_num := 60007) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w35_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12515 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (12515 / 4 : ℚ))
    (R_lo_num := 15449) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w71_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((65361 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (65361 / 20 : ℚ))
    (R_lo_num := 31819) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34129 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (34129 / 10 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w73_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((71269 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (71269 / 20 : ℚ))
    (R_lo_num := 67489) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w37_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((74399 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (74399 / 20 : ℚ))
    (R_lo_num := 69501) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w75_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19413 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (19413 / 5 : ℚ))
    (R_lo_num := 71573) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w19_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40517 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (40517 / 10 : ℚ))
    (R_lo_num := 73707) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w77_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((84547 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (84547 / 20 : ℚ))
    (R_lo_num := 4744) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w39_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((88199 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (88199 / 20 : ℚ))
    (R_lo_num := 78167) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w79_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22998 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (22998 / 5 : ℚ))
    (R_lo_num := 80497) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((47967 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (47967 / 10 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w81_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((100029 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (100029 / 20 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w41_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52141 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (52141 / 10 : ℚ))
    (R_lo_num := 87913) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w83_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((108701 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (108701 / 20 : ℚ))
    (R_lo_num := 45267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w21_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11329 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (11329 / 2 : ℚ))
    (R_lo_num := 93233) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w85_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29514 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (29514 / 5 : ℚ))
    (R_lo_num := 24003) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w43_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((61503 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (61503 / 10 : ℚ))
    (R_lo_num := 49437) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w87_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64073 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (64073 / 10 : ℚ))
    (R_lo_num := 50911) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((133483 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (133483 / 20 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((92097 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (92097 / 10 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((50481 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (50481 / 4 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((85957 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (85957 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((465979 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (465979 / 20 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w15_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6269 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (6269 / 20 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 32309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w31_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32501 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (32501 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 33501) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w2_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((8417 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (8417 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 2169) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w33_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1742 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (1742 / 5 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 4489) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w17_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9006 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (9006 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 9283) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w35_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18607 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (18607 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 38359) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38409 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (38409 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w37_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7923 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (7923 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 20417) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10206 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (10206 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 526) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w39_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42043 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (42043 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 5417) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((38323 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (38323 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w41_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19641 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (19641 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2069 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2069 / 5 : ℚ))
    (R_lo_num := 27149) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w43_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43627 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (43627 / 100 : ℚ))
    (R_lo_num := 13979) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11493 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (11493 / 25 : ℚ))
    (R_lo_num := 28791) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w45_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2421 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2421 / 5 : ℚ))
    (R_lo_num := 593) (R_lo_den := 200)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((50971 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (50971 / 100 : ℚ))
    (R_lo_num := 15267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w47_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53631 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (53631 / 100 : ℚ))
    (R_lo_num := 7861) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11281 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11281 / 20 : ℚ))
    (R_lo_num := 32381) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w49_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29649 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (29649 / 50 : ℚ))
    (R_lo_num := 33347) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w25_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((62311 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (62311 / 100 : ℚ))
    (R_lo_num := 34341) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w51_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((65451 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (65451 / 100 : ℚ))
    (R_lo_num := 8841) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2749 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2749 / 4 : ℚ))
    (R_lo_num := 36419) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w53_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36067 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (36067 / 50 : ℚ))
    (R_lo_num := 2344) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w27_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37843 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (37843 / 50 : ℚ))
    (R_lo_num := 19311) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w55_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((79387 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (79387 / 100 : ℚ))
    (R_lo_num := 19887) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4162 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (4162 / 5 : ℚ))
    (R_lo_num := 512) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w57_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21813 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (21813 / 25 : ℚ))
    (R_lo_num := 42181) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w29_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((91429 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (91429 / 100 : ℚ))
    (R_lo_num := 21719) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w59_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47889 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (47889 / 50 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20061 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (20061 / 20 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w61_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21003 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (21003 / 20 : ℚ))
    (R_lo_num := 593) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w31_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5496 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5496 / 5 : ℚ))
    (R_lo_num := 24427) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w63_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5751 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (5751 / 5 : ℚ))
    (R_lo_num := 5031) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((12033 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (12033 / 10 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w65_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25171 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (25171 / 20 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w33_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1316 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (1316 : ℚ))
    (R_lo_num := 10989) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w67_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5503 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (5503 / 4 : ℚ))
    (R_lo_num := 56583) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w17_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14379 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (14379 / 10 : ℚ))
    (R_lo_num := 5827) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w69_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30051 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (30051 / 20 : ℚ))
    (R_lo_num := 60007) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w35_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7849 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (7849 / 5 : ℚ))
    (R_lo_num := 15449) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w71_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32793 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (32793 / 20 : ℚ))
    (R_lo_num := 31819) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34247 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (34247 / 20 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w73_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17879 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (17879 / 10 : ℚ))
    (R_lo_num := 67489) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w37_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9332 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (9332 / 5 : ℚ))
    (R_lo_num := 69501) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w75_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1948 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (1948 : ℚ))
    (R_lo_num := 71573) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w19_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40657 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (40657 / 20 : ℚ))
    (R_lo_num := 73707) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w77_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2121 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (2121 : ℚ))
    (R_lo_num := 4744) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w39_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11063 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (11063 / 5 : ℚ))
    (R_lo_num := 78167) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w79_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9231 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (9231 / 4 : ℚ))
    (R_lo_num := 80497) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((48133 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (48133 / 20 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w81_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50187 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (50187 / 20 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w41_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26161 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (26161 / 10 : ℚ))
    (R_lo_num := 87913) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w83_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((54539 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (54539 / 20 : ℚ))
    (R_lo_num := 45267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w21_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((56841 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (56841 / 20 : ℚ))
    (R_lo_num := 93233) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w85_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14808 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (14808 / 5 : ℚ))
    (R_lo_num := 24003) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w43_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15429 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (15429 / 5 : ℚ))
    (R_lo_num := 49437) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w87_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12859 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (12859 / 4 : ℚ))
    (R_lo_num := 50911) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16743 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (16743 / 5 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((23104 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (23104 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6332 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (6332 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((17251 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (17251 / 2 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((58449 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (58449 / 5 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r6_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6077 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (6077 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r6_w37_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25071 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (25071 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 20417) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r6_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6459 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6459 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 526) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r6_w39_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26607 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (26607 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 5417) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12127 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (12127 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w41_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1243 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1243 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12733 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12733 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w43_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26073 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (26073 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26679 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (26679 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w45_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5457 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (5457 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6973 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (6973 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w47_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14249 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (14249 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7276 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7276 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w49_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29751 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (29751 / 100 : ℚ))
    (R_lo_num := 33347) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w25_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31263 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (31263 / 100 : ℚ))
    (R_lo_num := 34341) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w51_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32839 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (32839 / 100 : ℚ))
    (R_lo_num := 8841) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34481 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (34481 / 100 : ℚ))
    (R_lo_num := 36419) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w53_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9048 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (9048 / 25 : ℚ))
    (R_lo_num := 2344) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w27_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18987 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (18987 / 50 : ℚ))
    (R_lo_num := 19311) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w55_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39831 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (39831 / 100 : ℚ))
    (R_lo_num := 19887) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10441 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (10441 / 25 : ℚ))
    (R_lo_num := 512) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w57_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43777 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (43777 / 100 : ℚ))
    (R_lo_num := 42181) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w29_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45873 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (45873 / 100 : ℚ))
    (R_lo_num := 21719) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w59_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9611 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (9611 / 20 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((50327 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (50327 / 100 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w61_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5269 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (5269 / 10 : ℚ))
    (R_lo_num := 593) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w31_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1103 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1103 / 2 : ℚ))
    (R_lo_num := 24427) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w63_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5771 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (5771 / 10 : ℚ))
    (R_lo_num := 5031) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((30187 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (30187 / 50 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w65_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31573 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (31573 / 50 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w33_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16507 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (16507 / 25 : ℚ))
    (R_lo_num := 10989) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w67_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((69027 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (69027 / 100 : ℚ))
    (R_lo_num := 56583) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w17_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36073 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (36073 / 50 : ℚ))
    (R_lo_num := 5827) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w69_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((75389 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (75389 / 100 : ℚ))
    (R_lo_num := 60007) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w35_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39381 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (39381 / 50 : ℚ))
    (R_lo_num := 15449) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w71_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20567 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (20567 / 25 : ℚ))
    (R_lo_num := 31819) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17183 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (17183 / 20 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w73_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22426 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (22426 / 25 : ℚ))
    (R_lo_num := 67489) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w37_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23411 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (23411 / 25 : ℚ))
    (R_lo_num := 69501) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w75_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((97739 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (97739 / 100 : ℚ))
    (R_lo_num := 71573) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w19_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20399 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (20399 / 20 : ℚ))
    (R_lo_num := 73707) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w77_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21283 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (21283 / 20 : ℚ))
    (R_lo_num := 4744) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w39_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11101 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (11101 / 10 : ℚ))
    (R_lo_num := 78167) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w79_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23157 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (23157 / 20 : ℚ))
    (R_lo_num := 80497) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((2415 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (2415 / 2 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w81_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1259 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (1259 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w41_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26251 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (26251 / 20 : ℚ))
    (R_lo_num := 87913) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w83_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6841 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (6841 / 5 : ℚ))
    (R_lo_num := 45267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w21_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28519 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (28519 / 20 : ℚ))
    (R_lo_num := 93233) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w85_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29719 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (29719 / 20 : ℚ))
    (R_lo_num := 24003) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w43_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7741 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (7741 / 5 : ℚ))
    (R_lo_num := 49437) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w87_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32259 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (32259 / 20 : ℚ))
    (R_lo_num := 50911) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16801 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (16801 / 10 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((11592 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (11592 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((63539 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (63539 / 20 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((86553 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (86553 / 20 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((117303 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (117303 / 20 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15349 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (15349 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w41_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15733 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (15733 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16117 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (16117 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w43_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((165 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (165 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4221 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4221 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w45_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4317 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (4317 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4413 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (4413 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w47_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3607 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (3607 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((18419 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (18419 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w49_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18803 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (18803 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w25_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19187 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (19187 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w51_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1957 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (1957 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9977 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (9977 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w53_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10169 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (10169 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w27_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10361 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (10361 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w55_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4221 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (4221 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21489 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21489 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w57_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5491 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (5491 / 25 : ℚ))
    (R_lo_num := 42181) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w29_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5754 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (5754 / 25 : ℚ))
    (R_lo_num := 21719) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w59_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2411 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (2411 / 10 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((505 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (505 / 2 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w61_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6609 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (6609 / 25 : ℚ))
    (R_lo_num := 593) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w31_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2767 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (2767 / 10 : ℚ))
    (R_lo_num := 24427) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w63_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5791 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (5791 / 20 : ℚ))
    (R_lo_num := 5031) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((30291 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (30291 / 100 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w65_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15841 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (15841 / 50 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w33_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8282 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (8282 / 25 : ℚ))
    (R_lo_num := 10989) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w67_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34633 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (34633 / 100 : ℚ))
    (R_lo_num := 56583) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w17_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18099 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (18099 / 50 : ℚ))
    (R_lo_num := 5827) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w69_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1513 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (1513 / 4 : ℚ))
    (R_lo_num := 60007) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w35_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39517 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (39517 / 100 : ℚ))
    (R_lo_num := 15449) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w71_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10319 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (10319 / 25 : ℚ))
    (R_lo_num := 31819) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21553 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (21553 / 50 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w73_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45007 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (45007 / 100 : ℚ))
    (R_lo_num := 67489) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w37_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11746 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (11746 / 25 : ℚ))
    (R_lo_num := 69501) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w75_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((49039 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (49039 / 100 : ℚ))
    (R_lo_num := 71573) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w19_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25587 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (25587 / 50 : ℚ))
    (R_lo_num := 73707) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w77_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53393 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (53393 / 100 : ℚ))
    (R_lo_num := 4744) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w39_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((55699 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (55699 / 100 : ℚ))
    (R_lo_num := 78167) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w79_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11619 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (11619 / 20 : ℚ))
    (R_lo_num := 80497) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15146 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15146 / 25 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w81_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6317 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (6317 / 10 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w41_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16464 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (16464 / 25 : ℚ))
    (R_lo_num := 87913) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w83_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((68647 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (68647 / 100 : ℚ))
    (R_lo_num := 45267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w21_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14309 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (14309 / 20 : ℚ))
    (R_lo_num := 93233) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w85_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37277 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (37277 / 50 : ℚ))
    (R_lo_num := 24003) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w43_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3884 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (3884 / 5 : ℚ))
    (R_lo_num := 49437) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w87_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40463 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (40463 / 50 : ℚ))
    (R_lo_num := 50911) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((84297 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (84297 / 100 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((5816 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (5816 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31879 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (31879 / 20 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((21713 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (21713 / 10 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29427 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (29427 / 10 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4857 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4857 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w41_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9957 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (9957 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((102 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (102 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w43_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5221 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (5221 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2137 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2137 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w45_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2732 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2732 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11171 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (11171 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w47_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5707 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (5707 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11657 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11657 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w49_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((119 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (119 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w25_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12143 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (12143 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w51_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2477 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2477 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3157 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3157 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w53_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12871 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (12871 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w27_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6557 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (6557 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w55_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13357 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (13357 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((136 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (136 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w57_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13843 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (13843 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w29_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2817 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (2817 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w59_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3582 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (3582 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14571 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (14571 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w61_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7407 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (7407 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w31_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15057 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (15057 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w63_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((153 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (153 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15543 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15543 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w65_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3974 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (3974 / 25 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w33_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16621 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (16621 / 100 : ℚ))
    (R_lo_num := 10989) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w67_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4344 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (4344 / 25 : ℚ))
    (R_lo_num := 56583) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w17_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18161 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (18161 / 100 : ℚ))
    (R_lo_num := 5827) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w69_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9489 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (9489 / 50 : ℚ))
    (R_lo_num := 60007) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w35_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19827 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (19827 / 100 : ℚ))
    (R_lo_num := 15449) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w71_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20709 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (20709 / 100 : ℚ))
    (R_lo_num := 31819) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5407 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5407 / 25 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w73_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22581 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (22581 / 100 : ℚ))
    (R_lo_num := 67489) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w37_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23573 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (23573 / 100 : ℚ))
    (R_lo_num := 69501) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w75_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6151 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (6151 / 25 : ℚ))
    (R_lo_num := 71573) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w19_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1027 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (1027 / 4 : ℚ))
    (R_lo_num := 73707) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w77_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26789 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (26789 / 100 : ℚ))
    (R_lo_num := 4744) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w39_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13973 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (13973 / 50 : ℚ))
    (R_lo_num := 78167) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w79_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7287 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (7287 / 25 : ℚ))
    (R_lo_num := 80497) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((30397 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (30397 / 100 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w81_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15847 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (15847 / 50 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w41_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16521 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (16521 / 50 : ℚ))
    (R_lo_num := 87913) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w83_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17221 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (17221 / 50 : ℚ))
    (R_lo_num := 45267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w21_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8974 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (8974 / 25 : ℚ))
    (R_lo_num := 93233) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w85_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18703 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (18703 / 50 : ℚ))
    (R_lo_num := 24003) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w43_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19487 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (19487 / 50 : ℚ))
    (R_lo_num := 49437) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w87_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40603 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (40603 / 100 : ℚ))
    (R_lo_num := 50911) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21147 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (21147 / 50 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((29181 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (29181 / 50 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3199 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (3199 / 4 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((5447 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (5447 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29529 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (29529 / 20 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w5_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1787 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1787 / 100 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 2297) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w3_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (41 / 2 : ℚ))
    (u0Num := 9) (u0Den := 64)
    (s2_lo_num := 13173) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w7_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2333 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (2333 / 100 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 937) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w1_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((658 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (658 / 25 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 4229) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w9_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((589 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (589 / 20 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 757) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w5_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((327 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (327 / 10 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 5253) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w11_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((721 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (721 / 20 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 11583) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w3_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3949 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (3949 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 203) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w25_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1031 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (1031 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 3313) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w13_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2151 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2151 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 27643) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w27_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4481 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (4481 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 3599) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w7_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4661 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (4661 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 14977) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w29_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1211 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (1211 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 3891) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w15_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1257 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1257 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 32309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w31_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5213 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (5213 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 33501) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w2_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((5401 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (5401 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 2169) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w33_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5589 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (5589 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 4489) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w17_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5779 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (5779 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 9283) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w35_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((597 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (597 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 38359) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6161 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (6161 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w37_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1271 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (1271 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 20417) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6549 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6549 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 526) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w39_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1686 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (1686 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 5417) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6147 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (6147 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w41_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6301 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (6301 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1291 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1291 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w43_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6609 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (6609 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3381 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3381 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w45_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1729 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (1729 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((707 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (707 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w47_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7223 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (7223 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7377 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7377 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w49_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7531 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (7531 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w25_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1921 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (1921 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w51_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3919 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (3919 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1998 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1998 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w53_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4073 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (4073 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w27_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8299 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (8299 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w55_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8453 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (8453 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8607 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (8607 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w57_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((438 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (438 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w29_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4457 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (4457 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w59_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2267 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (2267 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9221 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (9221 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w61_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((375 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (375 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w31_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9529 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (9529 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w63_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9683 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (9683 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2459 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2459 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w65_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((999 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (999 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w33_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2536 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (2536 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w67_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10297 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (10297 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w17_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10451 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (10451 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w69_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2121 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (2121 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w35_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5379 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (5379 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w71_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2728 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (2728 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5533 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5533 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w73_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1133 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (1133 / 10 : ℚ))
    (R_lo_num := 67489) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w37_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11827 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (11827 / 100 : ℚ))
    (R_lo_num := 69501) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w75_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3086 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (3086 / 25 : ℚ))
    (R_lo_num := 71573) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w19_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6441 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (6441 / 50 : ℚ))
    (R_lo_num := 73707) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w77_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13441 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (13441 / 100 : ℚ))
    (R_lo_num := 4744) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w39_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14021 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (14021 / 100 : ℚ))
    (R_lo_num := 78167) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w79_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3656 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (3656 / 25 : ℚ))
    (R_lo_num := 80497) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15251 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15251 / 100 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w81_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7951 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (7951 / 50 : ℚ))
    (R_lo_num := 10671) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w41_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8289 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (8289 / 50 : ℚ))
    (R_lo_num := 87913) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w83_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((864 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (864 / 5 : ℚ))
    (R_lo_num := 45267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w21_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1801 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (1801 / 10 : ℚ))
    (R_lo_num := 93233) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w85_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4692 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (4692 / 25 : ℚ))
    (R_lo_num := 24003) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w43_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9777 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (9777 / 50 : ℚ))
    (R_lo_num := 49437) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w87_16 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5093 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (5093 / 25 : ℚ))
    (R_lo_num := 50911) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1061 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1061 / 5 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((14641 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (14641 / 50 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20063 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (20063 / 50 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((2733 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (2733 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((74079 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (74079 / 100 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low16 : List SchurWEntry := [
    ⟨16, 4, (25 / 16 : ℚ), (40629 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (13 / 8 : ℚ), (1695 / 4 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (27 / 16 : ℚ), (11034 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (7 / 4 : ℚ), (22959 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (29 / 16 : ℚ), (47717 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (15 / 8 : ℚ), (12382 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (31 / 16 : ℚ), (10271 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (2 : ℚ), (53199 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (33 / 16 : ℚ), (55051 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (17 / 8 : ℚ), (56921 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (35 / 16 : ℚ), (29401 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (9 / 4 : ℚ), (60691 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (37 / 16 : ℚ), (6273 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (19 / 8 : ℚ), (33173 / 50 : ℚ), .directW⟩,
    ⟨16, 4, (39 / 16 : ℚ), (3506 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (5 / 2 : ℚ), (14813 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (41 / 16 : ℚ), (78179 / 100 : ℚ), .directW⟩,
    ⟨16, 4, (21 / 8 : ℚ), (41237 / 50 : ℚ), .directW⟩,
    ⟨16, 4, (43 / 16 : ℚ), (43477 / 50 : ℚ), .directW⟩,
    ⟨16, 4, (11 / 4 : ℚ), (91627 / 100 : ℚ), .directW⟩,
    ⟨16, 4, (45 / 16 : ℚ), (19301 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (23 / 8 : ℚ), (10159 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (47 / 16 : ℚ), (10689 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (3 : ℚ), (5621 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (49 / 16 : ℚ), (23637 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (25 / 8 : ℚ), (12419 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (51 / 16 : ℚ), (2609 / 2 : ℚ), .directW⟩,
    ⟨16, 4, (13 / 4 : ℚ), (5479 / 4 : ℚ), .directW⟩,
    ⟨16, 4, (53 / 16 : ℚ), (14377 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (27 / 8 : ℚ), (30169 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (55 / 16 : ℚ), (6329 / 4 : ℚ), .directW⟩,
    ⟨16, 4, (7 / 2 : ℚ), (33181 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (57 / 16 : ℚ), (1739 : ℚ), .directW⟩,
    ⟨16, 4, (29 / 8 : ℚ), (7289 / 4 : ℚ), .directW⟩,
    ⟨16, 4, (59 / 16 : ℚ), (38179 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (15 / 4 : ℚ), (9996 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (61 / 16 : ℚ), (20931 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (31 / 8 : ℚ), (10954 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (63 / 16 : ℚ), (4585 / 2 : ℚ), .directW⟩,
    ⟨16, 4, (4 : ℚ), (23983 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (65 / 16 : ℚ), (12542 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (33 / 8 : ℚ), (26229 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (67 / 16 : ℚ), (54841 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (17 / 4 : ℚ), (57319 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (69 / 16 : ℚ), (11979 / 4 : ℚ), .directW⟩,
    ⟨16, 4, (35 / 8 : ℚ), (12515 / 4 : ℚ), .directW⟩,
    ⟨16, 4, (71 / 16 : ℚ), (65361 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (9 / 2 : ℚ), (34129 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (73 / 16 : ℚ), (71269 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (37 / 8 : ℚ), (74399 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (75 / 16 : ℚ), (19413 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (19 / 4 : ℚ), (40517 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (77 / 16 : ℚ), (84547 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (39 / 8 : ℚ), (88199 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (79 / 16 : ℚ), (22998 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (5 : ℚ), (47967 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (81 / 16 : ℚ), (100029 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (41 / 8 : ℚ), (52141 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (83 / 16 : ℚ), (108701 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (21 / 4 : ℚ), (11329 / 2 : ℚ), .directW⟩,
    ⟨16, 4, (85 / 16 : ℚ), (29514 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (43 / 8 : ℚ), (61503 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (87 / 16 : ℚ), (64073 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (11 / 2 : ℚ), (133483 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (6 : ℚ), (92097 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (13 / 2 : ℚ), (50481 / 4 : ℚ), .directW⟩,
    ⟨16, 4, (7 : ℚ), (85957 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (15 / 2 : ℚ), (465979 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (15 / 8 : ℚ), (6269 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (31 / 16 : ℚ), (32501 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (2 : ℚ), (8417 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (33 / 16 : ℚ), (1742 / 5 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (17 / 8 : ℚ), (9006 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (35 / 16 : ℚ), (18607 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (9 / 4 : ℚ), (38409 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (37 / 16 : ℚ), (7923 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (19 / 8 : ℚ), (10206 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (39 / 16 : ℚ), (42043 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (5 / 2 : ℚ), (38323 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (41 / 16 : ℚ), (19641 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (21 / 8 : ℚ), (2069 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (43 / 16 : ℚ), (43627 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (11 / 4 : ℚ), (11493 / 25 : ℚ), .directW⟩,
    ⟨16, 5, (45 / 16 : ℚ), (2421 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (23 / 8 : ℚ), (50971 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (47 / 16 : ℚ), (53631 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (3 : ℚ), (11281 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (49 / 16 : ℚ), (29649 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (25 / 8 : ℚ), (62311 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (51 / 16 : ℚ), (65451 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (13 / 4 : ℚ), (2749 / 4 : ℚ), .directW⟩,
    ⟨16, 5, (53 / 16 : ℚ), (36067 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (27 / 8 : ℚ), (37843 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (55 / 16 : ℚ), (79387 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (7 / 2 : ℚ), (4162 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (57 / 16 : ℚ), (21813 / 25 : ℚ), .directW⟩,
    ⟨16, 5, (29 / 8 : ℚ), (91429 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (59 / 16 : ℚ), (47889 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (15 / 4 : ℚ), (20061 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (61 / 16 : ℚ), (21003 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (31 / 8 : ℚ), (5496 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (63 / 16 : ℚ), (5751 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (4 : ℚ), (12033 / 10 : ℚ), .directW⟩,
    ⟨16, 5, (65 / 16 : ℚ), (25171 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (33 / 8 : ℚ), (1316 : ℚ), .directW⟩,
    ⟨16, 5, (67 / 16 : ℚ), (5503 / 4 : ℚ), .directW⟩,
    ⟨16, 5, (17 / 4 : ℚ), (14379 / 10 : ℚ), .directW⟩,
    ⟨16, 5, (69 / 16 : ℚ), (30051 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (35 / 8 : ℚ), (7849 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (71 / 16 : ℚ), (32793 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (9 / 2 : ℚ), (34247 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (73 / 16 : ℚ), (17879 / 10 : ℚ), .directW⟩,
    ⟨16, 5, (37 / 8 : ℚ), (9332 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (75 / 16 : ℚ), (1948 : ℚ), .directW⟩,
    ⟨16, 5, (19 / 4 : ℚ), (40657 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (77 / 16 : ℚ), (2121 : ℚ), .directW⟩,
    ⟨16, 5, (39 / 8 : ℚ), (11063 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (79 / 16 : ℚ), (9231 / 4 : ℚ), .directW⟩,
    ⟨16, 5, (5 : ℚ), (48133 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (81 / 16 : ℚ), (50187 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (41 / 8 : ℚ), (26161 / 10 : ℚ), .directW⟩,
    ⟨16, 5, (83 / 16 : ℚ), (54539 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (21 / 4 : ℚ), (56841 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (85 / 16 : ℚ), (14808 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (43 / 8 : ℚ), (15429 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (87 / 16 : ℚ), (12859 / 4 : ℚ), .directW⟩,
    ⟨16, 5, (11 / 2 : ℚ), (16743 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (6 : ℚ), (23104 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (13 / 2 : ℚ), (6332 : ℚ), .directW⟩,
    ⟨16, 5, (7 : ℚ), (17251 / 2 : ℚ), .directW⟩,
    ⟨16, 5, (15 / 2 : ℚ), (58449 / 5 : ℚ), .directW⟩,
    ⟨16, 6, (9 / 4 : ℚ), (6077 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 6, (37 / 16 : ℚ), (25071 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 6, (19 / 8 : ℚ), (6459 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 6, (39 / 16 : ℚ), (26607 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 6, (5 / 2 : ℚ), (12127 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (41 / 16 : ℚ), (1243 / 5 : ℚ), .directW⟩,
    ⟨16, 6, (21 / 8 : ℚ), (12733 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (43 / 16 : ℚ), (26073 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (11 / 4 : ℚ), (26679 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (45 / 16 : ℚ), (5457 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (23 / 8 : ℚ), (6973 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (47 / 16 : ℚ), (14249 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (3 : ℚ), (7276 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (49 / 16 : ℚ), (29751 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (25 / 8 : ℚ), (31263 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (51 / 16 : ℚ), (32839 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (13 / 4 : ℚ), (34481 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (53 / 16 : ℚ), (9048 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (27 / 8 : ℚ), (18987 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (55 / 16 : ℚ), (39831 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (7 / 2 : ℚ), (10441 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (57 / 16 : ℚ), (43777 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (29 / 8 : ℚ), (45873 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (59 / 16 : ℚ), (9611 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (15 / 4 : ℚ), (50327 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (61 / 16 : ℚ), (5269 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (31 / 8 : ℚ), (1103 / 2 : ℚ), .directW⟩,
    ⟨16, 6, (63 / 16 : ℚ), (5771 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (4 : ℚ), (30187 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (65 / 16 : ℚ), (31573 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (33 / 8 : ℚ), (16507 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (67 / 16 : ℚ), (69027 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (17 / 4 : ℚ), (36073 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (69 / 16 : ℚ), (75389 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (35 / 8 : ℚ), (39381 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (71 / 16 : ℚ), (20567 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (9 / 2 : ℚ), (17183 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (73 / 16 : ℚ), (22426 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (37 / 8 : ℚ), (23411 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (75 / 16 : ℚ), (97739 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (19 / 4 : ℚ), (20399 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (77 / 16 : ℚ), (21283 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (39 / 8 : ℚ), (11101 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (79 / 16 : ℚ), (23157 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (5 : ℚ), (2415 / 2 : ℚ), .directW⟩,
    ⟨16, 6, (81 / 16 : ℚ), (1259 : ℚ), .directW⟩,
    ⟨16, 6, (41 / 8 : ℚ), (26251 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (83 / 16 : ℚ), (6841 / 5 : ℚ), .directW⟩,
    ⟨16, 6, (21 / 4 : ℚ), (28519 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (85 / 16 : ℚ), (29719 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (43 / 8 : ℚ), (7741 / 5 : ℚ), .directW⟩,
    ⟨16, 6, (87 / 16 : ℚ), (32259 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (11 / 2 : ℚ), (16801 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (6 : ℚ), (11592 / 5 : ℚ), .directW⟩,
    ⟨16, 6, (13 / 2 : ℚ), (63539 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (7 : ℚ), (86553 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (15 / 2 : ℚ), (117303 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (5 / 2 : ℚ), (15349 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (41 / 16 : ℚ), (15733 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (21 / 8 : ℚ), (16117 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (43 / 16 : ℚ), (165 : ℚ), .directW⟩,
    ⟨16, 7, (11 / 4 : ℚ), (4221 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (45 / 16 : ℚ), (4317 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (23 / 8 : ℚ), (4413 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (47 / 16 : ℚ), (3607 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (3 : ℚ), (18419 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (49 / 16 : ℚ), (18803 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (25 / 8 : ℚ), (19187 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (51 / 16 : ℚ), (1957 / 10 : ℚ), .directW⟩,
    ⟨16, 7, (13 / 4 : ℚ), (9977 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (53 / 16 : ℚ), (10169 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (27 / 8 : ℚ), (10361 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (55 / 16 : ℚ), (4221 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (7 / 2 : ℚ), (21489 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (57 / 16 : ℚ), (5491 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (29 / 8 : ℚ), (5754 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (59 / 16 : ℚ), (2411 / 10 : ℚ), .directW⟩,
    ⟨16, 7, (15 / 4 : ℚ), (505 / 2 : ℚ), .directW⟩,
    ⟨16, 7, (61 / 16 : ℚ), (6609 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (31 / 8 : ℚ), (2767 / 10 : ℚ), .directW⟩,
    ⟨16, 7, (63 / 16 : ℚ), (5791 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (4 : ℚ), (30291 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (65 / 16 : ℚ), (15841 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (33 / 8 : ℚ), (8282 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (67 / 16 : ℚ), (34633 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (17 / 4 : ℚ), (18099 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (69 / 16 : ℚ), (1513 / 4 : ℚ), .directW⟩,
    ⟨16, 7, (35 / 8 : ℚ), (39517 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (71 / 16 : ℚ), (10319 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (9 / 2 : ℚ), (21553 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (73 / 16 : ℚ), (45007 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (37 / 8 : ℚ), (11746 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (75 / 16 : ℚ), (49039 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (19 / 4 : ℚ), (25587 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (77 / 16 : ℚ), (53393 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (39 / 8 : ℚ), (55699 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (79 / 16 : ℚ), (11619 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (5 : ℚ), (15146 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (81 / 16 : ℚ), (6317 / 10 : ℚ), .directW⟩,
    ⟨16, 7, (41 / 8 : ℚ), (16464 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (83 / 16 : ℚ), (68647 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (21 / 4 : ℚ), (14309 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (85 / 16 : ℚ), (37277 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (43 / 8 : ℚ), (3884 / 5 : ℚ), .directW⟩,
    ⟨16, 7, (87 / 16 : ℚ), (40463 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (11 / 2 : ℚ), (84297 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (6 : ℚ), (5816 / 5 : ℚ), .directW⟩,
    ⟨16, 7, (13 / 2 : ℚ), (31879 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (7 : ℚ), (21713 / 10 : ℚ), .directW⟩,
    ⟨16, 7, (15 / 2 : ℚ), (29427 / 10 : ℚ), .directW⟩,
    ⟨16, 8, (5 / 2 : ℚ), (4857 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (41 / 16 : ℚ), (9957 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (21 / 8 : ℚ), (102 : ℚ), .directW⟩,
    ⟨16, 8, (43 / 16 : ℚ), (5221 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (11 / 4 : ℚ), (2137 / 20 : ℚ), .directW⟩,
    ⟨16, 8, (45 / 16 : ℚ), (2732 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (23 / 8 : ℚ), (11171 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (47 / 16 : ℚ), (5707 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (3 : ℚ), (11657 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (49 / 16 : ℚ), (119 : ℚ), .directW⟩,
    ⟨16, 8, (25 / 8 : ℚ), (12143 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (51 / 16 : ℚ), (2477 / 20 : ℚ), .directW⟩,
    ⟨16, 8, (13 / 4 : ℚ), (3157 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (53 / 16 : ℚ), (12871 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (27 / 8 : ℚ), (6557 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (55 / 16 : ℚ), (13357 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (7 / 2 : ℚ), (136 : ℚ), .directW⟩,
    ⟨16, 8, (57 / 16 : ℚ), (13843 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (29 / 8 : ℚ), (2817 / 20 : ℚ), .directW⟩,
    ⟨16, 8, (59 / 16 : ℚ), (3582 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (15 / 4 : ℚ), (14571 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (61 / 16 : ℚ), (7407 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (31 / 8 : ℚ), (15057 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (63 / 16 : ℚ), (153 : ℚ), .directW⟩,
    ⟨16, 8, (4 : ℚ), (15543 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (65 / 16 : ℚ), (3974 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (33 / 8 : ℚ), (16621 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (67 / 16 : ℚ), (4344 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (17 / 4 : ℚ), (18161 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (69 / 16 : ℚ), (9489 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (35 / 8 : ℚ), (19827 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (71 / 16 : ℚ), (20709 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (9 / 2 : ℚ), (5407 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (73 / 16 : ℚ), (22581 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (37 / 8 : ℚ), (23573 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (75 / 16 : ℚ), (6151 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (19 / 4 : ℚ), (1027 / 4 : ℚ), .directW⟩,
    ⟨16, 8, (77 / 16 : ℚ), (26789 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (39 / 8 : ℚ), (13973 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (79 / 16 : ℚ), (7287 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (5 : ℚ), (30397 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (81 / 16 : ℚ), (15847 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (41 / 8 : ℚ), (16521 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (83 / 16 : ℚ), (17221 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (21 / 4 : ℚ), (8974 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (85 / 16 : ℚ), (18703 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (43 / 8 : ℚ), (19487 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (87 / 16 : ℚ), (40603 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (11 / 2 : ℚ), (21147 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (6 : ℚ), (29181 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (13 / 2 : ℚ), (3199 / 4 : ℚ), .directW⟩,
    ⟨16, 8, (7 : ℚ), (5447 / 5 : ℚ), .directW⟩,
    ⟨16, 8, (15 / 2 : ℚ), (29529 / 20 : ℚ), .directW⟩,
    ⟨16, 9, (5 / 8 : ℚ), (1787 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (3 / 4 : ℚ), (41 / 2 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (7 / 8 : ℚ), (2333 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (1 : ℚ), (658 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (9 / 8 : ℚ), (589 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (5 / 4 : ℚ), (327 / 10 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (11 / 8 : ℚ), (721 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (3 / 2 : ℚ), (3949 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (25 / 16 : ℚ), (1031 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (13 / 8 : ℚ), (2151 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (27 / 16 : ℚ), (4481 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (7 / 4 : ℚ), (4661 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (29 / 16 : ℚ), (1211 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (15 / 8 : ℚ), (1257 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (31 / 16 : ℚ), (5213 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (2 : ℚ), (5401 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (33 / 16 : ℚ), (5589 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (17 / 8 : ℚ), (5779 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (35 / 16 : ℚ), (597 / 10 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (9 / 4 : ℚ), (6161 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (37 / 16 : ℚ), (1271 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (19 / 8 : ℚ), (6549 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (39 / 16 : ℚ), (1686 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (5 / 2 : ℚ), (6147 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (41 / 16 : ℚ), (6301 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (21 / 8 : ℚ), (1291 / 20 : ℚ), .directW⟩,
    ⟨16, 9, (43 / 16 : ℚ), (6609 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (11 / 4 : ℚ), (3381 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (45 / 16 : ℚ), (1729 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (23 / 8 : ℚ), (707 / 10 : ℚ), .directW⟩,
    ⟨16, 9, (47 / 16 : ℚ), (7223 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (3 : ℚ), (7377 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (49 / 16 : ℚ), (7531 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (25 / 8 : ℚ), (1921 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (51 / 16 : ℚ), (3919 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (13 / 4 : ℚ), (1998 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (53 / 16 : ℚ), (4073 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (27 / 8 : ℚ), (8299 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (55 / 16 : ℚ), (8453 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (7 / 2 : ℚ), (8607 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (57 / 16 : ℚ), (438 / 5 : ℚ), .directW⟩,
    ⟨16, 9, (29 / 8 : ℚ), (4457 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (59 / 16 : ℚ), (2267 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (15 / 4 : ℚ), (9221 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (61 / 16 : ℚ), (375 / 4 : ℚ), .directW⟩,
    ⟨16, 9, (31 / 8 : ℚ), (9529 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (63 / 16 : ℚ), (9683 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (4 : ℚ), (2459 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (65 / 16 : ℚ), (999 / 10 : ℚ), .directW⟩,
    ⟨16, 9, (33 / 8 : ℚ), (2536 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (67 / 16 : ℚ), (10297 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (17 / 4 : ℚ), (10451 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (69 / 16 : ℚ), (2121 / 20 : ℚ), .directW⟩,
    ⟨16, 9, (35 / 8 : ℚ), (5379 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (71 / 16 : ℚ), (2728 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (9 / 2 : ℚ), (5533 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (73 / 16 : ℚ), (1133 / 10 : ℚ), .directW⟩,
    ⟨16, 9, (37 / 8 : ℚ), (11827 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (75 / 16 : ℚ), (3086 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (19 / 4 : ℚ), (6441 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (77 / 16 : ℚ), (13441 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (39 / 8 : ℚ), (14021 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (79 / 16 : ℚ), (3656 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (5 : ℚ), (15251 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (81 / 16 : ℚ), (7951 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (41 / 8 : ℚ), (8289 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (83 / 16 : ℚ), (864 / 5 : ℚ), .directW⟩,
    ⟨16, 9, (21 / 4 : ℚ), (1801 / 10 : ℚ), .directW⟩,
    ⟨16, 9, (85 / 16 : ℚ), (4692 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (43 / 8 : ℚ), (9777 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (87 / 16 : ℚ), (5093 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (11 / 2 : ℚ), (1061 / 5 : ℚ), .directW⟩,
    ⟨16, 9, (6 : ℚ), (14641 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (13 / 2 : ℚ), (20063 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (7 : ℚ), (2733 / 5 : ℚ), .directW⟩,
    ⟨16, 9, (15 / 2 : ℚ), (74079 / 100 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
