module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 14..14)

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

def botGrid_14_c1 : List GridPt := [
    ⟨61, 2048, 1, 2, 1, 1⟩,
    ⟨91, 2048, 1, 2, 1, 1⟩,
    ⟨219, 4096, 1, 2, 1, 1⟩,
    ⟨245, 4096, 1, 2, 1, 1⟩,
    ⟨263, 4096, 1, 2, 1, 1⟩,
    ⟨139, 2048, 1, 2, 1, 1⟩,
    ⟨289, 4096, 1, 2, 1, 1⟩,
    ⟨299, 4096, 1, 2, 1, 1⟩,
    ⟨307, 4096, 1, 2, 1, 1⟩,
    ⟨157, 2048, 1, 2, 1, 1⟩,
    ⟨5, 64, 1, 2, 1, 1⟩,
    ⟨325, 4096, 1, 2, 1, 1⟩,
    ⟨165, 2048, 1, 2, 1, 1⟩,
    ⟨335, 4096, 1, 2, 1, 1⟩,
    ⟨339, 4096, 1, 2, 1, 1⟩,
    ⟨171, 2048, 1, 2, 1, 1⟩,
    ⟨173, 2048, 1, 2, 1, 1⟩,
    ⟨349, 4096, 1, 2, 1, 1⟩,
    ⟨11, 128, 1, 2, 1, 1⟩,
    ⟨355, 4096, 1, 2, 1, 1⟩,
    ⟨179, 2048, 1, 2, 1, 1⟩,
    ⟨45, 512, 1, 2, 1, 1⟩,
    ⟨363, 4096, 1, 2, 1, 1⟩,
    ⟨365, 4096, 1, 2, 1, 1⟩,
    ⟨23, 256, 1, 2, 1, 1⟩,
    ⟨185, 2048, 1, 2, 1, 1⟩,
    ⟨93, 1024, 1, 2, 1, 1⟩,
    ⟨375, 4096, 1, 2, 1, 1⟩,
    ⟨377, 4096, 1, 2, 1, 1⟩,
    ⟨379, 4096, 1, 2, 1, 1⟩,
    ⟨381, 4096, 1, 2, 1, 1⟩,
    ⟨3, 32, 1, 2, 1, 1⟩,
    ⟨193, 2048, 1, 2, 1, 1⟩,
    ⟨97, 1024, 1, 2, 1, 1⟩,
    ⟨391, 4096, 1, 2, 1, 1⟩,
    ⟨393, 4096, 1, 2, 1, 1⟩,
    ⟨99, 1024, 1, 2, 1, 1⟩,
    ⟨399, 4096, 1, 2, 1, 1⟩,
    ⟨401, 4096, 1, 2, 1, 1⟩,
    ⟨101, 1024, 1, 2, 1, 1⟩,
    ⟨407, 4096, 1, 2, 1, 1⟩,
    ⟨411, 4096, 1, 2, 1, 1⟩,
    ⟨207, 2048, 1, 2, 1, 1⟩,
    ⟨209, 2048, 1, 2, 1, 1⟩,
    ⟨211, 2048, 1, 2, 1, 1⟩,
    ⟨213, 2048, 1, 2, 1, 1⟩,
    ⟨431, 4096, 1, 2, 1, 1⟩,
    ⟨109, 1024, 1, 2, 1, 1⟩,
    ⟨221, 2048, 1, 2, 1, 1⟩,
    ⟨449, 4096, 1, 2, 1, 1⟩,
    ⟨457, 4096, 1, 2, 1, 1⟩,
    ⟨233, 2048, 1, 2, 1, 1⟩,
    ⟨119, 1024, 1, 2, 1, 1⟩,
    ⟨489, 4096, 1, 2, 1, 1⟩,
    ⟨63, 512, 1, 2, 1, 1⟩,
    ⟨523, 4096, 1, 2, 1, 1⟩,
    ⟨549, 4096, 1, 2, 1, 1⟩,
    ⟨291, 2048, 1, 2, 1, 1⟩,
    ⟨631, 4096, 1, 2, 1, 1⟩,
    ⟨11, 64, 1, 2, 1, 1⟩,
    ⟨827, 4096, 1, 2, 1, 1⟩,
    ⟨1069, 4096, 1, 2, 1, 1⟩,
    ⟨839, 2048, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_14_c1 : checkBotGridOk 14 1 1 20637 12500 botGrid_14_c1 = true := by
  decide +kernel

def botGrid_14_copt : List GridPt := [
    ⟨33, 1024, 1, 1000, 50021, 50000⟩,
    ⟨101, 2048, 9, 4000, 25023, 25000⟩,
    ⟨249, 4096, 7, 2000, 6259, 6250⟩,
    ⟨285, 4096, 9, 2000, 12523, 12500⟩,
    ⟨315, 4096, 21, 4000, 50107, 50000⟩,
    ⟨171, 2048, 1, 160, 50127, 50000⟩,
    ⟨183, 2048, 7, 1000, 50143, 50000⟩,
    ⟨391, 4096, 31, 4000, 25079, 25000⟩,
    ⟨415, 4096, 7, 800, 25089, 25000⟩,
    ⟨441, 4096, 39, 4000, 50199, 50000⟩,
    ⟨235, 2048, 11, 1000, 3139, 3125⟩,
    ⟨503, 4096, 1, 80, 10051, 10000⟩,
    ⟨543, 4096, 57, 4000, 5029, 5000⟩,
    ⟨297, 2048, 67, 4000, 50341, 50000⟩,
    ⟨331, 2048, 81, 4000, 50413, 50000⟩,
    ⟨759, 4096, 103, 4000, 2021, 2000⟩,
    ⟨455, 2048, 71, 2000, 2029, 2000⟩,
    ⟨1165, 4096, 109, 2000, 25559, 25000⟩,
    ⟨813, 2048, 193, 2000, 12999, 12500⟩,
    ⟨605, 1024, 381, 2000, 3376, 3125⟩,
    ⟨3401, 4096, 7, 20, 7203, 6250⟩,
    ⟨3987, 4096, 237, 500, 15149, 12500⟩,
    ⟨4093, 4096, 999, 2000, 2449, 2000⟩,
    ⟨4095, 4096, 1, 2, 30619, 25000⟩,
    ⟨1, 1, 1, 2, 30619, 25000⟩
  ]

theorem botGridOk_14_copt : checkBotGridOk 14 3 2 81619 50000 botGrid_14_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_14_r3_w11_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7063 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (7063 / 20 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 939) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w23_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18507 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (18507 / 50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 6151) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w3_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9684 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (9684 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 25749) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w25_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40477 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (40477 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 13453) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w13_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10559 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (10559 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1123) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w27_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44011 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (44011 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 5851) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w7_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11451 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (11451 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 30447) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w29_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11904 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (11904 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 31651) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w15_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2472 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (2472 / 5 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 2054) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w31_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51277 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (51277 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 6817) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w2_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((13429 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (13429 / 25 : ℚ))
    (R_lo_num := 18371) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w33_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11363 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (11363 / 20 : ℚ))
    (R_lo_num := 9421) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w17_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3002 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (3002 / 5 : ℚ))
    (R_lo_num := 9663) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w35_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15848 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (15848 / 25 : ℚ))
    (R_lo_num := 9911) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w9_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33439 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (33439 / 50 : ℚ))
    (R_lo_num := 20331) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w37_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70497 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (70497 / 100 : ℚ))
    (R_lo_num := 5213) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w19_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((74263 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (74263 / 100 : ℚ))
    (R_lo_num := 5347) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w39_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7817 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (7817 / 10 : ℚ))
    (R_lo_num := 1371) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20559 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (20559 / 25 : ℚ))
    (R_lo_num := 9) (R_lo_den := 4)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43227 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (43227 / 50 : ℚ))
    (R_lo_num := 23077) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45417 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (45417 / 50 : ℚ))
    (R_lo_num := 23669) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47693 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (47693 / 50 : ℚ))
    (R_lo_num := 24277) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20021 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (20021 / 20 : ℚ))
    (R_lo_num := 249) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10501 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (10501 / 10 : ℚ))
    (R_lo_num := 25539) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22019 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (22019 / 20 : ℚ))
    (R_lo_num := 13097) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5769 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (5769 / 5 : ℚ))
    (R_lo_num := 26867) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((24171 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (24171 / 20 : ℚ))
    (R_lo_num := 6889) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25309 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (25309 / 20 : ℚ))
    (R_lo_num := 3533) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6622 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (6622 / 5 : ℚ))
    (R_lo_num := 28989) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27711 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (27711 / 20 : ℚ))
    (R_lo_num := 29733) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1449 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1449 : ℚ))
    (R_lo_num := 1906) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6059 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (6059 / 4 : ℚ))
    (R_lo_num := 31279) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31659 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (31659 / 20 : ℚ))
    (R_lo_num := 16041) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33073 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (33073 / 20 : ℚ))
    (R_lo_num := 6581) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34539 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (34539 / 20 : ℚ))
    (R_lo_num := 27) (R_lo_den := 8)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18029 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (18029 / 10 : ℚ))
    (R_lo_num := 4327) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9408 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (9408 / 5 : ℚ))
    (R_lo_num := 2219) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39263 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (39263 / 20 : ℚ))
    (R_lo_num := 7283) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40953 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (40953 / 20 : ℚ))
    (R_lo_num := 747) (R_lo_den := 200)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8541 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (8541 / 4 : ℚ))
    (R_lo_num := 38309) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44519 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (44519 / 20 : ℚ))
    (R_lo_num := 9823) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46397 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (46397 / 20 : ℚ))
    (R_lo_num := 403) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((12086 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (12086 / 5 : ℚ))
    (R_lo_num := 8267) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2518 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (2518 : ℚ))
    (R_lo_num := 10599) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52447 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (52447 / 20 : ℚ))
    (R_lo_num := 10871) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13652 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (13652 / 5 : ℚ))
    (R_lo_num := 223) (R_lo_den := 50)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11369 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (11369 / 4 : ℚ))
    (R_lo_num := 2859) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59161 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (59161 / 20 : ℚ))
    (R_lo_num := 23459) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3078 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (3078 : ℚ))
    (R_lo_num := 48123) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32021 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (32021 / 10 : ℚ))
    (R_lo_num := 24679) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((66611 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (66611 / 20 : ℚ))
    (R_lo_num := 81) (R_lo_den := 16)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((18129 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (18129 / 4 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6106 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (6106 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((40791 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (40791 / 5 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((216487 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (216487 / 20 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w27_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13329 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (13329 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 5851) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w7_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6936 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (6936 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 30447) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w29_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28841 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (28841 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 31651) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w15_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14973 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (14973 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 2054) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w31_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31059 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (31059 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 6817) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w2_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((32181 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (32181 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 35317) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w33_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33311 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (33311 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 36557) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w17_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34447 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (34447 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 37803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w35_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35591 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (35591 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 39059) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w9_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36741 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (36741 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 40321) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w37_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9474 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (9474 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 10397) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w19_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39059 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (39059 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 2679) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w39_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20113 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (20113 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 8829) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((41133 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (41133 / 100 : ℚ))
    (R_lo_num := 9) (R_lo_den := 4)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43243 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (43243 / 100 : ℚ))
    (R_lo_num := 23077) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22717 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (22717 / 50 : ℚ))
    (R_lo_num := 23669) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47711 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (47711 / 100 : ℚ))
    (R_lo_num := 24277) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((50073 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (50073 / 100 : ℚ))
    (R_lo_num := 249) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2101 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2101 / 4 : ℚ))
    (R_lo_num := 25539) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5507 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5507 / 10 : ℚ))
    (R_lo_num := 13097) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14428 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (14428 / 25 : ℚ))
    (R_lo_num := 26867) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15113 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15113 / 25 : ℚ))
    (R_lo_num := 6889) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((63297 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (63297 / 100 : ℚ))
    (R_lo_num := 3533) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13249 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (13249 / 20 : ℚ))
    (R_lo_num := 28989) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13861 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (13861 / 20 : ℚ))
    (R_lo_num := 29733) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((72477 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (72477 / 100 : ℚ))
    (R_lo_num := 1906) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((75767 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (75767 / 100 : ℚ))
    (R_lo_num := 31279) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((79179 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (79179 / 100 : ℚ))
    (R_lo_num := 16041) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41357 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (41357 / 50 : ℚ))
    (R_lo_num := 6581) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4319 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (4319 / 5 : ℚ))
    (R_lo_num := 27) (R_lo_den := 8)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((90179 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (90179 / 100 : ℚ))
    (R_lo_num := 4327) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18823 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (18823 / 20 : ℚ))
    (R_lo_num := 2219) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((49097 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (49097 / 50 : ℚ))
    (R_lo_num := 7283) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5121 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5121 / 5 : ℚ))
    (R_lo_num := 747) (R_lo_den := 200)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1068 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1068 : ℚ))
    (R_lo_num := 38309) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5567 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5567 / 5 : ℚ))
    (R_lo_num := 9823) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23207 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (23207 / 20 : ℚ))
    (R_lo_num := 403) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((24181 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (24181 / 20 : ℚ))
    (R_lo_num := 8267) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25189 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (25189 / 20 : ℚ))
    (R_lo_num := 10599) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26233 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (26233 / 20 : ℚ))
    (R_lo_num := 10871) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13657 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (13657 / 10 : ℚ))
    (R_lo_num := 223) (R_lo_den := 50)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28433 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (28433 / 20 : ℚ))
    (R_lo_num := 2859) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7398 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (7398 / 5 : ℚ))
    (R_lo_num := 23459) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30791 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (30791 / 20 : ℚ))
    (R_lo_num := 48123) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32033 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (32033 / 20 : ℚ))
    (R_lo_num := 24679) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16659 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (16659 / 10 : ℚ))
    (R_lo_num := 81) (R_lo_den := 16)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((45339 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (45339 / 20 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((61083 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (61083 / 20 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((20403 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (20403 / 5 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r4_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27071 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (27071 / 5 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w17_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4173 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (4173 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 37803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w35_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10779 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (10779 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 39059) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w9_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11127 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (11127 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 40321) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w37_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11477 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (11477 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 10397) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w19_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11829 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (11829 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 2679) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w39_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4873 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (4873 / 20 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 8829) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1139 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1139 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((467 / 2 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (467 / 2 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23919 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (23919 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24489 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (24489 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12529 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (12529 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6568 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (6568 / 25 : ℚ))
    (R_lo_num := 25539) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5509 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5509 / 20 : ℚ))
    (R_lo_num := 13097) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28867 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (28867 / 100 : ℚ))
    (R_lo_num := 26867) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((30237 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (30237 / 100 : ℚ))
    (R_lo_num := 6889) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1583 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1583 / 5 : ℚ))
    (R_lo_num := 3533) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6627 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (6627 / 20 : ℚ))
    (R_lo_num := 28989) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6933 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (6933 / 20 : ℚ))
    (R_lo_num := 29733) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9063 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (9063 / 25 : ℚ))
    (R_lo_num := 1906) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18949 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (18949 / 50 : ℚ))
    (R_lo_num := 31279) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9901 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (9901 / 25 : ℚ))
    (R_lo_num := 16041) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10343 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (10343 / 25 : ℚ))
    (R_lo_num := 6581) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21603 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21603 / 50 : ℚ))
    (R_lo_num := 27) (R_lo_den := 8)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22553 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (22553 / 50 : ℚ))
    (R_lo_num := 4327) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1883 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (1883 / 4 : ℚ))
    (R_lo_num := 2219) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9823 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (9823 / 20 : ℚ))
    (R_lo_num := 7283) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5123 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5123 / 10 : ℚ))
    (R_lo_num := 747) (R_lo_den := 200)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53421 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (53421 / 100 : ℚ))
    (R_lo_num := 38309) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5569 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5569 / 10 : ℚ))
    (R_lo_num := 9823) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2902 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2902 / 5 : ℚ))
    (R_lo_num := 403) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15119 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15119 / 25 : ℚ))
    (R_lo_num := 8267) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31499 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (31499 / 50 : ℚ))
    (R_lo_num := 10599) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16402 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (16402 / 25 : ℚ))
    (R_lo_num := 10871) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17078 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (17078 / 25 : ℚ))
    (R_lo_num := 223) (R_lo_den := 50)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7111 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (7111 / 10 : ℚ))
    (R_lo_num := 2859) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((74007 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (74007 / 100 : ℚ))
    (R_lo_num := 23459) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19252 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (19252 / 25 : ℚ))
    (R_lo_num := 48123) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((80113 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (80113 / 100 : ℚ))
    (R_lo_num := 24679) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((83327 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (83327 / 100 : ℚ))
    (R_lo_num := 81) (R_lo_den := 16)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((11339 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (11339 / 10 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30553 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (30553 / 20 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((40821 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (40821 / 20 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27081 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (27081 / 10 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6899 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (6899 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14143 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (14143 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3622 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3622 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14833 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (14833 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7589 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (7589 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15523 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (15523 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3967 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3967 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16213 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (16213 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((8279 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (8279 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16903 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (16903 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4312 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (4312 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17593 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (17593 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4533 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (4533 / 25 : ℚ))
    (R_lo_num := 1906) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4739 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (4739 / 25 : ℚ))
    (R_lo_num := 31279) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19809 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (19809 / 100 : ℚ))
    (R_lo_num := 16041) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10347 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (10347 / 50 : ℚ))
    (R_lo_num := 6581) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21611 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21611 / 100 : ℚ))
    (R_lo_num := 27) (R_lo_den := 8)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22561 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (22561 / 100 : ℚ))
    (R_lo_num := 4327) (R_lo_den := 1250)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11773 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (11773 / 50 : ℚ))
    (R_lo_num := 2219) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24567 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (24567 / 100 : ℚ))
    (R_lo_num := 7283) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6406 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6406 / 25 : ℚ))
    (R_lo_num := 747) (R_lo_den := 200)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1336 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1336 / 5 : ℚ))
    (R_lo_num := 38309) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5571 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5571 / 20 : ℚ))
    (R_lo_num := 9823) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29031 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (29031 / 100 : ℚ))
    (R_lo_num := 403) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((30249 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (30249 / 100 : ℚ))
    (R_lo_num := 8267) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3151 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (3151 / 10 : ℚ))
    (R_lo_num := 10599) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8204 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (8204 / 25 : ℚ))
    (R_lo_num := 10871) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8542 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (8542 / 25 : ℚ))
    (R_lo_num := 223) (R_lo_den := 50)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8892 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (8892 / 25 : ℚ))
    (R_lo_num := 2859) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37017 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (37017 / 100 : ℚ))
    (R_lo_num := 23459) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19259 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (19259 / 50 : ℚ))
    (R_lo_num := 48123) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40071 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (40071 / 100 : ℚ))
    (R_lo_num := 24679) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((41679 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (41679 / 100 : ℚ))
    (R_lo_num := 81) (R_lo_den := 16)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((56717 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (56717 / 100 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((76411 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (76411 / 100 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10209 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10209 / 10 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27091 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (27091 / 20 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8357 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (8357 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4283 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (4283 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((351 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (351 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2246 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2246 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9193 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (9193 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4701 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (4701 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9611 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (9611 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((491 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (491 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10029 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (10029 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5119 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (5119 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10447 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (10447 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2664 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2664 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2173 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2173 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5537 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (5537 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11283 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (11283 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2873 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (2873 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11701 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (11701 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11909 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (11909 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6059 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (6059 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12327 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (12327 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12817 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (12817 / 100 : ℚ))
    (R_lo_num := 747) (R_lo_den := 200)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2673 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (2673 / 20 : ℚ))
    (R_lo_num := 38309) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13933 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (13933 / 100 : ℚ))
    (R_lo_num := 9823) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14521 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (14521 / 100 : ℚ))
    (R_lo_num := 403) (R_lo_den := 100)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1513 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1513 / 10 : ℚ))
    (R_lo_num := 8267) (R_lo_den := 2000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15761 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (15761 / 100 : ℚ))
    (R_lo_num := 10599) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8207 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (8207 / 50 : ℚ))
    (R_lo_num := 10871) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1709 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1709 / 10 : ℚ))
    (R_lo_num := 223) (R_lo_den := 50)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1779 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (1779 / 10 : ℚ))
    (R_lo_num := 2859) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3703 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (3703 / 20 : ℚ))
    (R_lo_num := 23459) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9633 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (9633 / 50 : ℚ))
    (R_lo_num := 48123) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20043 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (20043 / 100 : ℚ))
    (R_lo_num := 24679) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20847 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (20847 / 100 : ℚ))
    (R_lo_num := 81) (R_lo_den := 16)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((28369 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (28369 / 100 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1911 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1911 / 5 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10213 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10213 / 20 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33877 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (33877 / 50 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2531 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2531 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1297 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1297 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1063 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1063 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2721 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2721 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1392 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1392 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1139 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (1139 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5821 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5821 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1487 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1487 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3037 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3037 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6201 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (6201 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1582 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (1582 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3227 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (3227 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6581 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6581 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6707 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (6707 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3417 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (3417 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((348 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (348 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7087 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (7087 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7213 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (7213 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((367 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (367 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7467 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (7467 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7593 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7593 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((386 / 5 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (386 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3923 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (3923 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7973 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (7973 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8099 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8099 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4113 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (4113 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8353 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (8353 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2137 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (2137 / 25 : ℚ))
    (R_lo_num := 223) (R_lo_den := 50)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4449 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (4449 / 50 : ℚ))
    (R_lo_num := 2859) (R_lo_den := 625)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9261 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (9261 / 100 : ℚ))
    (R_lo_num := 23459) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2409 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2409 / 25 : ℚ))
    (R_lo_num := 48123) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((401 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (401 / 4 : ℚ))
    (R_lo_num := 24679) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10427 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (10427 / 100 : ℚ))
    (R_lo_num := 81) (R_lo_den := 16)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1419 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1419 / 10 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19117 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (19117 / 100 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((12771 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (12771 / 50 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33889 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (33889 / 100 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1533 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1533 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w41_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3143 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (3143 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3219 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3219 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w43_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((824 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (824 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((843 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (843 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w45_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3449 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (3449 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1763 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1763 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w47_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1801 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1801 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3679 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3679 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w49_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((939 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (939 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w25_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((958 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (958 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w51_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3909 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (3909 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1993 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1993 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w53_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2031 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2031 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w27_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4139 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (4139 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w55_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1054 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (1054 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1073 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1073 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w57_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4369 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (4369 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w29_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2223 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (2223 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w59_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2261 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (2261 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4599 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (4599 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w61_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1169 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1169 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w31_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1188 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1188 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w63_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4829 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (4829 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2453 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2453 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w65_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2491 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (2491 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w33_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5059 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (5059 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w67_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1284 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1284 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w17_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1303 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (1303 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w69_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5289 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (5289 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w35_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2683 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2683 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w71_16 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2721 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (2721 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5519 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5519 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w5_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((7097 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (7097 / 100 : ℚ))
    (R_lo_num := 31001) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w11_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4781 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (4781 / 50 : ℚ))
    (R_lo_num := 75937) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w6_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((511 / 4 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (511 / 4 : ℚ))
    (R_lo_num := 23251) (R_lo_den := 2500)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w13_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16951 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (16951 / 100 : ℚ))
    (R_lo_num := 56953) (R_lo_den := 5000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low14 : List SchurWEntry := [
    ⟨14, 3, (11 / 8 : ℚ), (7063 / 20 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (23 / 16 : ℚ), (18507 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (3 / 2 : ℚ), (9684 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (25 / 16 : ℚ), (40477 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (13 / 8 : ℚ), (10559 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (27 / 16 : ℚ), (44011 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (7 / 4 : ℚ), (11451 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (29 / 16 : ℚ), (11904 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (15 / 8 : ℚ), (2472 / 5 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (31 / 16 : ℚ), (51277 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (2 : ℚ), (13429 / 25 : ℚ), .directW⟩,
    ⟨14, 3, (33 / 16 : ℚ), (11363 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (17 / 8 : ℚ), (3002 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (35 / 16 : ℚ), (15848 / 25 : ℚ), .directW⟩,
    ⟨14, 3, (9 / 4 : ℚ), (33439 / 50 : ℚ), .directW⟩,
    ⟨14, 3, (37 / 16 : ℚ), (70497 / 100 : ℚ), .directW⟩,
    ⟨14, 3, (19 / 8 : ℚ), (74263 / 100 : ℚ), .directW⟩,
    ⟨14, 3, (39 / 16 : ℚ), (7817 / 10 : ℚ), .directW⟩,
    ⟨14, 3, (5 / 2 : ℚ), (20559 / 25 : ℚ), .directW⟩,
    ⟨14, 3, (41 / 16 : ℚ), (43227 / 50 : ℚ), .directW⟩,
    ⟨14, 3, (21 / 8 : ℚ), (45417 / 50 : ℚ), .directW⟩,
    ⟨14, 3, (43 / 16 : ℚ), (47693 / 50 : ℚ), .directW⟩,
    ⟨14, 3, (11 / 4 : ℚ), (20021 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (45 / 16 : ℚ), (10501 / 10 : ℚ), .directW⟩,
    ⟨14, 3, (23 / 8 : ℚ), (22019 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (47 / 16 : ℚ), (5769 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (3 : ℚ), (24171 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (49 / 16 : ℚ), (25309 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (25 / 8 : ℚ), (6622 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (51 / 16 : ℚ), (27711 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (13 / 4 : ℚ), (1449 : ℚ), .directW⟩,
    ⟨14, 3, (53 / 16 : ℚ), (6059 / 4 : ℚ), .directW⟩,
    ⟨14, 3, (27 / 8 : ℚ), (31659 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (55 / 16 : ℚ), (33073 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (7 / 2 : ℚ), (34539 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (57 / 16 : ℚ), (18029 / 10 : ℚ), .directW⟩,
    ⟨14, 3, (29 / 8 : ℚ), (9408 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (59 / 16 : ℚ), (39263 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (15 / 4 : ℚ), (40953 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (61 / 16 : ℚ), (8541 / 4 : ℚ), .directW⟩,
    ⟨14, 3, (31 / 8 : ℚ), (44519 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (63 / 16 : ℚ), (46397 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (4 : ℚ), (12086 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (65 / 16 : ℚ), (2518 : ℚ), .directW⟩,
    ⟨14, 3, (33 / 8 : ℚ), (52447 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (67 / 16 : ℚ), (13652 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (17 / 4 : ℚ), (11369 / 4 : ℚ), .directW⟩,
    ⟨14, 3, (69 / 16 : ℚ), (59161 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (35 / 8 : ℚ), (3078 : ℚ), .directW⟩,
    ⟨14, 3, (71 / 16 : ℚ), (32021 / 10 : ℚ), .directW⟩,
    ⟨14, 3, (9 / 2 : ℚ), (66611 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (5 : ℚ), (18129 / 4 : ℚ), .directW⟩,
    ⟨14, 3, (11 / 2 : ℚ), (6106 : ℚ), .directW⟩,
    ⟨14, 3, (6 : ℚ), (40791 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (13 / 2 : ℚ), (216487 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (27 / 16 : ℚ), (13329 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (7 / 4 : ℚ), (6936 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (29 / 16 : ℚ), (28841 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (15 / 8 : ℚ), (14973 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (31 / 16 : ℚ), (31059 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (2 : ℚ), (32181 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (33 / 16 : ℚ), (33311 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (17 / 8 : ℚ), (34447 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (35 / 16 : ℚ), (35591 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (9 / 4 : ℚ), (36741 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (37 / 16 : ℚ), (9474 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (19 / 8 : ℚ), (39059 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (39 / 16 : ℚ), (20113 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (5 / 2 : ℚ), (41133 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (41 / 16 : ℚ), (43243 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (21 / 8 : ℚ), (22717 / 50 : ℚ), .directW⟩,
    ⟨14, 4, (43 / 16 : ℚ), (47711 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (11 / 4 : ℚ), (50073 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (45 / 16 : ℚ), (2101 / 4 : ℚ), .directW⟩,
    ⟨14, 4, (23 / 8 : ℚ), (5507 / 10 : ℚ), .directW⟩,
    ⟨14, 4, (47 / 16 : ℚ), (14428 / 25 : ℚ), .directW⟩,
    ⟨14, 4, (3 : ℚ), (15113 / 25 : ℚ), .directW⟩,
    ⟨14, 4, (49 / 16 : ℚ), (63297 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (25 / 8 : ℚ), (13249 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (51 / 16 : ℚ), (13861 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (13 / 4 : ℚ), (72477 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (53 / 16 : ℚ), (75767 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (27 / 8 : ℚ), (79179 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (55 / 16 : ℚ), (41357 / 50 : ℚ), .directW⟩,
    ⟨14, 4, (7 / 2 : ℚ), (4319 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (57 / 16 : ℚ), (90179 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (29 / 8 : ℚ), (18823 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (59 / 16 : ℚ), (49097 / 50 : ℚ), .directW⟩,
    ⟨14, 4, (15 / 4 : ℚ), (5121 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (61 / 16 : ℚ), (1068 : ℚ), .directW⟩,
    ⟨14, 4, (31 / 8 : ℚ), (5567 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (63 / 16 : ℚ), (23207 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (4 : ℚ), (24181 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (65 / 16 : ℚ), (25189 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (33 / 8 : ℚ), (26233 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (67 / 16 : ℚ), (13657 / 10 : ℚ), .directW⟩,
    ⟨14, 4, (17 / 4 : ℚ), (28433 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (69 / 16 : ℚ), (7398 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (35 / 8 : ℚ), (30791 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (71 / 16 : ℚ), (32033 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (9 / 2 : ℚ), (16659 / 10 : ℚ), .directW⟩,
    ⟨14, 4, (5 : ℚ), (45339 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (11 / 2 : ℚ), (61083 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (6 : ℚ), (20403 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (13 / 2 : ℚ), (27071 / 5 : ℚ), .directW⟩,
    ⟨14, 5, (17 / 8 : ℚ), (4173 / 20 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (35 / 16 : ℚ), (10779 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (9 / 4 : ℚ), (11127 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (37 / 16 : ℚ), (11477 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (19 / 8 : ℚ), (11829 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (39 / 16 : ℚ), (4873 / 20 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (5 / 2 : ℚ), (1139 / 5 : ℚ), .directW⟩,
    ⟨14, 5, (41 / 16 : ℚ), (467 / 2 : ℚ), .directW⟩,
    ⟨14, 5, (21 / 8 : ℚ), (23919 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (43 / 16 : ℚ), (24489 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (11 / 4 : ℚ), (12529 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (45 / 16 : ℚ), (6568 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (23 / 8 : ℚ), (5509 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (47 / 16 : ℚ), (28867 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (3 : ℚ), (30237 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (49 / 16 : ℚ), (1583 / 5 : ℚ), .directW⟩,
    ⟨14, 5, (25 / 8 : ℚ), (6627 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (51 / 16 : ℚ), (6933 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (13 / 4 : ℚ), (9063 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (53 / 16 : ℚ), (18949 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (27 / 8 : ℚ), (9901 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (55 / 16 : ℚ), (10343 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (7 / 2 : ℚ), (21603 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (57 / 16 : ℚ), (22553 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (29 / 8 : ℚ), (1883 / 4 : ℚ), .directW⟩,
    ⟨14, 5, (59 / 16 : ℚ), (9823 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (15 / 4 : ℚ), (5123 / 10 : ℚ), .directW⟩,
    ⟨14, 5, (61 / 16 : ℚ), (53421 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (31 / 8 : ℚ), (5569 / 10 : ℚ), .directW⟩,
    ⟨14, 5, (63 / 16 : ℚ), (2902 / 5 : ℚ), .directW⟩,
    ⟨14, 5, (4 : ℚ), (15119 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (65 / 16 : ℚ), (31499 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (33 / 8 : ℚ), (16402 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (67 / 16 : ℚ), (17078 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (17 / 4 : ℚ), (7111 / 10 : ℚ), .directW⟩,
    ⟨14, 5, (69 / 16 : ℚ), (74007 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (35 / 8 : ℚ), (19252 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (71 / 16 : ℚ), (80113 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (9 / 2 : ℚ), (83327 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (5 : ℚ), (11339 / 10 : ℚ), .directW⟩,
    ⟨14, 5, (11 / 2 : ℚ), (30553 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (6 : ℚ), (40821 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (13 / 2 : ℚ), (27081 / 10 : ℚ), .directW⟩,
    ⟨14, 6, (5 / 2 : ℚ), (6899 / 50 : ℚ), .directW⟩,
    ⟨14, 6, (41 / 16 : ℚ), (14143 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (21 / 8 : ℚ), (3622 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (43 / 16 : ℚ), (14833 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (11 / 4 : ℚ), (7589 / 50 : ℚ), .directW⟩,
    ⟨14, 6, (45 / 16 : ℚ), (15523 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (23 / 8 : ℚ), (3967 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (47 / 16 : ℚ), (16213 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (3 : ℚ), (8279 / 50 : ℚ), .directW⟩,
    ⟨14, 6, (49 / 16 : ℚ), (16903 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (25 / 8 : ℚ), (4312 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (51 / 16 : ℚ), (17593 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (13 / 4 : ℚ), (4533 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (53 / 16 : ℚ), (4739 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (27 / 8 : ℚ), (19809 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (55 / 16 : ℚ), (10347 / 50 : ℚ), .directW⟩,
    ⟨14, 6, (7 / 2 : ℚ), (21611 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (57 / 16 : ℚ), (22561 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (29 / 8 : ℚ), (11773 / 50 : ℚ), .directW⟩,
    ⟨14, 6, (59 / 16 : ℚ), (24567 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (15 / 4 : ℚ), (6406 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (61 / 16 : ℚ), (1336 / 5 : ℚ), .directW⟩,
    ⟨14, 6, (31 / 8 : ℚ), (5571 / 20 : ℚ), .directW⟩,
    ⟨14, 6, (63 / 16 : ℚ), (29031 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (4 : ℚ), (30249 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (65 / 16 : ℚ), (3151 / 10 : ℚ), .directW⟩,
    ⟨14, 6, (33 / 8 : ℚ), (8204 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (67 / 16 : ℚ), (8542 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (17 / 4 : ℚ), (8892 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (69 / 16 : ℚ), (37017 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (35 / 8 : ℚ), (19259 / 50 : ℚ), .directW⟩,
    ⟨14, 6, (71 / 16 : ℚ), (40071 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (9 / 2 : ℚ), (41679 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (5 : ℚ), (56717 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (11 / 2 : ℚ), (76411 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (6 : ℚ), (10209 / 10 : ℚ), .directW⟩,
    ⟨14, 6, (13 / 2 : ℚ), (27091 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (5 / 2 : ℚ), (8357 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (41 / 16 : ℚ), (4283 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (21 / 8 : ℚ), (351 / 4 : ℚ), .directW⟩,
    ⟨14, 7, (43 / 16 : ℚ), (2246 / 25 : ℚ), .directW⟩,
    ⟨14, 7, (11 / 4 : ℚ), (9193 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (45 / 16 : ℚ), (4701 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (23 / 8 : ℚ), (9611 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (47 / 16 : ℚ), (491 / 5 : ℚ), .directW⟩,
    ⟨14, 7, (3 : ℚ), (10029 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (49 / 16 : ℚ), (5119 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (25 / 8 : ℚ), (10447 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (51 / 16 : ℚ), (2664 / 25 : ℚ), .directW⟩,
    ⟨14, 7, (13 / 4 : ℚ), (2173 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (53 / 16 : ℚ), (5537 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (27 / 8 : ℚ), (11283 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (55 / 16 : ℚ), (2873 / 25 : ℚ), .directW⟩,
    ⟨14, 7, (7 / 2 : ℚ), (11701 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (57 / 16 : ℚ), (11909 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (29 / 8 : ℚ), (6059 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (59 / 16 : ℚ), (12327 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (15 / 4 : ℚ), (12817 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (61 / 16 : ℚ), (2673 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (31 / 8 : ℚ), (13933 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (63 / 16 : ℚ), (14521 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (4 : ℚ), (1513 / 10 : ℚ), .directW⟩,
    ⟨14, 7, (65 / 16 : ℚ), (15761 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (33 / 8 : ℚ), (8207 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (67 / 16 : ℚ), (1709 / 10 : ℚ), .directW⟩,
    ⟨14, 7, (17 / 4 : ℚ), (1779 / 10 : ℚ), .directW⟩,
    ⟨14, 7, (69 / 16 : ℚ), (3703 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (35 / 8 : ℚ), (9633 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (71 / 16 : ℚ), (20043 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (9 / 2 : ℚ), (20847 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (5 : ℚ), (28369 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (11 / 2 : ℚ), (1911 / 5 : ℚ), .directW⟩,
    ⟨14, 7, (6 : ℚ), (10213 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (13 / 2 : ℚ), (33877 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (5 / 2 : ℚ), (2531 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (41 / 16 : ℚ), (1297 / 25 : ℚ), .directW⟩,
    ⟨14, 8, (21 / 8 : ℚ), (1063 / 20 : ℚ), .directW⟩,
    ⟨14, 8, (43 / 16 : ℚ), (2721 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (11 / 4 : ℚ), (1392 / 25 : ℚ), .directW⟩,
    ⟨14, 8, (45 / 16 : ℚ), (1139 / 20 : ℚ), .directW⟩,
    ⟨14, 8, (23 / 8 : ℚ), (5821 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (47 / 16 : ℚ), (1487 / 25 : ℚ), .directW⟩,
    ⟨14, 8, (3 : ℚ), (3037 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (49 / 16 : ℚ), (6201 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (25 / 8 : ℚ), (1582 / 25 : ℚ), .directW⟩,
    ⟨14, 8, (51 / 16 : ℚ), (3227 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (13 / 4 : ℚ), (6581 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (53 / 16 : ℚ), (6707 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (27 / 8 : ℚ), (3417 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (55 / 16 : ℚ), (348 / 5 : ℚ), .directW⟩,
    ⟨14, 8, (7 / 2 : ℚ), (7087 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (57 / 16 : ℚ), (7213 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (29 / 8 : ℚ), (367 / 5 : ℚ), .directW⟩,
    ⟨14, 8, (59 / 16 : ℚ), (7467 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (15 / 4 : ℚ), (7593 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (61 / 16 : ℚ), (386 / 5 : ℚ), .directW⟩,
    ⟨14, 8, (31 / 8 : ℚ), (3923 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (63 / 16 : ℚ), (7973 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (4 : ℚ), (8099 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (65 / 16 : ℚ), (4113 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (33 / 8 : ℚ), (8353 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (67 / 16 : ℚ), (2137 / 25 : ℚ), .directW⟩,
    ⟨14, 8, (17 / 4 : ℚ), (4449 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (69 / 16 : ℚ), (9261 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (35 / 8 : ℚ), (2409 / 25 : ℚ), .directW⟩,
    ⟨14, 8, (71 / 16 : ℚ), (401 / 4 : ℚ), .directW⟩,
    ⟨14, 8, (9 / 2 : ℚ), (10427 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (5 : ℚ), (1419 / 10 : ℚ), .directW⟩,
    ⟨14, 8, (11 / 2 : ℚ), (19117 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (6 : ℚ), (12771 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (13 / 2 : ℚ), (33889 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (5 / 2 : ℚ), (1533 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (41 / 16 : ℚ), (3143 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (21 / 8 : ℚ), (3219 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (43 / 16 : ℚ), (824 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (11 / 4 : ℚ), (843 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (45 / 16 : ℚ), (3449 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (23 / 8 : ℚ), (1763 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (47 / 16 : ℚ), (1801 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (3 : ℚ), (3679 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (49 / 16 : ℚ), (939 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (25 / 8 : ℚ), (958 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (51 / 16 : ℚ), (3909 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (13 / 4 : ℚ), (1993 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (53 / 16 : ℚ), (2031 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (27 / 8 : ℚ), (4139 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (55 / 16 : ℚ), (1054 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (7 / 2 : ℚ), (1073 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (57 / 16 : ℚ), (4369 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (29 / 8 : ℚ), (2223 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (59 / 16 : ℚ), (2261 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (15 / 4 : ℚ), (4599 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (61 / 16 : ℚ), (1169 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (31 / 8 : ℚ), (1188 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (63 / 16 : ℚ), (4829 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (4 : ℚ), (2453 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (65 / 16 : ℚ), (2491 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (33 / 8 : ℚ), (5059 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (67 / 16 : ℚ), (1284 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (17 / 4 : ℚ), (1303 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (69 / 16 : ℚ), (5289 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (35 / 8 : ℚ), (2683 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (71 / 16 : ℚ), (2721 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (9 / 2 : ℚ), (5519 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (5 : ℚ), (7097 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (11 / 2 : ℚ), (4781 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (6 : ℚ), (511 / 4 : ℚ), .directW⟩,
    ⟨14, 9, (13 / 2 : ℚ), (16951 / 100 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
