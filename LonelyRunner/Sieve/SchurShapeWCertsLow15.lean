module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 15..15)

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

def botGrid_15_c1 : List GridPt := [
    ⟨113, 4096, 1, 2, 1, 1⟩,
    ⟨21, 512, 1, 2, 1, 1⟩,
    ⟨101, 2048, 1, 2, 1, 1⟩,
    ⟨225, 4096, 1, 2, 1, 1⟩,
    ⟨121, 2048, 1, 2, 1, 1⟩,
    ⟨255, 4096, 1, 2, 1, 1⟩,
    ⟨133, 2048, 1, 2, 1, 1⟩,
    ⟨137, 2048, 1, 2, 1, 1⟩,
    ⟨141, 2048, 1, 2, 1, 1⟩,
    ⟨9, 128, 1, 2, 1, 1⟩,
    ⟨293, 4096, 1, 2, 1, 1⟩,
    ⟨149, 2048, 1, 2, 1, 1⟩,
    ⟨151, 2048, 1, 2, 1, 1⟩,
    ⟨153, 2048, 1, 2, 1, 1⟩,
    ⟨155, 2048, 1, 2, 1, 1⟩,
    ⟨313, 4096, 1, 2, 1, 1⟩,
    ⟨79, 1024, 1, 2, 1, 1⟩,
    ⟨319, 4096, 1, 2, 1, 1⟩,
    ⟨161, 2048, 1, 2, 1, 1⟩,
    ⟨325, 4096, 1, 2, 1, 1⟩,
    ⟨327, 4096, 1, 2, 1, 1⟩,
    ⟨329, 4096, 1, 2, 1, 1⟩,
    ⟨83, 1024, 1, 2, 1, 1⟩,
    ⟨167, 2048, 1, 2, 1, 1⟩,
    ⟨21, 256, 1, 2, 1, 1⟩,
    ⟨169, 2048, 1, 2, 1, 1⟩,
    ⟨85, 1024, 1, 2, 1, 1⟩,
    ⟨171, 2048, 1, 2, 1, 1⟩,
    ⟨43, 512, 1, 2, 1, 1⟩,
    ⟨173, 2048, 1, 2, 1, 1⟩,
    ⟨87, 1024, 1, 2, 1, 1⟩,
    ⟨175, 2048, 1, 2, 1, 1⟩,
    ⟨353, 4096, 1, 2, 1, 1⟩,
    ⟨355, 4096, 1, 2, 1, 1⟩,
    ⟨357, 4096, 1, 2, 1, 1⟩,
    ⟨359, 4096, 1, 2, 1, 1⟩,
    ⟨361, 4096, 1, 2, 1, 1⟩,
    ⟨91, 1024, 1, 2, 1, 1⟩,
    ⟨183, 2048, 1, 2, 1, 1⟩,
    ⟨369, 4096, 1, 2, 1, 1⟩,
    ⟨371, 4096, 1, 2, 1, 1⟩,
    ⟨187, 2048, 1, 2, 1, 1⟩,
    ⟨377, 4096, 1, 2, 1, 1⟩,
    ⟨381, 4096, 1, 2, 1, 1⟩,
    ⟨3, 32, 1, 2, 1, 1⟩,
    ⟨97, 1024, 1, 2, 1, 1⟩,
    ⟨393, 4096, 1, 2, 1, 1⟩,
    ⟨397, 4096, 1, 2, 1, 1⟩,
    ⟨403, 4096, 1, 2, 1, 1⟩,
    ⟨409, 4096, 1, 2, 1, 1⟩,
    ⟨415, 4096, 1, 2, 1, 1⟩,
    ⟨423, 4096, 1, 2, 1, 1⟩,
    ⟨433, 4096, 1, 2, 1, 1⟩,
    ⟨111, 1024, 1, 2, 1, 1⟩,
    ⟨229, 2048, 1, 2, 1, 1⟩,
    ⟨475, 4096, 1, 2, 1, 1⟩,
    ⟨497, 4096, 1, 2, 1, 1⟩,
    ⟨33, 256, 1, 2, 1, 1⟩,
    ⟨571, 4096, 1, 2, 1, 1⟩,
    ⟨637, 4096, 1, 2, 1, 1⟩,
    ⟨749, 4096, 1, 2, 1, 1⟩,
    ⟨971, 4096, 1, 2, 1, 1⟩,
    ⟨1551, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_15_c1 : checkBotGridOk 15 1 1 8067 5000 botGrid_15_c1 = true := by
  decide +kernel

def botGrid_15_copt : List GridPt := [
    ⟨117, 4096, 1, 1000, 25011, 25000⟩,
    ⟨175, 4096, 7, 4000, 50039, 50000⟩,
    ⟨53, 1024, 1, 400, 10011, 10000⟩,
    ⟨119, 2048, 13, 4000, 6259, 6250⟩,
    ⟨129, 2048, 3, 800, 50083, 50000⟩,
    ⟨137, 2048, 1, 250, 6261, 6250⟩,
    ⟨287, 4096, 9, 2000, 50099, 50000⟩,
    ⟨299, 4096, 19, 4000, 10021, 10000⟩,
    ⟨309, 4096, 1, 200, 5011, 5000⟩,
    ⟨159, 2048, 21, 4000, 12529, 12500⟩,
    ⟨163, 2048, 11, 2000, 50121, 50000⟩,
    ⟨167, 2048, 23, 4000, 50127, 50000⟩,
    ⟨341, 4096, 3, 500, 12533, 12500⟩,
    ⟨349, 4096, 1, 160, 25069, 25000⟩,
    ⟨355, 4096, 13, 2000, 50143, 50000⟩,
    ⟨181, 2048, 27, 4000, 50149, 50000⟩,
    ⟨369, 4096, 7, 1000, 25077, 25000⟩,
    ⟨47, 512, 29, 4000, 627, 625⟩,
    ⟨3, 32, 3, 400, 10033, 10000⟩,
    ⟨391, 4096, 31, 4000, 50171, 50000⟩,
    ⟨399, 4096, 33, 4000, 25091, 25000⟩,
    ⟨51, 512, 17, 2000, 50187, 50000⟩,
    ⟨209, 2048, 7, 800, 50193, 50000⟩,
    ⟨107, 1024, 37, 4000, 12551, 12500⟩,
    ⟨55, 512, 39, 4000, 10043, 10000⟩,
    ⟨227, 2048, 41, 4000, 25113, 25000⟩,
    ⟨235, 2048, 11, 1000, 25121, 25000⟩,
    ⟨489, 4096, 47, 4000, 50259, 50000⟩,
    ⟨513, 4096, 51, 4000, 50281, 50000⟩,
    ⟨543, 4096, 57, 4000, 25157, 25000⟩,
    ⟨73, 512, 13, 800, 25179, 25000⟩,
    ⟨5, 32, 19, 1000, 50419, 50000⟩,
    ⟨723, 4096, 19, 800, 12631, 12500⟩,
    ⟨855, 4096, 127, 4000, 50701, 50000⟩,
    ⟨271, 1024, 6, 125, 51063, 50000⟩,
    ⟨377, 1024, 339, 4000, 51893, 50000⟩,
    ⟨1137, 2048, 137, 800, 53897, 50000⟩,
    ⟨1645, 2048, 329, 1000, 11551, 10000⟩,
    ⟨1977, 2048, 373, 800, 7667, 6250⟩,
    ⟨1023, 1024, 1997, 4000, 6223, 5000⟩,
    ⟨4095, 4096, 1, 2, 249, 200⟩,
    ⟨1, 1, 1, 2, 249, 200⟩
  ]

theorem botGridOk_15_copt : checkBotGridOk 15 31 20 80291 50000 botGrid_15_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_15_r4_w13_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33283 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (33283 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 27849) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w27_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17337 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (17337 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 29013) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w7_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36081 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (36081 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 3019) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w29_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37501 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (37501 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 15689) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w15_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3893 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (3893 / 10 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 16287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w31_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40373 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (40373 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 33781) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w2_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((41827 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (41827 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 17499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w33_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4329 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (4329 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18111) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w17_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22381 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (22381 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18727) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w35_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23123 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (23123 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 7739) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w9_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11934 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (11934 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 19971) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w37_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12309 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (12309 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 41197) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1025 / 2 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (1025 / 2 : ℚ))
    (R_lo_num := 2843) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w39_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27029 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (27029 / 50 : ℚ))
    (R_lo_num := 187) (R_lo_den := 80)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28493 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (28493 / 50 : ℚ))
    (R_lo_num := 961) (R_lo_den := 400)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w41_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15008 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (15008 / 25 : ℚ))
    (R_lo_num := 6173) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31601 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (31601 / 50 : ℚ))
    (R_lo_num := 25377) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w43_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13301 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (13301 / 20 : ℚ))
    (R_lo_num := 13041) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((69941 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (69941 / 100 : ℚ))
    (R_lo_num := 13403) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w45_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36759 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (36759 / 50 : ℚ))
    (R_lo_num := 27551) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((77239 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (77239 / 100 : ℚ))
    (R_lo_num := 7079) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w47_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20277 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (20277 / 25 : ℚ))
    (R_lo_num := 14551) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((42567 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (42567 / 50 : ℚ))
    (R_lo_num := 2991) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w49_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44661 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (44661 / 50 : ℚ))
    (R_lo_num := 30741) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w25_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((93677 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (93677 / 100 : ℚ))
    (R_lo_num := 6319) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w51_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((98203 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (98203 / 100 : ℚ))
    (R_lo_num := 4059) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10291 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (10291 / 10 : ℚ))
    (R_lo_num := 16687) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w53_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1078 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (1078 : ℚ))
    (R_lo_num := 34301) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w27_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22577 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (22577 / 20 : ℚ))
    (R_lo_num := 35253) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w55_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23633 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (23633 / 20 : ℚ))
    (R_lo_num := 4529) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24731 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (24731 / 20 : ℚ))
    (R_lo_num := 18619) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w57_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6468 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (6468 / 5 : ℚ))
    (R_lo_num := 2392) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w29_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27057 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (27057 / 20 : ℚ))
    (R_lo_num := 7867) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w59_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7072 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (7072 / 5 : ℚ))
    (R_lo_num := 10107) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14783 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (14783 / 10 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w61_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15447 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15447 / 10 : ℚ))
    (R_lo_num := 2669) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w31_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8068 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (8068 / 5 : ℚ))
    (R_lo_num := 4389) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w63_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8426 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (8426 / 5 : ℚ))
    (R_lo_num := 45109) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((35189 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (35189 / 20 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w65_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9183 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (9183 / 5 : ℚ))
    (R_lo_num := 47649) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w33_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9583 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (9583 / 5 : ℚ))
    (R_lo_num := 12243) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w67_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19997 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (19997 / 10 : ℚ))
    (R_lo_num := 12583) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w17_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20859 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (20859 / 10 : ℚ))
    (R_lo_num := 5173) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w69_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43507 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (43507 / 20 : ℚ))
    (R_lo_num := 26583) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w35_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45363 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (45363 / 20 : ℚ))
    (R_lo_num := 54643) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w71_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47289 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (47289 / 20 : ℚ))
    (R_lo_num := 702) (R_lo_den := 125)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((49287 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (49287 / 20 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w73_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51359 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (51359 / 20 : ℚ))
    (R_lo_num := 29661) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w37_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13377 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (13377 / 5 : ℚ))
    (R_lo_num := 6097) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w75_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((55737 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (55737 / 20 : ℚ))
    (R_lo_num := 62663) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w19_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((58049 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (58049 / 20 : ℚ))
    (R_lo_num := 64403) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w77_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30223 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (30223 / 10 : ℚ))
    (R_lo_num := 66191) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w39_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15733 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (15733 / 5 : ℚ))
    (R_lo_num := 6803) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w79_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16377 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (16377 / 5 : ℚ))
    (R_lo_num := 69919) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((68179 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (68179 / 20 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w81_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70949 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (70949 / 20 : ℚ))
    (R_lo_num := 4616) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w41_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((73819 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (73819 / 20 : ℚ))
    (R_lo_num := 75907) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w83_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15359 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (15359 / 4 : ℚ))
    (R_lo_num := 15603) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w21_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((39939 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (39939 / 10 : ℚ))
    (R_lo_num := 80181) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w85_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41537 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (41537 / 10 : ℚ))
    (R_lo_num := 10301) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w43_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17277 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (17277 / 4 : ℚ))
    (R_lo_num := 10587) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w87_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22454 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (22454 / 5 : ℚ))
    (R_lo_num := 10881) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23343 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (23343 / 5 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((25363 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (25363 / 4 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8552 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (8552 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((57331 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (57331 / 5 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w2_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1037 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1037 / 4 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 17499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w33_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26831 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (26831 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18111) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w17_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6936 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (6936 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18727) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w35_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28663 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (28663 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 7739) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w9_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29587 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (29587 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 19971) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w37_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30517 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (30517 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 41197) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31451 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (31451 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 42459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w39_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32389 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (32389 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 1749) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14939 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (14939 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w41_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1225 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1225 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31613 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (31613 / 100 : ℚ))
    (R_lo_num := 25377) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w43_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6653 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (6653 / 20 : ℚ))
    (R_lo_num := 13041) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8746 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (8746 / 25 : ℚ))
    (R_lo_num := 13403) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w45_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36773 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (36773 / 100 : ℚ))
    (R_lo_num := 27551) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19317 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (19317 / 50 : ℚ))
    (R_lo_num := 7079) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w47_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4057 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (4057 / 10 : ℚ))
    (R_lo_num := 14551) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((42583 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (42583 / 100 : ℚ))
    (R_lo_num := 2991) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w49_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22339 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (22339 / 50 : ℚ))
    (R_lo_num := 30741) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w25_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11714 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (11714 / 25 : ℚ))
    (R_lo_num := 6319) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w51_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2456 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2456 / 5 : ℚ))
    (R_lo_num := 4059) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2059 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2059 / 4 : ℚ))
    (R_lo_num := 16687) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w53_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26961 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (26961 / 50 : ℚ))
    (R_lo_num := 34301) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w27_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14116 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (14116 / 25 : ℚ))
    (R_lo_num := 35253) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w55_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59107 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (59107 / 100 : ℚ))
    (R_lo_num := 4529) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15463 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (15463 / 25 : ℚ))
    (R_lo_num := 18619) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w57_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12941 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (12941 / 20 : ℚ))
    (R_lo_num := 2392) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w29_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((67669 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (67669 / 100 : ℚ))
    (R_lo_num := 7867) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w59_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17687 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (17687 / 25 : ℚ))
    (R_lo_num := 10107) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18486 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (18486 / 25 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w61_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15453 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15453 / 20 : ℚ))
    (R_lo_num := 2669) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w31_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20178 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (20178 / 25 : ℚ))
    (R_lo_num := 4389) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w63_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21073 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (21073 / 25 : ℚ))
    (R_lo_num := 45109) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((88007 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (88007 / 100 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w65_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18373 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (18373 / 20 : ℚ))
    (R_lo_num := 47649) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w33_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23967 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (23967 / 25 : ℚ))
    (R_lo_num := 12243) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w67_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5001 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (5001 / 5 : ℚ))
    (R_lo_num := 12583) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w17_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20867 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (20867 / 20 : ℚ))
    (R_lo_num := 5173) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w69_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21761 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (21761 / 20 : ℚ))
    (R_lo_num := 26583) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w35_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2269 / 2 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2269 / 2 : ℚ))
    (R_lo_num := 54643) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w71_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23653 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (23653 / 20 : ℚ))
    (R_lo_num := 702) (R_lo_den := 125)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24653 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (24653 / 20 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w73_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25689 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (25689 / 20 : ℚ))
    (R_lo_num := 29661) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w37_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6691 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (6691 / 5 : ℚ))
    (R_lo_num := 6097) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w75_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27879 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (27879 / 20 : ℚ))
    (R_lo_num := 62663) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w19_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5807 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (5807 / 4 : ℚ))
    (R_lo_num := 64403) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w77_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15117 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (15117 / 10 : ℚ))
    (R_lo_num := 66191) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w39_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15739 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (15739 / 10 : ℚ))
    (R_lo_num := 6803) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w79_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32767 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (32767 / 20 : ℚ))
    (R_lo_num := 69919) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((17051 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (17051 / 10 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w81_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8872 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (8872 / 5 : ℚ))
    (R_lo_num := 4616) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w41_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9231 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (9231 / 5 : ℚ))
    (R_lo_num := 75907) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w83_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9603 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (9603 / 5 : ℚ))
    (R_lo_num := 15603) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w21_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19977 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (19977 / 10 : ℚ))
    (R_lo_num := 80181) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w85_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41553 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (41553 / 20 : ℚ))
    (R_lo_num := 10301) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w43_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43209 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (43209 / 20 : ℚ))
    (R_lo_num := 10587) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w87_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8985 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (8985 / 4 : ℚ))
    (R_lo_num := 10881) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11676 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (11676 / 5 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((15858 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (15858 / 5 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((85553 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (85553 / 20 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((57353 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (57353 / 10 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r6_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9747 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (9747 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 42459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r6_w39_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((803 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (803 / 4 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 1749) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18519 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (18519 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w41_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9491 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (9491 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4861 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4861 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w43_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19907 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (19907 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2037 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2037 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w45_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20833 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (20833 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5324 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5324 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w47_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21759 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (21759 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11111 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11111 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w49_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4537 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (4537 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w25_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23437 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (23437 / 100 : ℚ))
    (R_lo_num := 6319) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w51_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24569 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (24569 / 100 : ℚ))
    (R_lo_num := 4059) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25747 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (25747 / 100 : ℚ))
    (R_lo_num := 16687) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w53_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26971 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (26971 / 100 : ℚ))
    (R_lo_num := 34301) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w27_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28243 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (28243 / 100 : ℚ))
    (R_lo_num := 35253) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w55_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7391 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (7391 / 25 : ℚ))
    (R_lo_num := 4529) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15469 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (15469 / 50 : ℚ))
    (R_lo_num := 18619) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w57_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6473 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (6473 / 20 : ℚ))
    (R_lo_num := 2392) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w29_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33847 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (33847 / 100 : ℚ))
    (R_lo_num := 7867) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w59_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8847 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (8847 / 25 : ℚ))
    (R_lo_num := 10107) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18493 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (18493 / 50 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w61_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38647 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (38647 / 100 : ℚ))
    (R_lo_num := 2669) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w31_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40371 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (40371 / 100 : ℚ))
    (R_lo_num := 4389) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w63_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21081 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (21081 / 50 : ℚ))
    (R_lo_num := 45109) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2201 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2201 / 5 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w65_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((919 / 2 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (919 / 2 : ℚ))
    (R_lo_num := 47649) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w33_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11988 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (11988 / 25 : ℚ))
    (R_lo_num := 12243) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w67_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50031 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (50031 / 100 : ℚ))
    (R_lo_num := 12583) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w17_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13047 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (13047 / 25 : ℚ))
    (R_lo_num := 5173) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w69_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2177 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (2177 / 4 : ℚ))
    (R_lo_num := 26583) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w35_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14187 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (14187 / 25 : ℚ))
    (R_lo_num := 54643) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w71_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59157 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (59157 / 100 : ℚ))
    (R_lo_num := 702) (R_lo_den := 125)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15414 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (15414 / 25 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w73_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16062 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (16062 / 25 : ℚ))
    (R_lo_num := 29661) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w37_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((66937 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (66937 / 100 : ℚ))
    (R_lo_num := 6097) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w75_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34863 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (34863 / 50 : ℚ))
    (R_lo_num := 62663) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w19_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((72617 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (72617 / 100 : ℚ))
    (R_lo_num := 64403) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w77_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15123 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (15123 / 20 : ℚ))
    (R_lo_num := 66191) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w39_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3149 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (3149 / 4 : ℚ))
    (R_lo_num := 6803) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w79_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((81949 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (81949 / 100 : ℚ))
    (R_lo_num := 69919) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((8529 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (8529 / 10 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w81_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17751 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (17751 / 20 : ℚ))
    (R_lo_num := 4616) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w41_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((46173 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (46173 / 50 : ℚ))
    (R_lo_num := 75907) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w83_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((96067 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (96067 / 100 : ℚ))
    (R_lo_num := 15603) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w21_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24981 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (24981 / 25 : ℚ))
    (R_lo_num := 80181) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w85_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5196 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (5196 / 5 : ℚ))
    (R_lo_num := 10301) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w43_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5403 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (5403 / 5 : ℚ))
    (R_lo_num := 10587) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w87_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22471 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (22471 / 20 : ℚ))
    (R_lo_num := 10881) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23361 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (23361 / 20 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((7932 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (7932 / 5 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((42793 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (42793 / 20 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((11475 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (11475 / 4 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5739 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (5739 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w41_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2353 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (2353 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3013 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3013 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w43_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12339 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (12339 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6313 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6313 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w45_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12913 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (12913 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((132 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (132 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w47_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6743 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (6743 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((13773 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (13773 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w49_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((703 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (703 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w25_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14347 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (14347 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w51_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7317 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (7317 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14921 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (14921 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w53_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3802 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (3802 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w27_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3099 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (3099 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w55_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7891 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (7891 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16069 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (16069 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w57_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4089 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (4089 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w29_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1693 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (1693 / 10 : ℚ))
    (R_lo_num := 7867) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w59_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((177 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (177 : ℚ))
    (R_lo_num := 10107) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((185 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (185 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w61_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19331 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (19331 / 100 : ℚ))
    (R_lo_num := 2669) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w31_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20193 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (20193 / 100 : ℚ))
    (R_lo_num := 4389) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w63_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21089 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (21089 / 100 : ℚ))
    (R_lo_num := 45109) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((11009 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (11009 / 50 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w65_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5746 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (5746 / 25 : ℚ))
    (R_lo_num := 47649) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w33_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4797 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (4797 / 20 : ℚ))
    (R_lo_num := 12243) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w67_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1001 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1001 / 4 : ℚ))
    (R_lo_num := 12583) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w17_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6526 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (6526 / 25 : ℚ))
    (R_lo_num := 5173) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w69_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27223 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (27223 / 100 : ℚ))
    (R_lo_num := 26583) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w35_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5677 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (5677 / 20 : ℚ))
    (R_lo_num := 54643) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w71_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2959 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (2959 / 10 : ℚ))
    (R_lo_num := 702) (R_lo_den := 125)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1542 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1542 / 5 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w73_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8034 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (8034 / 25 : ℚ))
    (R_lo_num := 29661) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w37_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33481 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (33481 / 100 : ℚ))
    (R_lo_num := 6097) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w75_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8719 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (8719 / 25 : ℚ))
    (R_lo_num := 62663) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w19_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18161 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (18161 / 50 : ℚ))
    (R_lo_num := 64403) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w77_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18911 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (18911 / 50 : ℚ))
    (R_lo_num := 66191) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w39_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19689 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (19689 / 50 : ℚ))
    (R_lo_num := 6803) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w79_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4099 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (4099 / 10 : ℚ))
    (R_lo_num := 69919) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((42661 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (42661 / 100 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w81_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22197 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (22197 / 50 : ℚ))
    (R_lo_num := 4616) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w41_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4619 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (4619 / 10 : ℚ))
    (R_lo_num := 75907) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w83_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12013 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (12013 / 25 : ℚ))
    (R_lo_num := 15603) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w21_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((49981 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (49981 / 100 : ℚ))
    (R_lo_num := 80181) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w85_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51981 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (51981 / 100 : ℚ))
    (R_lo_num := 10301) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w43_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((54053 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (54053 / 100 : ℚ))
    (R_lo_num := 10587) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w87_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((562 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (562 : ℚ))
    (R_lo_num := 10881) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2337 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (2337 / 4 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((79351 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (79351 / 100 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5351 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (5351 / 5 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((14349 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (14349 / 10 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3557 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3557 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w41_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1823 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1823 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((747 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (747 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w43_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7647 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (7647 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((313 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (313 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w45_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8003 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (8003 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8181 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (8181 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w47_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8359 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (8359 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((8537 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (8537 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w49_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1743 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1743 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w25_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2223 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (2223 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w51_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((907 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (907 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2312 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2312 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w53_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4713 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (4713 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w27_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2401 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (2401 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w55_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4891 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (4891 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((498 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (498 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w57_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10137 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (10137 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w29_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2063 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (2063 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w59_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10493 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (10493 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10671 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (10671 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w61_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10849 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (10849 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w31_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11027 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (11027 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w63_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2241 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2241 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((5691 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (5691 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w65_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((578 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (578 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w33_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11997 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (11997 / 100 : ℚ))
    (R_lo_num := 12243) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w67_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12517 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (12517 / 100 : ℚ))
    (R_lo_num := 12583) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w17_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13057 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (13057 / 100 : ℚ))
    (R_lo_num := 5173) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w69_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3404 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (3404 / 25 : ℚ))
    (R_lo_num := 26583) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w35_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7099 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (7099 / 50 : ℚ))
    (R_lo_num := 54643) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w71_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((148 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (148 : ℚ))
    (R_lo_num := 702) (R_lo_den := 125)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7713 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7713 / 50 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w73_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8037 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (8037 / 50 : ℚ))
    (R_lo_num := 29661) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w37_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16747 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (16747 / 100 : ℚ))
    (R_lo_num := 6097) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w75_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4361 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (4361 / 25 : ℚ))
    (R_lo_num := 62663) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w19_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4542 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (4542 / 25 : ℚ))
    (R_lo_num := 64403) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w77_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9459 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (9459 / 50 : ℚ))
    (R_lo_num := 66191) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w39_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4924 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (4924 / 25 : ℚ))
    (R_lo_num := 6803) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w79_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20503 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (20503 / 100 : ℚ))
    (R_lo_num := 69919) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((21339 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (21339 / 100 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w81_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4441 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (4441 / 20 : ℚ))
    (R_lo_num := 4616) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w41_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5776 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (5776 / 25 : ℚ))
    (R_lo_num := 75907) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w83_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4807 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (4807 / 20 : ℚ))
    (R_lo_num := 15603) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w21_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((250 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (250 : ℚ))
    (R_lo_num := 80181) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w85_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((260 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (260 : ℚ))
    (R_lo_num := 10301) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w43_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6759 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (6759 / 25 : ℚ))
    (R_lo_num := 10587) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w87_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2811 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (2811 / 10 : ℚ))
    (R_lo_num := 10881) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29223 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (29223 / 100 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((3969 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (3969 / 10 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13383 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (13383 / 25 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((35887 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (35887 / 50 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w5_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((314 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (314 / 25 : ℚ))
    (u0Num := 7) (u0Den := 64)
    (s2_lo_num := 11493) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w3_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((721 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (721 / 50 : ℚ))
    (u0Num := 5) (u0Den := 32)
    (s2_lo_num := 13197) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w7_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1643 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (1643 / 100 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 15037) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w1_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((464 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (464 / 25 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 16983) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w9_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2079 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (2079 / 100 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 19019) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w5_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((231 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (231 / 10 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 21133) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w11_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((637 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (637 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 23313) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w3_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2793 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (2793 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 12777) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w25_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1459 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (1459 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3337) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w13_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((761 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (761 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 27849) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w27_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3171 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (3171 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 29013) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w7_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (33 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 3019) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w29_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((343 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (343 / 10 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 15689) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w15_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3561 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (3561 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 16287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w31_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3693 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (3693 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 33781) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w2_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1913 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1913 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 17499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w33_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3959 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (3959 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18111) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w17_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2047 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (2047 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18727) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w35_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((423 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (423 / 10 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 7739) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w9_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2183 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (2183 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 19971) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w37_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4503 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (4503 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 41197) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4641 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (4641 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 42459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w39_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((239 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (239 / 5 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 1749) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4409 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4409 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w41_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4519 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (4519 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((463 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (463 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w43_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((237 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (237 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((97 / 2 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (97 / 2 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w45_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((248 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (248 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((507 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (507 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w47_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5181 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (5181 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5291 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5291 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w49_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5401 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (5401 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w25_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5511 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (5511 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w51_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2811 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2811 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1433 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1433 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w53_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2921 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2921 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w27_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1488 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (1488 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w55_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6063 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (6063 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6173 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6173 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w57_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6283 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (6283 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w29_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6393 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (6393 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w59_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1626 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (1626 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3307 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3307 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w61_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1681 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1681 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w31_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3417 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (3417 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w63_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1389 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (1389 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1411 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1411 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w65_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1433 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (1433 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w33_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((291 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (291 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w67_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1477 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1477 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w17_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1874 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (1874 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w69_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3803 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (3803 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w35_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1929 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (1929 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w71_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3913 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (3913 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7937 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7937 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w73_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8047 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (8047 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w37_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2094 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (2094 / 25 : ℚ))
    (R_lo_num := 6097) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w75_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((349 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (349 / 4 : ℚ))
    (R_lo_num := 62663) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w19_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9087 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (9087 / 100 : ℚ))
    (R_lo_num := 64403) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w77_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4731 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (4731 / 50 : ℚ))
    (R_lo_num := 66191) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w39_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2463 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (2463 / 25 : ℚ))
    (R_lo_num := 6803) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w79_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2051 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (2051 / 20 : ℚ))
    (R_lo_num := 69919) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((10673 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (10673 / 100 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w81_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11107 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (11107 / 100 : ℚ))
    (R_lo_num := 4616) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w41_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2889 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (2889 / 25 : ℚ))
    (R_lo_num := 75907) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w83_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6011 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (6011 / 50 : ℚ))
    (R_lo_num := 15603) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w21_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2501 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (2501 / 20 : ℚ))
    (R_lo_num := 80181) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w85_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2601 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (2601 / 20 : ℚ))
    (R_lo_num := 10301) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w43_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13523 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (13523 / 100 : ℚ))
    (R_lo_num := 10587) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w87_16 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((703 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (703 / 5 : ℚ))
    (R_lo_num := 10881) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14617 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (14617 / 100 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((19853 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (19853 / 100 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6694 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (6694 / 25 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((359 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (359 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low15 : List SchurWEntry := [
    ⟨15, 4, (13 / 8 : ℚ), (33283 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (27 / 16 : ℚ), (17337 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (7 / 4 : ℚ), (36081 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (29 / 16 : ℚ), (37501 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (15 / 8 : ℚ), (3893 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (31 / 16 : ℚ), (40373 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (2 : ℚ), (41827 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (33 / 16 : ℚ), (4329 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (17 / 8 : ℚ), (22381 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (35 / 16 : ℚ), (23123 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (9 / 4 : ℚ), (11934 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (37 / 16 : ℚ), (12309 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (19 / 8 : ℚ), (1025 / 2 : ℚ), .directW⟩,
    ⟨15, 4, (39 / 16 : ℚ), (27029 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (5 / 2 : ℚ), (28493 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (41 / 16 : ℚ), (15008 / 25 : ℚ), .directW⟩,
    ⟨15, 4, (21 / 8 : ℚ), (31601 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (43 / 16 : ℚ), (13301 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (11 / 4 : ℚ), (69941 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (45 / 16 : ℚ), (36759 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (23 / 8 : ℚ), (77239 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (47 / 16 : ℚ), (20277 / 25 : ℚ), .directW⟩,
    ⟨15, 4, (3 : ℚ), (42567 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (49 / 16 : ℚ), (44661 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (25 / 8 : ℚ), (93677 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (51 / 16 : ℚ), (98203 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (13 / 4 : ℚ), (10291 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (53 / 16 : ℚ), (1078 : ℚ), .directW⟩,
    ⟨15, 4, (27 / 8 : ℚ), (22577 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (55 / 16 : ℚ), (23633 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (7 / 2 : ℚ), (24731 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (57 / 16 : ℚ), (6468 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (29 / 8 : ℚ), (27057 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (59 / 16 : ℚ), (7072 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (15 / 4 : ℚ), (14783 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (61 / 16 : ℚ), (15447 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (31 / 8 : ℚ), (8068 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (63 / 16 : ℚ), (8426 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (4 : ℚ), (35189 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (65 / 16 : ℚ), (9183 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (33 / 8 : ℚ), (9583 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (67 / 16 : ℚ), (19997 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (17 / 4 : ℚ), (20859 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (69 / 16 : ℚ), (43507 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (35 / 8 : ℚ), (45363 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (71 / 16 : ℚ), (47289 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (9 / 2 : ℚ), (49287 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (73 / 16 : ℚ), (51359 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (37 / 8 : ℚ), (13377 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (75 / 16 : ℚ), (55737 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (19 / 4 : ℚ), (58049 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (77 / 16 : ℚ), (30223 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (39 / 8 : ℚ), (15733 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (79 / 16 : ℚ), (16377 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (5 : ℚ), (68179 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (81 / 16 : ℚ), (70949 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (41 / 8 : ℚ), (73819 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (83 / 16 : ℚ), (15359 / 4 : ℚ), .directW⟩,
    ⟨15, 4, (21 / 4 : ℚ), (39939 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (85 / 16 : ℚ), (41537 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (43 / 8 : ℚ), (17277 / 4 : ℚ), .directW⟩,
    ⟨15, 4, (87 / 16 : ℚ), (22454 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (11 / 2 : ℚ), (23343 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (6 : ℚ), (25363 / 4 : ℚ), .directW⟩,
    ⟨15, 4, (13 / 2 : ℚ), (8552 : ℚ), .directW⟩,
    ⟨15, 4, (7 : ℚ), (57331 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (2 : ℚ), (1037 / 4 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (33 / 16 : ℚ), (26831 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (17 / 8 : ℚ), (6936 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (35 / 16 : ℚ), (28663 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (9 / 4 : ℚ), (29587 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (37 / 16 : ℚ), (30517 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (19 / 8 : ℚ), (31451 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (39 / 16 : ℚ), (32389 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (5 / 2 : ℚ), (14939 / 50 : ℚ), .directW⟩,
    ⟨15, 5, (41 / 16 : ℚ), (1225 / 4 : ℚ), .directW⟩,
    ⟨15, 5, (21 / 8 : ℚ), (31613 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (43 / 16 : ℚ), (6653 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (11 / 4 : ℚ), (8746 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (45 / 16 : ℚ), (36773 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (23 / 8 : ℚ), (19317 / 50 : ℚ), .directW⟩,
    ⟨15, 5, (47 / 16 : ℚ), (4057 / 10 : ℚ), .directW⟩,
    ⟨15, 5, (3 : ℚ), (42583 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (49 / 16 : ℚ), (22339 / 50 : ℚ), .directW⟩,
    ⟨15, 5, (25 / 8 : ℚ), (11714 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (51 / 16 : ℚ), (2456 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (13 / 4 : ℚ), (2059 / 4 : ℚ), .directW⟩,
    ⟨15, 5, (53 / 16 : ℚ), (26961 / 50 : ℚ), .directW⟩,
    ⟨15, 5, (27 / 8 : ℚ), (14116 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (55 / 16 : ℚ), (59107 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (7 / 2 : ℚ), (15463 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (57 / 16 : ℚ), (12941 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (29 / 8 : ℚ), (67669 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (59 / 16 : ℚ), (17687 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (15 / 4 : ℚ), (18486 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (61 / 16 : ℚ), (15453 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (31 / 8 : ℚ), (20178 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (63 / 16 : ℚ), (21073 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (4 : ℚ), (88007 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (65 / 16 : ℚ), (18373 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (33 / 8 : ℚ), (23967 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (67 / 16 : ℚ), (5001 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (17 / 4 : ℚ), (20867 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (69 / 16 : ℚ), (21761 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (35 / 8 : ℚ), (2269 / 2 : ℚ), .directW⟩,
    ⟨15, 5, (71 / 16 : ℚ), (23653 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (9 / 2 : ℚ), (24653 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (73 / 16 : ℚ), (25689 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (37 / 8 : ℚ), (6691 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (75 / 16 : ℚ), (27879 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (19 / 4 : ℚ), (5807 / 4 : ℚ), .directW⟩,
    ⟨15, 5, (77 / 16 : ℚ), (15117 / 10 : ℚ), .directW⟩,
    ⟨15, 5, (39 / 8 : ℚ), (15739 / 10 : ℚ), .directW⟩,
    ⟨15, 5, (79 / 16 : ℚ), (32767 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (5 : ℚ), (17051 / 10 : ℚ), .directW⟩,
    ⟨15, 5, (81 / 16 : ℚ), (8872 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (41 / 8 : ℚ), (9231 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (83 / 16 : ℚ), (9603 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (21 / 4 : ℚ), (19977 / 10 : ℚ), .directW⟩,
    ⟨15, 5, (85 / 16 : ℚ), (41553 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (43 / 8 : ℚ), (43209 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (87 / 16 : ℚ), (8985 / 4 : ℚ), .directW⟩,
    ⟨15, 5, (11 / 2 : ℚ), (11676 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (6 : ℚ), (15858 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (13 / 2 : ℚ), (85553 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (7 : ℚ), (57353 / 10 : ℚ), .directW⟩,
    ⟨15, 6, (19 / 8 : ℚ), (9747 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 6, (39 / 16 : ℚ), (803 / 4 : ℚ), .schurWJensen⟩,
    ⟨15, 6, (5 / 2 : ℚ), (18519 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (41 / 16 : ℚ), (9491 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (21 / 8 : ℚ), (4861 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (43 / 16 : ℚ), (19907 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (11 / 4 : ℚ), (2037 / 10 : ℚ), .directW⟩,
    ⟨15, 6, (45 / 16 : ℚ), (20833 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (23 / 8 : ℚ), (5324 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (47 / 16 : ℚ), (21759 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (3 : ℚ), (11111 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (49 / 16 : ℚ), (4537 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (25 / 8 : ℚ), (23437 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (51 / 16 : ℚ), (24569 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (13 / 4 : ℚ), (25747 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (53 / 16 : ℚ), (26971 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (27 / 8 : ℚ), (28243 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (55 / 16 : ℚ), (7391 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (7 / 2 : ℚ), (15469 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (57 / 16 : ℚ), (6473 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (29 / 8 : ℚ), (33847 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (59 / 16 : ℚ), (8847 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (15 / 4 : ℚ), (18493 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (61 / 16 : ℚ), (38647 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (31 / 8 : ℚ), (40371 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (63 / 16 : ℚ), (21081 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (4 : ℚ), (2201 / 5 : ℚ), .directW⟩,
    ⟨15, 6, (65 / 16 : ℚ), (919 / 2 : ℚ), .directW⟩,
    ⟨15, 6, (33 / 8 : ℚ), (11988 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (67 / 16 : ℚ), (50031 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (17 / 4 : ℚ), (13047 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (69 / 16 : ℚ), (2177 / 4 : ℚ), .directW⟩,
    ⟨15, 6, (35 / 8 : ℚ), (14187 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (71 / 16 : ℚ), (59157 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (9 / 2 : ℚ), (15414 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (73 / 16 : ℚ), (16062 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (37 / 8 : ℚ), (66937 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (75 / 16 : ℚ), (34863 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (19 / 4 : ℚ), (72617 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (77 / 16 : ℚ), (15123 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (39 / 8 : ℚ), (3149 / 4 : ℚ), .directW⟩,
    ⟨15, 6, (79 / 16 : ℚ), (81949 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (5 : ℚ), (8529 / 10 : ℚ), .directW⟩,
    ⟨15, 6, (81 / 16 : ℚ), (17751 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (41 / 8 : ℚ), (46173 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (83 / 16 : ℚ), (96067 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (21 / 4 : ℚ), (24981 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (85 / 16 : ℚ), (5196 / 5 : ℚ), .directW⟩,
    ⟨15, 6, (43 / 8 : ℚ), (5403 / 5 : ℚ), .directW⟩,
    ⟨15, 6, (87 / 16 : ℚ), (22471 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (11 / 2 : ℚ), (23361 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (6 : ℚ), (7932 / 5 : ℚ), .directW⟩,
    ⟨15, 6, (13 / 2 : ℚ), (42793 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (7 : ℚ), (11475 / 4 : ℚ), .directW⟩,
    ⟨15, 7, (5 / 2 : ℚ), (5739 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (41 / 16 : ℚ), (2353 / 20 : ℚ), .directW⟩,
    ⟨15, 7, (21 / 8 : ℚ), (3013 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (43 / 16 : ℚ), (12339 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (11 / 4 : ℚ), (6313 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (45 / 16 : ℚ), (12913 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (23 / 8 : ℚ), (132 : ℚ), .directW⟩,
    ⟨15, 7, (47 / 16 : ℚ), (6743 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (3 : ℚ), (13773 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (49 / 16 : ℚ), (703 / 5 : ℚ), .directW⟩,
    ⟨15, 7, (25 / 8 : ℚ), (14347 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (51 / 16 : ℚ), (7317 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (13 / 4 : ℚ), (14921 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (53 / 16 : ℚ), (3802 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (27 / 8 : ℚ), (3099 / 20 : ℚ), .directW⟩,
    ⟨15, 7, (55 / 16 : ℚ), (7891 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (7 / 2 : ℚ), (16069 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (57 / 16 : ℚ), (4089 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (29 / 8 : ℚ), (1693 / 10 : ℚ), .directW⟩,
    ⟨15, 7, (59 / 16 : ℚ), (177 : ℚ), .directW⟩,
    ⟨15, 7, (15 / 4 : ℚ), (185 : ℚ), .directW⟩,
    ⟨15, 7, (61 / 16 : ℚ), (19331 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (31 / 8 : ℚ), (20193 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (63 / 16 : ℚ), (21089 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (4 : ℚ), (11009 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (65 / 16 : ℚ), (5746 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (33 / 8 : ℚ), (4797 / 20 : ℚ), .directW⟩,
    ⟨15, 7, (67 / 16 : ℚ), (1001 / 4 : ℚ), .directW⟩,
    ⟨15, 7, (17 / 4 : ℚ), (6526 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (69 / 16 : ℚ), (27223 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (35 / 8 : ℚ), (5677 / 20 : ℚ), .directW⟩,
    ⟨15, 7, (71 / 16 : ℚ), (2959 / 10 : ℚ), .directW⟩,
    ⟨15, 7, (9 / 2 : ℚ), (1542 / 5 : ℚ), .directW⟩,
    ⟨15, 7, (73 / 16 : ℚ), (8034 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (37 / 8 : ℚ), (33481 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (75 / 16 : ℚ), (8719 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (19 / 4 : ℚ), (18161 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (77 / 16 : ℚ), (18911 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (39 / 8 : ℚ), (19689 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (79 / 16 : ℚ), (4099 / 10 : ℚ), .directW⟩,
    ⟨15, 7, (5 : ℚ), (42661 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (81 / 16 : ℚ), (22197 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (41 / 8 : ℚ), (4619 / 10 : ℚ), .directW⟩,
    ⟨15, 7, (83 / 16 : ℚ), (12013 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (21 / 4 : ℚ), (49981 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (85 / 16 : ℚ), (51981 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (43 / 8 : ℚ), (54053 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (87 / 16 : ℚ), (562 : ℚ), .directW⟩,
    ⟨15, 7, (11 / 2 : ℚ), (2337 / 4 : ℚ), .directW⟩,
    ⟨15, 7, (6 : ℚ), (79351 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (13 / 2 : ℚ), (5351 / 5 : ℚ), .directW⟩,
    ⟨15, 7, (7 : ℚ), (14349 / 10 : ℚ), .directW⟩,
    ⟨15, 8, (5 / 2 : ℚ), (3557 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (41 / 16 : ℚ), (1823 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (21 / 8 : ℚ), (747 / 10 : ℚ), .directW⟩,
    ⟨15, 8, (43 / 16 : ℚ), (7647 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (11 / 4 : ℚ), (313 / 4 : ℚ), .directW⟩,
    ⟨15, 8, (45 / 16 : ℚ), (8003 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (23 / 8 : ℚ), (8181 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (47 / 16 : ℚ), (8359 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (3 : ℚ), (8537 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (49 / 16 : ℚ), (1743 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (25 / 8 : ℚ), (2223 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (51 / 16 : ℚ), (907 / 10 : ℚ), .directW⟩,
    ⟨15, 8, (13 / 4 : ℚ), (2312 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (53 / 16 : ℚ), (4713 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (27 / 8 : ℚ), (2401 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (55 / 16 : ℚ), (4891 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (7 / 2 : ℚ), (498 / 5 : ℚ), .directW⟩,
    ⟨15, 8, (57 / 16 : ℚ), (10137 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (29 / 8 : ℚ), (2063 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (59 / 16 : ℚ), (10493 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (15 / 4 : ℚ), (10671 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (61 / 16 : ℚ), (10849 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (31 / 8 : ℚ), (11027 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (63 / 16 : ℚ), (2241 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (4 : ℚ), (5691 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (65 / 16 : ℚ), (578 / 5 : ℚ), .directW⟩,
    ⟨15, 8, (33 / 8 : ℚ), (11997 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (67 / 16 : ℚ), (12517 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (17 / 4 : ℚ), (13057 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (69 / 16 : ℚ), (3404 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (35 / 8 : ℚ), (7099 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (71 / 16 : ℚ), (148 : ℚ), .directW⟩,
    ⟨15, 8, (9 / 2 : ℚ), (7713 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (73 / 16 : ℚ), (8037 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (37 / 8 : ℚ), (16747 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (75 / 16 : ℚ), (4361 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (19 / 4 : ℚ), (4542 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (77 / 16 : ℚ), (9459 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (39 / 8 : ℚ), (4924 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (79 / 16 : ℚ), (20503 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (5 : ℚ), (21339 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (81 / 16 : ℚ), (4441 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (41 / 8 : ℚ), (5776 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (83 / 16 : ℚ), (4807 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (21 / 4 : ℚ), (250 : ℚ), .directW⟩,
    ⟨15, 8, (85 / 16 : ℚ), (260 : ℚ), .directW⟩,
    ⟨15, 8, (43 / 8 : ℚ), (6759 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (87 / 16 : ℚ), (2811 / 10 : ℚ), .directW⟩,
    ⟨15, 8, (11 / 2 : ℚ), (29223 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (6 : ℚ), (3969 / 10 : ℚ), .directW⟩,
    ⟨15, 8, (13 / 2 : ℚ), (13383 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (7 : ℚ), (35887 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (5 / 8 : ℚ), (314 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (3 / 4 : ℚ), (721 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (7 / 8 : ℚ), (1643 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (1 : ℚ), (464 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (9 / 8 : ℚ), (2079 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (5 / 4 : ℚ), (231 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (11 / 8 : ℚ), (637 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (3 / 2 : ℚ), (2793 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (25 / 16 : ℚ), (1459 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (13 / 8 : ℚ), (761 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (27 / 16 : ℚ), (3171 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (7 / 4 : ℚ), (33 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (29 / 16 : ℚ), (343 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (15 / 8 : ℚ), (3561 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (31 / 16 : ℚ), (3693 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (2 : ℚ), (1913 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (33 / 16 : ℚ), (3959 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (17 / 8 : ℚ), (2047 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (35 / 16 : ℚ), (423 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (9 / 4 : ℚ), (2183 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (37 / 16 : ℚ), (4503 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (19 / 8 : ℚ), (4641 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (39 / 16 : ℚ), (239 / 5 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (5 / 2 : ℚ), (4409 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (41 / 16 : ℚ), (4519 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (21 / 8 : ℚ), (463 / 10 : ℚ), .directW⟩,
    ⟨15, 9, (43 / 16 : ℚ), (237 / 5 : ℚ), .directW⟩,
    ⟨15, 9, (11 / 4 : ℚ), (97 / 2 : ℚ), .directW⟩,
    ⟨15, 9, (45 / 16 : ℚ), (248 / 5 : ℚ), .directW⟩,
    ⟨15, 9, (23 / 8 : ℚ), (507 / 10 : ℚ), .directW⟩,
    ⟨15, 9, (47 / 16 : ℚ), (5181 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (3 : ℚ), (5291 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (49 / 16 : ℚ), (5401 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (25 / 8 : ℚ), (5511 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (51 / 16 : ℚ), (2811 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (13 / 4 : ℚ), (1433 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (53 / 16 : ℚ), (2921 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (27 / 8 : ℚ), (1488 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (55 / 16 : ℚ), (6063 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (7 / 2 : ℚ), (6173 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (57 / 16 : ℚ), (6283 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (29 / 8 : ℚ), (6393 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (59 / 16 : ℚ), (1626 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (15 / 4 : ℚ), (3307 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (61 / 16 : ℚ), (1681 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (31 / 8 : ℚ), (3417 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (63 / 16 : ℚ), (1389 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (4 : ℚ), (1411 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (65 / 16 : ℚ), (1433 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (33 / 8 : ℚ), (291 / 4 : ℚ), .directW⟩,
    ⟨15, 9, (67 / 16 : ℚ), (1477 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (17 / 4 : ℚ), (1874 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (69 / 16 : ℚ), (3803 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (35 / 8 : ℚ), (1929 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (71 / 16 : ℚ), (3913 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (9 / 2 : ℚ), (7937 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (73 / 16 : ℚ), (8047 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (37 / 8 : ℚ), (2094 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (75 / 16 : ℚ), (349 / 4 : ℚ), .directW⟩,
    ⟨15, 9, (19 / 4 : ℚ), (9087 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (77 / 16 : ℚ), (4731 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (39 / 8 : ℚ), (2463 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (79 / 16 : ℚ), (2051 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (5 : ℚ), (10673 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (81 / 16 : ℚ), (11107 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (41 / 8 : ℚ), (2889 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (83 / 16 : ℚ), (6011 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (21 / 4 : ℚ), (2501 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (85 / 16 : ℚ), (2601 / 20 : ℚ), .directW⟩,
    ⟨15, 9, (43 / 8 : ℚ), (13523 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (87 / 16 : ℚ), (703 / 5 : ℚ), .directW⟩,
    ⟨15, 9, (11 / 2 : ℚ), (14617 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (6 : ℚ), (19853 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (13 / 2 : ℚ), (6694 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (7 : ℚ), (359 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
