module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 11..11)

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

def botGrid_11_c1 : List GridPt := [
    ⟨81, 2048, 1, 2, 1, 1⟩,
    ⟨61, 1024, 1, 2, 1, 1⟩,
    ⟨37, 512, 1, 2, 1, 1⟩,
    ⟨83, 1024, 1, 2, 1, 1⟩,
    ⟨179, 2048, 1, 2, 1, 1⟩,
    ⟨379, 4096, 1, 2, 1, 1⟩,
    ⟨99, 1024, 1, 2, 1, 1⟩,
    ⟨205, 2048, 1, 2, 1, 1⟩,
    ⟨211, 2048, 1, 2, 1, 1⟩,
    ⟨433, 4096, 1, 2, 1, 1⟩,
    ⟨221, 2048, 1, 2, 1, 1⟩,
    ⟨225, 2048, 1, 2, 1, 1⟩,
    ⟨457, 4096, 1, 2, 1, 1⟩,
    ⟨29, 256, 1, 2, 1, 1⟩,
    ⟨235, 2048, 1, 2, 1, 1⟩,
    ⟨475, 4096, 1, 2, 1, 1⟩,
    ⟨15, 128, 1, 2, 1, 1⟩,
    ⟨485, 4096, 1, 2, 1, 1⟩,
    ⟨245, 2048, 1, 2, 1, 1⟩,
    ⟨247, 2048, 1, 2, 1, 1⟩,
    ⟨499, 4096, 1, 2, 1, 1⟩,
    ⟨503, 4096, 1, 2, 1, 1⟩,
    ⟨507, 4096, 1, 2, 1, 1⟩,
    ⟨255, 2048, 1, 2, 1, 1⟩,
    ⟨257, 2048, 1, 2, 1, 1⟩,
    ⟨259, 2048, 1, 2, 1, 1⟩,
    ⟨521, 4096, 1, 2, 1, 1⟩,
    ⟨525, 4096, 1, 2, 1, 1⟩,
    ⟨529, 4096, 1, 2, 1, 1⟩,
    ⟨133, 1024, 1, 2, 1, 1⟩,
    ⟨67, 512, 1, 2, 1, 1⟩,
    ⟨539, 4096, 1, 2, 1, 1⟩,
    ⟨543, 4096, 1, 2, 1, 1⟩,
    ⟨547, 4096, 1, 2, 1, 1⟩,
    ⟨551, 4096, 1, 2, 1, 1⟩,
    ⟨555, 4096, 1, 2, 1, 1⟩,
    ⟨559, 4096, 1, 2, 1, 1⟩,
    ⟨563, 4096, 1, 2, 1, 1⟩,
    ⟨567, 4096, 1, 2, 1, 1⟩,
    ⟨143, 1024, 1, 2, 1, 1⟩,
    ⟨577, 4096, 1, 2, 1, 1⟩,
    ⟨291, 2048, 1, 2, 1, 1⟩,
    ⟨147, 1024, 1, 2, 1, 1⟩,
    ⟨593, 4096, 1, 2, 1, 1⟩,
    ⟨75, 512, 1, 2, 1, 1⟩,
    ⟨607, 4096, 1, 2, 1, 1⟩,
    ⟨615, 4096, 1, 2, 1, 1⟩,
    ⟨623, 4096, 1, 2, 1, 1⟩,
    ⟨633, 4096, 1, 2, 1, 1⟩,
    ⟨161, 1024, 1, 2, 1, 1⟩,
    ⟨41, 256, 1, 2, 1, 1⟩,
    ⟨335, 2048, 1, 2, 1, 1⟩,
    ⟨687, 4096, 1, 2, 1, 1⟩,
    ⟨707, 4096, 1, 2, 1, 1⟩,
    ⟨183, 1024, 1, 2, 1, 1⟩,
    ⟨763, 4096, 1, 2, 1, 1⟩,
    ⟨803, 4096, 1, 2, 1, 1⟩,
    ⟨107, 512, 1, 2, 1, 1⟩,
    ⟨931, 4096, 1, 2, 1, 1⟩,
    ⟨1043, 4096, 1, 2, 1, 1⟩,
    ⟨153, 512, 1, 2, 1, 1⟩,
    ⟨777, 2048, 1, 2, 1, 1⟩,
    ⟨565, 1024, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_11_c1 : checkBotGridOk 11 1 1 44967 25000 botGrid_11_c1 = true := by
  decide +kernel

def botGrid_11_copt : List GridPt := [
    ⟨167, 4096, 7, 4000, 2501, 2500⟩,
    ⟨127, 2048, 7, 2000, 1251, 1250⟩,
    ⟨155, 2048, 1, 200, 6257, 6250⟩,
    ⟨351, 4096, 13, 2000, 50073, 50000⟩,
    ⟨191, 2048, 3, 400, 12521, 12500⟩,
    ⟨407, 4096, 17, 2000, 10019, 10000⟩,
    ⟨107, 1024, 37, 4000, 6263, 6250⟩,
    ⟨223, 2048, 1, 100, 3132, 3125⟩,
    ⟨231, 2048, 21, 2000, 25059, 25000⟩,
    ⟨477, 4096, 9, 800, 25063, 25000⟩,
    ⟨491, 4096, 47, 4000, 12533, 12500⟩,
    ⟨503, 4096, 1, 80, 2507, 2500⟩,
    ⟨515, 4096, 13, 1000, 25073, 25000⟩,
    ⟨527, 4096, 27, 2000, 50151, 50000⟩,
    ⟨269, 2048, 7, 500, 50157, 50000⟩,
    ⟨275, 2048, 29, 2000, 50163, 50000⟩,
    ⟨561, 4096, 3, 200, 6271, 6250⟩,
    ⟨573, 4096, 63, 4000, 50177, 50000⟩,
    ⟨73, 512, 13, 800, 25091, 25000⟩,
    ⟨597, 4096, 67, 4000, 12547, 12500⟩,
    ⟨305, 2048, 7, 400, 12549, 12500⟩,
    ⟨39, 256, 73, 4000, 10041, 10000⟩,
    ⟨639, 4096, 19, 1000, 50213, 50000⟩,
    ⟨655, 4096, 1, 50, 3139, 3125⟩,
    ⟨673, 4096, 83, 4000, 50233, 50000⟩,
    ⟨347, 2048, 11, 500, 50247, 50000⟩,
    ⟨359, 2048, 47, 2000, 50263, 50000⟩,
    ⟨373, 2048, 1, 40, 1257, 1250⟩,
    ⟨195, 1024, 27, 1000, 50303, 50000⟩,
    ⟨411, 2048, 119, 4000, 25167, 25000⟩,
    ⟨875, 4096, 133, 4000, 50373, 50000⟩,
    ⟨59, 256, 151, 4000, 50423, 50000⟩,
    ⟨1039, 4096, 179, 4000, 25251, 25000⟩,
    ⟨587, 2048, 221, 4000, 50621, 50000⟩,
    ⟨1377, 4096, 29, 400, 3176, 3125⟩,
    ⟨53, 128, 207, 2000, 51169, 50000⟩,
    ⟨1101, 2048, 81, 500, 51841, 50000⟩,
    ⟨2929, 4096, 533, 2000, 6633, 6250⟩,
    ⟨3671, 4096, 101, 250, 54717, 50000⟩,
    ⟨4041, 4096, 1947, 4000, 55737, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 55899, 50000⟩,
    ⟨4095, 4096, 1, 2, 27951, 25000⟩,
    ⟨1, 1, 1, 2, 27951, 25000⟩
  ]

theorem botGridOk_11_copt : checkBotGridOk 11 5 4 89411 50000 botGrid_11_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem directW_11_r1_w3_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13291 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (13291 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w3_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13291 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w3_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((13291 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w7_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31807 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (31807 / 100 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w7_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31807 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((31807 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w1_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((37381 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (37381 / 100 : ℚ))
    (R_lo_num := 559) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w1_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((37381 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((37381 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w17_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1611 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (1611 / 4 : ℚ))
    (R_lo_num := 11337) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w17_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1611 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w17_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((1611 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w9_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21621 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (21621 / 50 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w9_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21621 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((21621 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w19_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46287 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (46287 / 100 : ℚ))
    (R_lo_num := 5829) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w19_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46287 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w19_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((46287 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w5_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9881 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (9881 / 20 : ℚ))
    (R_lo_num := 11821) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w5_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9881 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((9881 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w21_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13151 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (13151 / 25 : ℚ))
    (R_lo_num := 11987) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w21_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26302 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w21_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((13151 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11177 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (11177 / 20 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11177 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((11177 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w23_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59243 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (59243 / 100 : ℚ))
    (R_lo_num := 6163) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w23_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59243 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w23_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((59243 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((62691 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (62691 / 100 : ℚ))
    (R_lo_num := 5) (R_lo_den := 4)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((62691 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((62691 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w25_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33109 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (33109 / 50 : ℚ))
    (R_lo_num := 507) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w25_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33109 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w25_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((33109 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34917 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (34917 / 50 : ℚ))
    (R_lo_num := 12853) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34917 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((34917 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w27_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((73541 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (73541 / 100 : ℚ))
    (R_lo_num := 6517) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w27_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((73541 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((73541 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15467 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (15467 / 20 : ℚ))
    (R_lo_num := 13217) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15467 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((15467 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w29_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40609 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (40609 / 50 : ℚ))
    (R_lo_num := 6701) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w29_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40609 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((40609 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((42599 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (42599 / 50 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((42599 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((42599 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w31_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3571 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (3571 / 4 : ℚ))
    (R_lo_num := 13781) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w31_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3571 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((3571 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((23363 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (23363 / 25 : ℚ))
    (R_lo_num := 559) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((46726 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((23363 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w33_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24431 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (24431 / 25 : ℚ))
    (R_lo_num := 14171) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w33_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48862 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((24431 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20419 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (20419 / 20 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20419 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((20419 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w35_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5329 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (5329 / 5 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w35_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10658 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((5329 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22233 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (22233 / 20 : ℚ))
    (R_lo_num := 14777) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22233 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((22233 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w37_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23171 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (23171 / 20 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w37_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23171 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((23171 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6033 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6033 / 5 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12066 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((6033 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w39_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12557 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (12557 / 10 : ℚ))
    (R_lo_num := 963) (R_lo_den := 625)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w39_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12557 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((12557 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((26121 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (26121 / 20 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((26121 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((26121 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27149 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (27149 / 20 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27149 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((27149 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28201 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (28201 / 20 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28201 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((28201 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29279 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (29279 / 20 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29279 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((29279 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30381 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (30381 / 20 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30381 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((30381 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7877 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (7877 / 5 : ℚ))
    (R_lo_num := 16753) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15754 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((7877 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1633 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1633 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3266 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((1633 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33839 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (33839 / 20 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33839 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((33839 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7009 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7009 / 4 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7009 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((7009 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36277 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (36277 / 20 : ℚ))
    (R_lo_num := 8857) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36277 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w49_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((36277 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37537 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (37537 / 20 : ℚ))
    (R_lo_num := 17963) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37537 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w25_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((37537 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7765 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (7765 / 4 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7765 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w51_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((7765 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40143 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (40143 / 20 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40143 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((40143 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41489 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (41489 / 20 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41489 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w53_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((41489 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8573 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (8573 / 4 : ℚ))
    (R_lo_num := 18993) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8573 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w27_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((8573 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11068 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (11068 / 5 : ℚ))
    (R_lo_num := 963) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22136 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w55_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((11068 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11428 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (11428 / 5 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22856 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((11428 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47181 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (47181 / 20 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47181 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w57_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((47181 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24341 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (24341 / 10 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24341 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w29_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((24341 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50217 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (50217 / 20 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50217 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w59_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((50217 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10357 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (10357 / 4 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10357 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((10357 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13347 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (13347 / 5 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26694 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w61_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((13347 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11005 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (11005 / 4 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11005 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w31_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((11005 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2835 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2835 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5670 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w63_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((2835 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((14602 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (14602 / 5 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((29204 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((14602 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30077 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (30077 / 10 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30077 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w65_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((30077 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((61937 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (61937 / 20 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((61937 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w33_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((61937 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31879 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (31879 / 10 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31879 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w67_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((31879 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((65619 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (65619 / 20 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((65619 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w17_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((65619 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33759 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (33759 / 10 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33759 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w69_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((33759 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3473 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (3473 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6946 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w35_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((3473 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3572 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (3572 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7144 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w71_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((3572 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((36733 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (36733 / 10 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((36733 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w9_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((36733 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((45631 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (45631 / 10 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((45631 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w5_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((45631 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r2_w1_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((3941 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (3941 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w17_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5234 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (5234 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w9_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5542 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (5542 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w19_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((234 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (234 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w5_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24711 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (24711 / 100 : ℚ))
    (R_lo_num := 11821) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w21_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26311 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (26311 / 100 : ℚ))
    (R_lo_num := 11987) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6988 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (6988 / 25 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w23_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7408 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (7408 / 25 : ℚ))
    (R_lo_num := 6163) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31357 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (31357 / 100 : ℚ))
    (R_lo_num := 5) (R_lo_den := 4)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w25_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1656 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (1656 / 5 : ℚ))
    (R_lo_num := 507) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34929 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (34929 / 100 : ℚ))
    (R_lo_num := 12853) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w27_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36783 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (36783 / 100 : ℚ))
    (R_lo_num := 6517) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38681 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (38681 / 100 : ℚ))
    (R_lo_num := 13217) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w29_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40623 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (40623 / 100 : ℚ))
    (R_lo_num := 6701) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21307 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (21307 / 50 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w31_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44653 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (44653 / 100 : ℚ))
    (R_lo_num := 13781) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((23371 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (23371 / 50 : ℚ))
    (R_lo_num := 559) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w33_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48879 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (48879 / 100 : ℚ))
    (R_lo_num := 14171) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12767 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (12767 / 25 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w35_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53309 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (53309 / 100 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((55603 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (55603 / 100 : ℚ))
    (R_lo_num := 14777) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w37_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14487 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (14487 / 25 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15088 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (15088 / 25 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w39_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((62809 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (62809 / 100 : ℚ))
    (R_lo_num := 963) (R_lo_den := 625)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((65327 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (65327 / 100 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33949 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (33949 / 50 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((70529 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (70529 / 100 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18306 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (18306 / 25 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3799 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3799 / 5 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39399 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (39399 / 50 : ℚ))
    (R_lo_num := 16753) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((81679 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (81679 / 100 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((84629 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (84629 / 100 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((21911 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (21911 / 25 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22681 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (22681 / 25 : ℚ))
    (R_lo_num := 8857) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((93877 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (93877 / 100 : ℚ))
    (R_lo_num := 17963) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48549 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (48549 / 50 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10039 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (10039 / 10 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20751 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (20751 / 20 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1072 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (1072 : ℚ))
    (R_lo_num := 18993) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5536 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (5536 / 5 : ℚ))
    (R_lo_num := 963) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5716 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5716 / 5 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11799 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (11799 / 10 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2435 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (2435 / 2 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25117 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (25117 / 20 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12951 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (12951 / 10 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26703 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (26703 / 20 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13761 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (13761 / 10 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1418 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (1418 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((14607 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (14607 / 10 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7522 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (7522 / 5 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30979 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (30979 / 20 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3189 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (3189 / 2 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32821 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (32821 / 20 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33771 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (33771 / 20 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17371 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (17371 / 10 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8933 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (8933 / 5 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18373 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (18373 / 10 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((45647 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (45647 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15063 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (15063 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w23_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3937 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (3937 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16433 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (16433 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w25_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17117 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (17117 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8901 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (8901 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w27_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18487 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (18487 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19347 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (19347 / 100 : ℚ))
    (R_lo_num := 13217) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w29_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20319 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (20319 / 100 : ℚ))
    (R_lo_num := 6701) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10657 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (10657 / 50 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w31_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11167 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (11167 / 50 : ℚ))
    (R_lo_num := 13781) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((23379 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (23379 / 100 : ℚ))
    (R_lo_num := 559) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w33_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6112 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (6112 / 25 : ℚ))
    (R_lo_num := 14171) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25543 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (25543 / 100 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w35_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26663 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (26663 / 100 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27811 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (27811 / 100 : ℚ))
    (R_lo_num := 14777) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w37_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7246 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (7246 / 25 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30187 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (30187 / 100 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w39_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6283 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (6283 / 20 : ℚ))
    (R_lo_num := 963) (R_lo_den := 625)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1307 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1307 / 4 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33961 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (33961 / 100 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35277 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (35277 / 100 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1465 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (1465 / 4 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38003 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (38003 / 100 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39413 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (39413 / 100 : ℚ))
    (R_lo_num := 16753) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20427 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (20427 / 50 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42329 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (42329 / 100 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((43837 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (43837 / 100 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22689 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (22689 / 50 : ℚ))
    (R_lo_num := 8857) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9391 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (9391 / 20 : ℚ))
    (R_lo_num := 17963) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24283 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (24283 / 50 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25107 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (25107 / 50 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25949 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (25949 / 50 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((53619 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (53619 / 100 : ℚ))
    (R_lo_num := 18993) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2769 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (2769 / 5 : ℚ))
    (R_lo_num := 963) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2859 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2859 / 5 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29509 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (29509 / 50 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15224 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (15224 / 25 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15704 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (15704 / 25 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32389 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (32389 / 50 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33391 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (33391 / 50 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6883 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (6883 / 10 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2837 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2837 / 4 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((73061 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (73061 / 100 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37623 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (37623 / 50 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((77477 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (77477 / 100 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39877 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (39877 / 50 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41041 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (41041 / 50 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42229 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (42229 / 50 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43443 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (43443 / 50 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((89363 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (89363 / 100 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((45949 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (45949 / 50 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((22831 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (22831 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5741 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (5741 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 8477) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w31_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11913 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (11913 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 17591) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((12347 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (12347 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 36463) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w33_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12783 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (12783 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 151) (s2_lo_den := 40)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13221 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (13221 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 9761) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w35_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13661 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (13661 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 8069) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3526 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (3526 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 41651) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w37_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14547 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (14547 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 537) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7549 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (7549 / 50 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w39_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15713 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (15713 / 100 : ℚ))
    (R_lo_num := 963) (R_lo_den := 625)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16343 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (16343 / 100 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8493 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (8493 / 50 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4411 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4411 / 25 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18319 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (18319 / 100 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4752 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4752 / 25 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19713 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (19713 / 100 : ℚ))
    (R_lo_num := 16753) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10217 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (10217 / 50 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5293 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (5293 / 25 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10963 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (10963 / 50 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22697 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (22697 / 100 : ℚ))
    (R_lo_num := 8857) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11743 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (11743 / 50 : ℚ))
    (R_lo_num := 17963) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24291 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (24291 / 100 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6279 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6279 / 25 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12979 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (12979 / 50 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26819 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (26819 / 100 : ℚ))
    (R_lo_num := 18993) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((277 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (277 : ℚ))
    (R_lo_num := 963) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((286 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (286 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29519 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (29519 / 100 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30459 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (30459 / 100 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31419 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (31419 / 100 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((324 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (324 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33403 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (33403 / 100 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34427 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (34427 / 100 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1419 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (1419 / 4 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((36543 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (36543 / 100 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9409 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (9409 / 25 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9688 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (9688 / 25 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39891 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (39891 / 100 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8211 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (8211 / 20 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10561 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (10561 / 25 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21729 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (21729 / 50 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44697 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (44697 / 100 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9193 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (9193 / 20 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((57099 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (57099 / 100 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1693 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1693 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8677 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (8677 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2222 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2222 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4581 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (4581 / 50 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9507 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (9507 / 100 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((493 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (493 / 5 : ℚ))
    (R_lo_num := 16753) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((511 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (511 / 5 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10589 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (10589 / 100 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10967 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (10967 / 100 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2838 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2838 / 25 : ℚ))
    (R_lo_num := 8857) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11747 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (11747 / 100 : ℚ))
    (R_lo_num := 17963) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((243 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (243 / 2 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6281 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6281 / 50 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12983 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (12983 / 100 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6707 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (6707 / 50 : ℚ))
    (R_lo_num := 18993) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6927 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (6927 / 50 : ℚ))
    (R_lo_num := 963) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2861 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2861 / 20 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2953 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (2953 / 20 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7617 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (7617 / 50 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3143 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (3143 / 20 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8103 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (8103 / 50 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16707 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (16707 / 100 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17219 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (17219 / 100 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17743 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (17743 / 100 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((9139 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (9139 / 50 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((753 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (753 / 4 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19383 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (19383 / 100 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4988 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (4988 / 25 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4107 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (4107 / 20 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21129 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (21129 / 100 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21737 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (21737 / 100 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5589 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (5589 / 25 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2299 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (2299 / 10 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1428 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1428 / 5 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2353 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2353 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1206 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1206 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4941 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4941 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5059 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (5059 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5177 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5177 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2647 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2647 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1353 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1353 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((553 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (553 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5647 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5647 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1153 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1153 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5883 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (5883 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6077 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (6077 / 100 : ℚ))
    (R_lo_num := 3643) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6283 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6283 / 100 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3247 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (3247 / 50 : ℚ))
    (R_lo_num := 1873) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6709 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (6709 / 100 : ℚ))
    (R_lo_num := 18993) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6929 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (6929 / 100 : ℚ))
    (R_lo_num := 963) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1431 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1431 / 20 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1477 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (1477 / 20 : ℚ))
    (R_lo_num := 3961) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((381 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (381 / 5 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((393 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (393 / 5 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1621 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1621 / 20 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2089 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (2089 / 25 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2153 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (2153 / 25 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((355 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (355 / 4 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((4571 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (4571 / 50 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1883 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (1883 / 20 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4847 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (4847 / 50 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9979 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (9979 / 100 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10271 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (10271 / 100 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2642 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (2642 / 25 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2718 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2718 / 25 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5591 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (5591 / 50 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11499 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (11499 / 100 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((2857 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (2857 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((654 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (654 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w41_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1341 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1341 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2747 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2747 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w43_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((703 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (703 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1439 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1439 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w45_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2943 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2943 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3009 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3009 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w47_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1537 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1537 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((157 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (157 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w49_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((641 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (641 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w25_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((327 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (327 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w51_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((834 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (834 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3401 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3401 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w53_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3467 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (3467 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w27_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((883 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (883 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w55_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3597 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (3597 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3663 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3663 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w57_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((932 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (932 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w29_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3811 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (3811 / 100 : ℚ))
    (R_lo_num := 20083) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w59_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3931 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (3931 / 100 : ℚ))
    (R_lo_num := 4073) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2027 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (2027 / 50 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w61_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4179 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (4179 / 100 : ℚ))
    (R_lo_num := 20941) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w31_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1077 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1077 / 25 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w63_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4439 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (4439 / 100 : ℚ))
    (R_lo_num := 10767) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1143 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1143 / 25 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w65_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4709 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (4709 / 100 : ℚ))
    (R_lo_num := 22143) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w33_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4849 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (4849 / 100 : ℚ))
    (R_lo_num := 11227) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w67_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4991 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (4991 / 100 : ℚ))
    (R_lo_num := 22769) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w17_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5137 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (5137 / 100 : ℚ))
    (R_lo_num := 23089) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w69_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2643 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (2643 / 50 : ℚ))
    (R_lo_num := 23413) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w35_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2719 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2719 / 50 : ℚ))
    (R_lo_num := 11871) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w71_16 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5593 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (5593 / 100 : ℚ))
    (R_lo_num := 963) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5751 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5751 / 100 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1429 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1429 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low11 : List SchurWEntry := [
    ⟨11, 0, (3 / 4 : ℚ), (13291 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (7 / 8 : ℚ), (31807 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (1 : ℚ), (37381 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (17 / 16 : ℚ), (1611 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (9 / 8 : ℚ), (21621 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (19 / 16 : ℚ), (46287 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (5 / 4 : ℚ), (9881 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (21 / 16 : ℚ), (26302 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (11 / 8 : ℚ), (11177 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (23 / 16 : ℚ), (59243 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (3 / 2 : ℚ), (62691 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (25 / 16 : ℚ), (33109 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (13 / 8 : ℚ), (34917 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (27 / 16 : ℚ), (73541 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (7 / 4 : ℚ), (15467 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (29 / 16 : ℚ), (40609 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (15 / 8 : ℚ), (42599 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (31 / 16 : ℚ), (3571 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (2 : ℚ), (46726 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (33 / 16 : ℚ), (48862 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (17 / 8 : ℚ), (20419 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (35 / 16 : ℚ), (10658 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (9 / 4 : ℚ), (22233 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (37 / 16 : ℚ), (23171 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (19 / 8 : ℚ), (12066 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (39 / 16 : ℚ), (12557 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (5 / 2 : ℚ), (26121 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (41 / 16 : ℚ), (27149 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (21 / 8 : ℚ), (28201 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (43 / 16 : ℚ), (29279 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (11 / 4 : ℚ), (30381 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (45 / 16 : ℚ), (15754 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (23 / 8 : ℚ), (3266 : ℚ), .directW⟩,
    ⟨11, 0, (47 / 16 : ℚ), (33839 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (3 : ℚ), (7009 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (49 / 16 : ℚ), (36277 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (25 / 8 : ℚ), (37537 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (51 / 16 : ℚ), (7765 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (13 / 4 : ℚ), (40143 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (53 / 16 : ℚ), (41489 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (27 / 8 : ℚ), (8573 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (55 / 16 : ℚ), (22136 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (7 / 2 : ℚ), (22856 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (57 / 16 : ℚ), (47181 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (29 / 8 : ℚ), (24341 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (59 / 16 : ℚ), (50217 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (15 / 4 : ℚ), (10357 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (61 / 16 : ℚ), (26694 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (31 / 8 : ℚ), (11005 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (63 / 16 : ℚ), (5670 : ℚ), .directW⟩,
    ⟨11, 0, (4 : ℚ), (29204 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (65 / 16 : ℚ), (30077 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (33 / 8 : ℚ), (61937 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (67 / 16 : ℚ), (31879 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (17 / 4 : ℚ), (65619 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (69 / 16 : ℚ), (33759 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (35 / 8 : ℚ), (6946 : ℚ), .directW⟩,
    ⟨11, 0, (71 / 16 : ℚ), (7144 : ℚ), .directW⟩,
    ⟨11, 0, (9 / 2 : ℚ), (36733 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (5 : ℚ), (45631 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (1 : ℚ), (3941 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (17 / 16 : ℚ), (5234 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (9 / 8 : ℚ), (5542 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (19 / 16 : ℚ), (234 : ℚ), .directW⟩,
    ⟨11, 2, (5 / 4 : ℚ), (24711 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (21 / 16 : ℚ), (26311 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (11 / 8 : ℚ), (6988 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (23 / 16 : ℚ), (7408 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (3 / 2 : ℚ), (31357 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (25 / 16 : ℚ), (1656 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (13 / 8 : ℚ), (34929 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (27 / 16 : ℚ), (36783 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (7 / 4 : ℚ), (38681 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (29 / 16 : ℚ), (40623 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (15 / 8 : ℚ), (21307 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (31 / 16 : ℚ), (44653 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (2 : ℚ), (23371 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (33 / 16 : ℚ), (48879 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (17 / 8 : ℚ), (12767 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (35 / 16 : ℚ), (53309 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (9 / 4 : ℚ), (55603 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (37 / 16 : ℚ), (14487 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (19 / 8 : ℚ), (15088 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (39 / 16 : ℚ), (62809 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (5 / 2 : ℚ), (65327 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (41 / 16 : ℚ), (33949 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (21 / 8 : ℚ), (70529 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (43 / 16 : ℚ), (18306 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (11 / 4 : ℚ), (3799 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (45 / 16 : ℚ), (39399 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (23 / 8 : ℚ), (81679 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (47 / 16 : ℚ), (84629 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (3 : ℚ), (21911 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (49 / 16 : ℚ), (22681 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (25 / 8 : ℚ), (93877 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (51 / 16 : ℚ), (48549 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (13 / 4 : ℚ), (10039 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (53 / 16 : ℚ), (20751 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (27 / 8 : ℚ), (1072 : ℚ), .directW⟩,
    ⟨11, 2, (55 / 16 : ℚ), (5536 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (7 / 2 : ℚ), (5716 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (57 / 16 : ℚ), (11799 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (29 / 8 : ℚ), (2435 / 2 : ℚ), .directW⟩,
    ⟨11, 2, (59 / 16 : ℚ), (25117 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (15 / 4 : ℚ), (12951 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (61 / 16 : ℚ), (26703 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (31 / 8 : ℚ), (13761 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (63 / 16 : ℚ), (1418 : ℚ), .directW⟩,
    ⟨11, 2, (4 : ℚ), (14607 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (65 / 16 : ℚ), (7522 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (33 / 8 : ℚ), (30979 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (67 / 16 : ℚ), (3189 / 2 : ℚ), .directW⟩,
    ⟨11, 2, (17 / 4 : ℚ), (32821 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (69 / 16 : ℚ), (33771 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (35 / 8 : ℚ), (17371 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (71 / 16 : ℚ), (8933 / 5 : ℚ), .directW⟩,
    ⟨11, 2, (9 / 2 : ℚ), (18373 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (5 : ℚ), (45647 / 20 : ℚ), .directW⟩,
    ⟨11, 3, (11 / 8 : ℚ), (15063 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (23 / 16 : ℚ), (3937 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (3 / 2 : ℚ), (16433 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (25 / 16 : ℚ), (17117 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (13 / 8 : ℚ), (8901 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (27 / 16 : ℚ), (18487 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (7 / 4 : ℚ), (19347 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (29 / 16 : ℚ), (20319 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (15 / 8 : ℚ), (10657 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (31 / 16 : ℚ), (11167 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (2 : ℚ), (23379 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (33 / 16 : ℚ), (6112 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (17 / 8 : ℚ), (25543 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (35 / 16 : ℚ), (26663 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (9 / 4 : ℚ), (27811 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (37 / 16 : ℚ), (7246 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (19 / 8 : ℚ), (30187 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (39 / 16 : ℚ), (6283 / 20 : ℚ), .directW⟩,
    ⟨11, 3, (5 / 2 : ℚ), (1307 / 4 : ℚ), .directW⟩,
    ⟨11, 3, (41 / 16 : ℚ), (33961 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (21 / 8 : ℚ), (35277 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (43 / 16 : ℚ), (1465 / 4 : ℚ), .directW⟩,
    ⟨11, 3, (11 / 4 : ℚ), (38003 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (45 / 16 : ℚ), (39413 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (23 / 8 : ℚ), (20427 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (47 / 16 : ℚ), (42329 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (3 : ℚ), (43837 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (49 / 16 : ℚ), (22689 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (25 / 8 : ℚ), (9391 / 20 : ℚ), .directW⟩,
    ⟨11, 3, (51 / 16 : ℚ), (24283 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (13 / 4 : ℚ), (25107 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (53 / 16 : ℚ), (25949 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (27 / 8 : ℚ), (53619 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (55 / 16 : ℚ), (2769 / 5 : ℚ), .directW⟩,
    ⟨11, 3, (7 / 2 : ℚ), (2859 / 5 : ℚ), .directW⟩,
    ⟨11, 3, (57 / 16 : ℚ), (29509 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (29 / 8 : ℚ), (15224 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (59 / 16 : ℚ), (15704 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (15 / 4 : ℚ), (32389 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (61 / 16 : ℚ), (33391 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (31 / 8 : ℚ), (6883 / 10 : ℚ), .directW⟩,
    ⟨11, 3, (63 / 16 : ℚ), (2837 / 4 : ℚ), .directW⟩,
    ⟨11, 3, (4 : ℚ), (73061 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (65 / 16 : ℚ), (37623 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (33 / 8 : ℚ), (77477 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (67 / 16 : ℚ), (39877 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (17 / 4 : ℚ), (41041 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (69 / 16 : ℚ), (42229 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (35 / 8 : ℚ), (43443 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (71 / 16 : ℚ), (89363 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (9 / 2 : ℚ), (45949 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (5 : ℚ), (22831 / 20 : ℚ), .directW⟩,
    ⟨11, 4, (15 / 8 : ℚ), (5741 / 50 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (31 / 16 : ℚ), (11913 / 100 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (2 : ℚ), (12347 / 100 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (33 / 16 : ℚ), (12783 / 100 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (17 / 8 : ℚ), (13221 / 100 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (35 / 16 : ℚ), (13661 / 100 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (9 / 4 : ℚ), (3526 / 25 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (37 / 16 : ℚ), (14547 / 100 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (19 / 8 : ℚ), (7549 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (39 / 16 : ℚ), (15713 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (5 / 2 : ℚ), (16343 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (41 / 16 : ℚ), (8493 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (21 / 8 : ℚ), (4411 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (43 / 16 : ℚ), (18319 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (11 / 4 : ℚ), (4752 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (45 / 16 : ℚ), (19713 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (23 / 8 : ℚ), (10217 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (47 / 16 : ℚ), (5293 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (3 : ℚ), (10963 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (49 / 16 : ℚ), (22697 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (25 / 8 : ℚ), (11743 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (51 / 16 : ℚ), (24291 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (13 / 4 : ℚ), (6279 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (53 / 16 : ℚ), (12979 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (27 / 8 : ℚ), (26819 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (55 / 16 : ℚ), (277 : ℚ), .directW⟩,
    ⟨11, 4, (7 / 2 : ℚ), (286 : ℚ), .directW⟩,
    ⟨11, 4, (57 / 16 : ℚ), (29519 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (29 / 8 : ℚ), (30459 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (59 / 16 : ℚ), (31419 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (15 / 4 : ℚ), (324 : ℚ), .directW⟩,
    ⟨11, 4, (61 / 16 : ℚ), (33403 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (31 / 8 : ℚ), (34427 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (63 / 16 : ℚ), (1419 / 4 : ℚ), .directW⟩,
    ⟨11, 4, (4 : ℚ), (36543 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (65 / 16 : ℚ), (9409 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (33 / 8 : ℚ), (9688 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (67 / 16 : ℚ), (39891 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (17 / 4 : ℚ), (8211 / 20 : ℚ), .directW⟩,
    ⟨11, 4, (69 / 16 : ℚ), (10561 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (35 / 8 : ℚ), (21729 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (71 / 16 : ℚ), (44697 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (9 / 2 : ℚ), (9193 / 20 : ℚ), .directW⟩,
    ⟨11, 4, (5 : ℚ), (57099 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (5 / 2 : ℚ), (1693 / 20 : ℚ), .directW⟩,
    ⟨11, 5, (41 / 16 : ℚ), (8677 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (21 / 8 : ℚ), (2222 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (43 / 16 : ℚ), (4581 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (11 / 4 : ℚ), (9507 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (45 / 16 : ℚ), (493 / 5 : ℚ), .directW⟩,
    ⟨11, 5, (23 / 8 : ℚ), (511 / 5 : ℚ), .directW⟩,
    ⟨11, 5, (47 / 16 : ℚ), (10589 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (3 : ℚ), (10967 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (49 / 16 : ℚ), (2838 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (25 / 8 : ℚ), (11747 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (51 / 16 : ℚ), (243 / 2 : ℚ), .directW⟩,
    ⟨11, 5, (13 / 4 : ℚ), (6281 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (53 / 16 : ℚ), (12983 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (27 / 8 : ℚ), (6707 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (55 / 16 : ℚ), (6927 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (7 / 2 : ℚ), (2861 / 20 : ℚ), .directW⟩,
    ⟨11, 5, (57 / 16 : ℚ), (2953 / 20 : ℚ), .directW⟩,
    ⟨11, 5, (29 / 8 : ℚ), (7617 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (59 / 16 : ℚ), (3143 / 20 : ℚ), .directW⟩,
    ⟨11, 5, (15 / 4 : ℚ), (8103 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (61 / 16 : ℚ), (16707 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (31 / 8 : ℚ), (17219 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (63 / 16 : ℚ), (17743 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (4 : ℚ), (9139 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (65 / 16 : ℚ), (753 / 4 : ℚ), .directW⟩,
    ⟨11, 5, (33 / 8 : ℚ), (19383 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (67 / 16 : ℚ), (4988 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (17 / 4 : ℚ), (4107 / 20 : ℚ), .directW⟩,
    ⟨11, 5, (69 / 16 : ℚ), (21129 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (35 / 8 : ℚ), (21737 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (71 / 16 : ℚ), (5589 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (9 / 2 : ℚ), (2299 / 10 : ℚ), .directW⟩,
    ⟨11, 5, (5 : ℚ), (1428 / 5 : ℚ), .directW⟩,
    ⟨11, 6, (5 / 2 : ℚ), (2353 / 50 : ℚ), .directW⟩,
    ⟨11, 6, (41 / 16 : ℚ), (1206 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (21 / 8 : ℚ), (4941 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (43 / 16 : ℚ), (5059 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (11 / 4 : ℚ), (5177 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (45 / 16 : ℚ), (2647 / 50 : ℚ), .directW⟩,
    ⟨11, 6, (23 / 8 : ℚ), (1353 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (47 / 16 : ℚ), (553 / 10 : ℚ), .directW⟩,
    ⟨11, 6, (3 : ℚ), (5647 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (49 / 16 : ℚ), (1153 / 20 : ℚ), .directW⟩,
    ⟨11, 6, (25 / 8 : ℚ), (5883 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (51 / 16 : ℚ), (6077 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (13 / 4 : ℚ), (6283 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (53 / 16 : ℚ), (3247 / 50 : ℚ), .directW⟩,
    ⟨11, 6, (27 / 8 : ℚ), (6709 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (55 / 16 : ℚ), (6929 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (7 / 2 : ℚ), (1431 / 20 : ℚ), .directW⟩,
    ⟨11, 6, (57 / 16 : ℚ), (1477 / 20 : ℚ), .directW⟩,
    ⟨11, 6, (29 / 8 : ℚ), (381 / 5 : ℚ), .directW⟩,
    ⟨11, 6, (59 / 16 : ℚ), (393 / 5 : ℚ), .directW⟩,
    ⟨11, 6, (15 / 4 : ℚ), (1621 / 20 : ℚ), .directW⟩,
    ⟨11, 6, (61 / 16 : ℚ), (2089 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (31 / 8 : ℚ), (2153 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (63 / 16 : ℚ), (355 / 4 : ℚ), .directW⟩,
    ⟨11, 6, (4 : ℚ), (4571 / 50 : ℚ), .directW⟩,
    ⟨11, 6, (65 / 16 : ℚ), (1883 / 20 : ℚ), .directW⟩,
    ⟨11, 6, (33 / 8 : ℚ), (4847 / 50 : ℚ), .directW⟩,
    ⟨11, 6, (67 / 16 : ℚ), (9979 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (17 / 4 : ℚ), (10271 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (69 / 16 : ℚ), (2642 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (35 / 8 : ℚ), (2718 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (71 / 16 : ℚ), (5591 / 50 : ℚ), .directW⟩,
    ⟨11, 6, (9 / 2 : ℚ), (11499 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (5 : ℚ), (2857 / 20 : ℚ), .directW⟩,
    ⟨11, 7, (5 / 2 : ℚ), (654 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (41 / 16 : ℚ), (1341 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (21 / 8 : ℚ), (2747 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (43 / 16 : ℚ), (703 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (11 / 4 : ℚ), (1439 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (45 / 16 : ℚ), (2943 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (23 / 8 : ℚ), (3009 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (47 / 16 : ℚ), (1537 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (3 : ℚ), (157 / 5 : ℚ), .directW⟩,
    ⟨11, 7, (49 / 16 : ℚ), (641 / 20 : ℚ), .directW⟩,
    ⟨11, 7, (25 / 8 : ℚ), (327 / 10 : ℚ), .directW⟩,
    ⟨11, 7, (51 / 16 : ℚ), (834 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (13 / 4 : ℚ), (3401 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (53 / 16 : ℚ), (3467 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (27 / 8 : ℚ), (883 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (55 / 16 : ℚ), (3597 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (7 / 2 : ℚ), (3663 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (57 / 16 : ℚ), (932 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (29 / 8 : ℚ), (3811 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (59 / 16 : ℚ), (3931 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (15 / 4 : ℚ), (2027 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (61 / 16 : ℚ), (4179 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (31 / 8 : ℚ), (1077 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (63 / 16 : ℚ), (4439 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (4 : ℚ), (1143 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (65 / 16 : ℚ), (4709 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (33 / 8 : ℚ), (4849 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (67 / 16 : ℚ), (4991 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (17 / 4 : ℚ), (5137 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (69 / 16 : ℚ), (2643 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (35 / 8 : ℚ), (2719 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (71 / 16 : ℚ), (5593 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (9 / 2 : ℚ), (5751 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (5 : ℚ), (1429 / 20 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
