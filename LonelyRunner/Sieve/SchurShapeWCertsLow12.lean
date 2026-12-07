module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 12..12)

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

def botGrid_12_c1 : List GridPt := [
    ⟨73, 2048, 1, 2, 1, 1⟩,
    ⟨219, 4096, 1, 2, 1, 1⟩,
    ⟨265, 4096, 1, 2, 1, 1⟩,
    ⟨37, 512, 1, 2, 1, 1⟩,
    ⟨5, 64, 1, 2, 1, 1⟩,
    ⟨169, 2048, 1, 2, 1, 1⟩,
    ⟨353, 4096, 1, 2, 1, 1⟩,
    ⟨365, 4096, 1, 2, 1, 1⟩,
    ⟨375, 4096, 1, 2, 1, 1⟩,
    ⟨3, 32, 1, 2, 1, 1⟩,
    ⟨49, 512, 1, 2, 1, 1⟩,
    ⟨399, 4096, 1, 2, 1, 1⟩,
    ⟨405, 4096, 1, 2, 1, 1⟩,
    ⟨205, 2048, 1, 2, 1, 1⟩,
    ⟨13, 128, 1, 2, 1, 1⟩,
    ⟨105, 1024, 1, 2, 1, 1⟩,
    ⟨425, 4096, 1, 2, 1, 1⟩,
    ⟨429, 4096, 1, 2, 1, 1⟩,
    ⟨433, 4096, 1, 2, 1, 1⟩,
    ⟨437, 4096, 1, 2, 1, 1⟩,
    ⟨55, 512, 1, 2, 1, 1⟩,
    ⟨111, 1024, 1, 2, 1, 1⟩,
    ⟨447, 4096, 1, 2, 1, 1⟩,
    ⟨225, 2048, 1, 2, 1, 1⟩,
    ⟨453, 4096, 1, 2, 1, 1⟩,
    ⟨57, 512, 1, 2, 1, 1⟩,
    ⟨115, 1024, 1, 2, 1, 1⟩,
    ⟨463, 4096, 1, 2, 1, 1⟩,
    ⟨233, 2048, 1, 2, 1, 1⟩,
    ⟨469, 4096, 1, 2, 1, 1⟩,
    ⟨59, 512, 1, 2, 1, 1⟩,
    ⟨475, 4096, 1, 2, 1, 1⟩,
    ⟨239, 2048, 1, 2, 1, 1⟩,
    ⟨481, 4096, 1, 2, 1, 1⟩,
    ⟨121, 1024, 1, 2, 1, 1⟩,
    ⟨487, 4096, 1, 2, 1, 1⟩,
    ⟨491, 4096, 1, 2, 1, 1⟩,
    ⟨247, 2048, 1, 2, 1, 1⟩,
    ⟨249, 2048, 1, 2, 1, 1⟩,
    ⟨251, 2048, 1, 2, 1, 1⟩,
    ⟨253, 2048, 1, 2, 1, 1⟩,
    ⟨255, 2048, 1, 2, 1, 1⟩,
    ⟨515, 4096, 1, 2, 1, 1⟩,
    ⟨65, 512, 1, 2, 1, 1⟩,
    ⟨525, 4096, 1, 2, 1, 1⟩,
    ⟨531, 4096, 1, 2, 1, 1⟩,
    ⟨537, 4096, 1, 2, 1, 1⟩,
    ⟨17, 128, 1, 2, 1, 1⟩,
    ⟨69, 512, 1, 2, 1, 1⟩,
    ⟨561, 4096, 1, 2, 1, 1⟩,
    ⟨143, 1024, 1, 2, 1, 1⟩,
    ⟨583, 4096, 1, 2, 1, 1⟩,
    ⟨597, 4096, 1, 2, 1, 1⟩,
    ⟨307, 2048, 1, 2, 1, 1⟩,
    ⟨635, 4096, 1, 2, 1, 1⟩,
    ⟨165, 1024, 1, 2, 1, 1⟩,
    ⟨347, 2048, 1, 2, 1, 1⟩,
    ⟨369, 2048, 1, 2, 1, 1⟩,
    ⟨801, 4096, 1, 2, 1, 1⟩,
    ⟨7, 32, 1, 2, 1, 1⟩,
    ⟨1053, 4096, 1, 2, 1, 1⟩,
    ⟨673, 2048, 1, 2, 1, 1⟩,
    ⟨2019, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_12_c1 : checkBotGridOk 12 1 1 87119 50000 botGrid_12_c1 = true := by
  decide +kernel

def botGrid_12_copt : List GridPt := [
    ⟨157, 4096, 3, 2000, 50023, 50000⟩,
    ⟨121, 2048, 13, 4000, 50049, 50000⟩,
    ⟨299, 4096, 19, 4000, 6259, 6250⟩,
    ⟨343, 4096, 1, 160, 25047, 25000⟩,
    ⟨95, 1024, 3, 400, 50113, 50000⟩,
    ⟨103, 1024, 17, 2000, 3133, 3125⟩,
    ⟨221, 2048, 39, 4000, 50147, 50000⟩,
    ⟨471, 4096, 11, 1000, 25083, 25000⟩,
    ⟨125, 1024, 49, 4000, 10037, 10000⟩,
    ⟨265, 2048, 27, 2000, 50203, 50000⟩,
    ⟨281, 2048, 3, 200, 25113, 25000⟩,
    ⟨599, 4096, 17, 1000, 3141, 3125⟩,
    ⟨321, 2048, 77, 4000, 5029, 5000⟩,
    ⟨347, 2048, 11, 500, 12583, 12500⟩,
    ⟨95, 512, 13, 500, 6299, 6250⟩,
    ⟨849, 4096, 63, 2000, 2019, 2000⟩,
    ⟨61, 256, 1, 25, 12651, 12500⟩,
    ⟨73, 256, 219, 4000, 50829, 50000⟩,
    ⟨1481, 4096, 329, 4000, 41, 40⟩,
    ⟨501, 1024, 551, 4000, 52111, 50000⟩,
    ⟨2799, 4096, 123, 500, 53831, 50000⟩,
    ⟨3631, 4096, 791, 2000, 28151, 25000⟩,
    ⟨4039, 4096, 389, 800, 3616, 3125⟩,
    ⟨2047, 2048, 1999, 4000, 58091, 50000⟩,
    ⟨4095, 4096, 1, 2, 11619, 10000⟩,
    ⟨1, 1, 1, 2, 11619, 10000⟩
  ]

theorem botGridOk_12_copt : checkBotGridOk 12 27 20 86043 50000 botGrid_12_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem directW_12_r1_w3_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((337 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (337 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w3_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((674 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w3_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((337 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w7_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9829 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (9829 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w7_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19658 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((9829 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w1_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((45533 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (45533 / 100 : ℚ))
    (R_lo_num := 5809) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w1_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((45533 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((45533 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w17_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9859 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (9859 / 20 : ℚ))
    (R_lo_num := 5919) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w17_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9859 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w17_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((9859 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w9_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((53187 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (53187 / 100 : ℚ))
    (R_lo_num := 12063) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w9_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((53187 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((53187 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w19_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57203 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (57203 / 100 : ℚ))
    (R_lo_num := 12291) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w19_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57203 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w19_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((57203 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w5_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12271 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (12271 / 20 : ℚ))
    (R_lo_num := 3131) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w5_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12271 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((12271 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w21_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32821 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (32821 / 50 : ℚ))
    (R_lo_num := 12761) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w21_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32821 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w21_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((32821 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((70067 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (70067 / 100 : ℚ))
    (R_lo_num := 6501) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((70067 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((70067 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w23_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((74643 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (74643 / 100 : ℚ))
    (R_lo_num := 13249) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w23_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((74643 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w23_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((74643 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19841 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (19841 / 25 : ℚ))
    (R_lo_num := 27) (R_lo_den := 20)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39682 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((19841 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w25_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21058 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (21058 / 25 : ℚ))
    (R_lo_num := 2751) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w25_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42116 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w25_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((21058 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22316 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (22316 / 25 : ℚ))
    (R_lo_num := 876) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44632 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((22316 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w27_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1889 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (1889 / 2 : ℚ))
    (R_lo_num := 14281) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w27_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1889 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((1889 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((998 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (998 : ℚ))
    (R_lo_num := 14551) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1996 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((998 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w29_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4213 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (4213 / 4 : ℚ))
    (R_lo_num := 14827) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w29_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4213 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((4213 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5551 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (5551 / 5 : ℚ))
    (R_lo_num := 3777) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11102 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((5551 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w31_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11689 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (11689 / 10 : ℚ))
    (R_lo_num := 7697) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w31_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11689 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((11689 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((24589 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (24589 / 20 : ℚ))
    (R_lo_num := 3137) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((24589 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((24589 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w33_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25837 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (25837 / 20 : ℚ))
    (R_lo_num := 7991) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w33_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25837 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((25837 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5425 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (5425 / 4 : ℚ))
    (R_lo_num := 3257) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5425 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((5425 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w35_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28451 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (28451 / 20 : ℚ))
    (R_lo_num := 16593) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w35_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28451 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((28451 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14909 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (14909 / 10 : ℚ))
    (R_lo_num := 16907) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14909 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((14909 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w37_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15613 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (15613 / 10 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w37_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15613 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((15613 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32677 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (32677 / 20 : ℚ))
    (R_lo_num := 17553) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32677 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((32677 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w39_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34173 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (34173 / 20 : ℚ))
    (R_lo_num := 8943) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w39_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34173 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((34173 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((35713 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (35713 / 20 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((35713 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((35713 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37299 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (37299 / 20 : ℚ))
    (R_lo_num := 1857) (R_lo_den := 1000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37299 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((37299 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38931 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (38931 / 20 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38931 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((38931 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10153 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (10153 / 5 : ℚ))
    (R_lo_num := 19279) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20306 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((10153 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10586 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (10586 / 5 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21172 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((10586 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22063 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (22063 / 10 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22063 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((22063 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45961 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (45961 / 20 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45961 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((45961 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47851 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (47851 / 20 : ℚ))
    (R_lo_num := 10391) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47851 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((47851 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((49793 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (49793 / 20 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((49793 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((49793 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51793 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (51793 / 20 : ℚ))
    (R_lo_num := 2697) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51793 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w49_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((51793 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5385 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (5385 / 2 : ℚ))
    (R_lo_num := 1374) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5385 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w25_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((5385 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((55969 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (55969 / 20 : ℚ))
    (R_lo_num := 22401) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((55969 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w51_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((55969 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29073 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (29073 / 10 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29073 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((29073 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30193 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (30193 / 10 : ℚ))
    (R_lo_num := 23257) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30193 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w53_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((30193 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((62689 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (62689 / 20 : ℚ))
    (R_lo_num := 23697) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((62689 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w27_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((62689 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3253 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (3253 : ℚ))
    (R_lo_num := 12073) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6506 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w55_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((3253 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((67497 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (67497 / 20 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((67497 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((67497 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70003 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (70003 / 20 : ℚ))
    (R_lo_num := 25069) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70003 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w57_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((70003 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((72581 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (72581 / 20 : ℚ))
    (R_lo_num := 3193) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((72581 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w29_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((72581 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((75229 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (75229 / 20 : ℚ))
    (R_lo_num := 26027) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((75229 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w59_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((75229 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((77953 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (77953 / 20 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((77953 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((77953 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20188 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (20188 / 5 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40376 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w61_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((20188 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((83631 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (83631 / 20 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((83631 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w31_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((83631 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21647 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (21647 / 5 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43294 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w63_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((21647 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((22407 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (22407 / 5 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((44814 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((22407 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46377 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (46377 / 10 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46377 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w65_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((46377 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((95963 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (95963 / 20 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((95963 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w33_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((95963 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((99261 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (99261 / 20 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((99261 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w67_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((99261 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25663 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (25663 / 5 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((51326 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w17_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((25663 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26533 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (26533 / 5 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53066 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w69_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((26533 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((109711 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (109711 / 20 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((109711 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w35_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((109711 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56691 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (56691 / 10 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56691 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w71_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((56691 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((117159 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (117159 / 20 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((117159 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w9_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((117159 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15125 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15125 / 2 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15125 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w5_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((15125 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((48328 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (48328 / 5 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((96656 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w11_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((48328 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r2_w1_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((6447 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (6447 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w17_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((274 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (274 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w9_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7253 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (7253 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w19_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7656 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (7656 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w5_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6447 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (6447 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w21_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33847 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (33847 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35459 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (35459 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w23_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37331 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (37331 / 100 : ℚ))
    (R_lo_num := 13249) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9923 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (9923 / 25 : ℚ))
    (R_lo_num := 27) (R_lo_den := 20)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w25_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42127 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (42127 / 100 : ℚ))
    (R_lo_num := 2751) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11161 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (11161 / 25 : ℚ))
    (R_lo_num := 876) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w27_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47237 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (47237 / 100 : ℚ))
    (R_lo_num := 14281) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((49913 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (49913 / 100 : ℚ))
    (R_lo_num := 14551) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w29_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13169 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (13169 / 25 : ℚ))
    (R_lo_num := 14827) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27763 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (27763 / 50 : ℚ))
    (R_lo_num := 3777) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w31_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((58463 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (58463 / 100 : ℚ))
    (R_lo_num := 7697) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((61489 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (61489 / 100 : ℚ))
    (R_lo_num := 3137) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w33_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16153 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (16153 / 25 : ℚ))
    (R_lo_num := 7991) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16958 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (16958 / 25 : ℚ))
    (R_lo_num := 3257) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w35_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((71147 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (71147 / 100 : ℚ))
    (R_lo_num := 16593) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14913 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (14913 / 20 : ℚ))
    (R_lo_num := 16907) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w37_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((78087 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (78087 / 100 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16343 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (16343 / 20 : ℚ))
    (R_lo_num := 17553) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w39_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21364 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (21364 / 25 : ℚ))
    (R_lo_num := 8943) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((89309 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (89309 / 100 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46637 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (46637 / 50 : ℚ))
    (R_lo_num := 1857) (R_lo_den := 1000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19471 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (19471 / 20 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20311 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (20311 / 20 : ℚ))
    (R_lo_num := 19279) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21177 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (21177 / 20 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22069 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (22069 / 20 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11493 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (11493 / 10 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5983 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (5983 / 5 : ℚ))
    (R_lo_num := 10391) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((24903 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (24903 / 20 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25903 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (25903 / 20 : ℚ))
    (R_lo_num := 2697) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6733 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (6733 / 5 : ℚ))
    (R_lo_num := 1374) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6998 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (6998 / 5 : ℚ))
    (R_lo_num := 22401) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29081 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (29081 / 20 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30201 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (30201 / 20 : ℚ))
    (R_lo_num := 23257) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31353 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (31353 / 20 : ℚ))
    (R_lo_num := 23697) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32539 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (32539 / 20 : ℚ))
    (R_lo_num := 12073) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33757 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (33757 / 20 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35011 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (35011 / 20 : ℚ))
    (R_lo_num := 25069) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1815 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (1815 : ℚ))
    (R_lo_num := 3193) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9406 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (9406 / 5 : ℚ))
    (R_lo_num := 26027) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38987 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (38987 / 20 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40387 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (40387 / 20 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((41827 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (41827 / 20 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21653 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (21653 / 10 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((22413 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (22413 / 10 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46389 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (46389 / 20 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23997 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (23997 / 10 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12411 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (12411 / 5 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((51339 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (51339 / 20 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2654 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (2654 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5487 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (5487 / 2 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28353 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (28353 / 10 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11719 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (11719 / 4 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15129 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15129 / 4 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((48341 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (48341 / 10 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w21_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9713 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (9713 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20351 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (20351 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w23_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5319 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (5319 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5564 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (5564 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 26201) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w25_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23269 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (23269 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 27393) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24293 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (24293 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 28599) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w27_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12663 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (12663 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 5963) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26369 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (26369 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 31043) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w29_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1371 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (1371 / 5 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 807) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28479 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (28479 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 16763) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w31_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5909 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (5909 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 34781) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((30753 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (30753 / 100 : ℚ))
    (R_lo_num := 3137) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w33_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16157 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (16157 / 50 : ℚ))
    (R_lo_num := 7991) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1357 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1357 / 4 : ℚ))
    (R_lo_num := 3257) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w35_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35583 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (35583 / 100 : ℚ))
    (R_lo_num := 16593) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9323 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (9323 / 25 : ℚ))
    (R_lo_num := 16907) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w37_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19527 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (19527 / 50 : ℚ))
    (R_lo_num := 17227) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10217 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (10217 / 25 : ℚ))
    (R_lo_num := 17553) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w39_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42739 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (42739 / 100 : ℚ))
    (R_lo_num := 8943) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22333 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (22333 / 50 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((933 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (933 / 2 : ℚ))
    (R_lo_num := 1857) (R_lo_den := 1000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48691 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (48691 / 100 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50793 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (50793 / 100 : ℚ))
    (R_lo_num := 19279) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26479 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (26479 / 50 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13797 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (13797 / 25 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28741 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (28741 / 50 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29923 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (29923 / 50 : ℚ))
    (R_lo_num := 10391) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15569 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15569 / 25 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64777 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (64777 / 100 : ℚ))
    (R_lo_num := 2697) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((67349 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (67349 / 100 : ℚ))
    (R_lo_num := 1374) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((69999 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (69999 / 100 : ℚ))
    (R_lo_num := 22401) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36361 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (36361 / 50 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18881 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (18881 / 25 : ℚ))
    (R_lo_num := 23257) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19601 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (19601 / 25 : ℚ))
    (R_lo_num := 23697) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((81369 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (81369 / 100 : ℚ))
    (R_lo_num := 12073) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((84417 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (84417 / 100 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21888 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (21888 / 25 : ℚ))
    (R_lo_num := 25069) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22694 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (22694 / 25 : ℚ))
    (R_lo_num := 3193) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((94087 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (94087 / 100 : ℚ))
    (R_lo_num := 26027) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48747 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (48747 / 50 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20199 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (20199 / 20 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20919 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (20919 / 20 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10829 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (10829 / 10 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((22419 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (22419 / 20 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23201 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (23201 / 20 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24003 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (24003 / 20 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6207 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (6207 / 5 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6419 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (6419 / 5 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26547 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (26547 / 20 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13721 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (13721 / 10 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28361 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (28361 / 20 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5861 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5861 / 4 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((37833 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (37833 / 20 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24177 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (24177 / 10 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7567 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (7567 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 31043) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w29_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15737 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (15737 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 807) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4086 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (4086 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 16763) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w31_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4239 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (4239 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 34781) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((17573 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (17573 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 18023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w33_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18193 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (18193 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 37317) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4704 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (4704 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 7719) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w35_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9721 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (9721 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 997) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5018 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (5018 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 10293) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w37_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5176 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (5176 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 42469) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21339 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (21339 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 4377) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w39_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5494 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (5494 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 22539) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22339 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (22339 / 100 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23331 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (23331 / 100 : ℚ))
    (R_lo_num := 1857) (R_lo_den := 1000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6088 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (6088 / 25 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25403 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (25403 / 100 : ℚ))
    (R_lo_num := 19279) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13243 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (13243 / 50 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27601 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (27601 / 100 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28749 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (28749 / 100 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29931 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (29931 / 100 : ℚ))
    (R_lo_num := 10391) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15573 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15573 / 50 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32397 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (32397 / 100 : ℚ))
    (R_lo_num := 2697) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33683 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (33683 / 100 : ℚ))
    (R_lo_num := 1374) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35009 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (35009 / 100 : ℚ))
    (R_lo_num := 22401) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36371 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (36371 / 100 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9443 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (9443 / 25 : ℚ))
    (R_lo_num := 23257) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39213 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (39213 / 100 : ℚ))
    (R_lo_num := 23697) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8139 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (8139 / 20 : ℚ))
    (R_lo_num := 12073) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2111 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2111 / 5 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10947 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (10947 / 25 : ℚ))
    (R_lo_num := 25069) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((454 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (454 : ℚ))
    (R_lo_num := 3193) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11764 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (11764 / 25 : ℚ))
    (R_lo_num := 26027) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2438 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (2438 / 5 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50511 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (50511 / 100 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13078 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (13078 / 25 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((54161 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (54161 / 100 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((56063 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (56063 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29009 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (29009 / 50 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2401 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (2401 / 4 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15522 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (15522 / 25 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((64209 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (64209 / 100 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33193 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (33193 / 50 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2745 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2745 / 4 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70921 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (70921 / 100 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18321 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (18321 / 25 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((23652 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (23652 / 25 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24183 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (24183 / 20 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r5_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((576 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (576 / 5 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 10293) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r5_w37_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11883 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (11883 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 42469) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r5_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12247 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (12247 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 4377) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r5_w39_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12613 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (12613 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 22539) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3047 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3047 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3123 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (3123 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12797 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12797 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6551 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (6551 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13407 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (13407 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3451 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (3451 / 25 : ℚ))
    (R_lo_num := 1251) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7189 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (7189 / 50 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14969 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (14969 / 100 : ℚ))
    (R_lo_num := 10391) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15577 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15577 / 100 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16203 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (16203 / 100 : ℚ))
    (R_lo_num := 2697) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8423 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (8423 / 50 : ℚ))
    (R_lo_num := 1374) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17509 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (17509 / 100 : ℚ))
    (R_lo_num := 22401) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1819 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1819 / 10 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18891 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (18891 / 100 : ℚ))
    (R_lo_num := 23257) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19611 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (19611 / 100 : ℚ))
    (R_lo_num := 23697) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20353 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (20353 / 100 : ℚ))
    (R_lo_num := 12073) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4223 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (4223 / 20 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21899 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (21899 / 100 : ℚ))
    (R_lo_num := 25069) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11353 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (11353 / 50 : ℚ))
    (R_lo_num := 3193) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11767 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (11767 / 50 : ℚ))
    (R_lo_num := 26027) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12193 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (12193 / 50 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12631 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (12631 / 50 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26163 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (26163 / 100 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6772 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (6772 / 25 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((28039 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (28039 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29017 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (29017 / 100 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1501 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (1501 / 5 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7763 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (7763 / 25 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32113 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (32113 / 100 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16601 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (16601 / 50 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34321 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (34321 / 100 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3547 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (3547 / 10 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9163 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (9163 / 25 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((47317 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (47317 / 100 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2419 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (2419 / 4 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1399 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1399 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((717 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (717 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1836 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1836 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7519 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (7519 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3847 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3847 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7869 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (7869 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2011 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2011 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8219 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (8219 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((4197 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (4197 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8569 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (8569 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8743 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (8743 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4459 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (4459 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9097 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (9097 / 100 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2362 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2362 / 25 : ℚ))
    (R_lo_num := 23257) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2452 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (2452 / 25 : ℚ))
    (R_lo_num := 23697) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10179 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (10179 / 100 : ℚ))
    (R_lo_num := 12073) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((528 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (528 / 5 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2738 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (2738 / 25 : ℚ))
    (R_lo_num := 25069) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2839 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (2839 / 25 : ℚ))
    (R_lo_num := 3193) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1177 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (1177 / 10 : ℚ))
    (R_lo_num := 26027) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3049 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3049 / 25 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6317 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (6317 / 50 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2617 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (2617 / 20 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13547 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (13547 / 100 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((14023 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (14023 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3628 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (3628 / 25 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7507 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (7507 / 50 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1553 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1553 / 10 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16061 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (16061 / 100 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3321 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (3321 / 20 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3433 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (3433 / 20 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((887 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (887 / 5 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1833 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1833 / 10 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((5916 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (5916 / 25 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6049 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (6049 / 20 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2007 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2007 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((823 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (823 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((843 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (843 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((863 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (863 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1104 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1104 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1129 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (1129 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1154 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1154 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4717 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (4717 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((4817 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (4817 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2459 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2459 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2509 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (2509 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2559 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2559 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5219 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5219 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5319 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (5319 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5419 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5419 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((276 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (276 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((281 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (281 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((286 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (286 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5821 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (5821 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5921 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (5921 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((61 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (61 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6319 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (6319 / 100 : ℚ))
    (R_lo_num := 13511) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1636 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1636 / 25 : ℚ))
    (R_lo_num := 13767) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((271 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (271 / 4 : ℚ))
    (R_lo_num := 5611) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((7013 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (7013 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3629 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (3629 / 50 : ℚ))
    (R_lo_num := 3641) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7509 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (7509 / 100 : ℚ))
    (R_lo_num := 29679) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7767 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (7767 / 100 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2008 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (2008 / 25 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1661 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (1661 / 20 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1717 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (1717 / 20 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2218 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (2218 / 25 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9167 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (9167 / 100 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((2367 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (2367 / 20 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15127 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (15127 / 100 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((576 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (576 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w41_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2361 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (2361 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2419 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2419 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w43_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((619 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (619 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1267 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1267 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w45_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((648 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (648 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2649 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2649 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w47_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2707 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (2707 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((691 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (691 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w49_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1411 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1411 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w25_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((144 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (144 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w51_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2937 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2937 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((599 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (599 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w53_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3053 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (3053 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w27_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((311 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (311 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w55_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((792 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (792 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((129 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (129 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w57_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3283 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (3283 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w29_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3341 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (3341 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w59_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1699 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (1699 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((864 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (864 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w61_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3513 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (3513 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w31_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3571 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (3571 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w63_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3629 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (3629 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1843 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1843 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w65_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((936 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (936 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w33_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3801 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (3801 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w67_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((971 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (971 / 25 : ℚ))
    (R_lo_num := 30241) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w17_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4017 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (4017 / 100 : ℚ))
    (R_lo_num := 15407) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w69_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4153 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (4153 / 100 : ℚ))
    (R_lo_num := 31397) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w35_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4293 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (4293 / 100 : ℚ))
    (R_lo_num := 3999) (R_lo_den := 1250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w71_16 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4437 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (4437 / 100 : ℚ))
    (R_lo_num := 32597) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((917 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (917 / 20 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((5919 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (5919 / 100 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1513 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1513 / 20 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low12 : List SchurWEntry := [
    ⟨12, 0, (3 / 4 : ℚ), (674 : ℚ), .directW⟩,
    ⟨12, 0, (7 / 8 : ℚ), (19658 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (1 : ℚ), (45533 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (17 / 16 : ℚ), (9859 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (9 / 8 : ℚ), (53187 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (19 / 16 : ℚ), (57203 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (5 / 4 : ℚ), (12271 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (21 / 16 : ℚ), (32821 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (11 / 8 : ℚ), (70067 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (23 / 16 : ℚ), (74643 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (3 / 2 : ℚ), (39682 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (25 / 16 : ℚ), (42116 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (13 / 8 : ℚ), (44632 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (27 / 16 : ℚ), (1889 : ℚ), .directW⟩,
    ⟨12, 0, (7 / 4 : ℚ), (1996 : ℚ), .directW⟩,
    ⟨12, 0, (29 / 16 : ℚ), (4213 / 2 : ℚ), .directW⟩,
    ⟨12, 0, (15 / 8 : ℚ), (11102 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (31 / 16 : ℚ), (11689 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (2 : ℚ), (24589 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (33 / 16 : ℚ), (25837 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (17 / 8 : ℚ), (5425 / 2 : ℚ), .directW⟩,
    ⟨12, 0, (35 / 16 : ℚ), (28451 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (9 / 4 : ℚ), (14909 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (37 / 16 : ℚ), (15613 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (19 / 8 : ℚ), (32677 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (39 / 16 : ℚ), (34173 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (5 / 2 : ℚ), (35713 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (41 / 16 : ℚ), (37299 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (21 / 8 : ℚ), (38931 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (43 / 16 : ℚ), (20306 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (11 / 4 : ℚ), (21172 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (45 / 16 : ℚ), (22063 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (23 / 8 : ℚ), (45961 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (47 / 16 : ℚ), (47851 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (3 : ℚ), (49793 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (49 / 16 : ℚ), (51793 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (25 / 8 : ℚ), (5385 : ℚ), .directW⟩,
    ⟨12, 0, (51 / 16 : ℚ), (55969 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (13 / 4 : ℚ), (29073 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (53 / 16 : ℚ), (30193 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (27 / 8 : ℚ), (62689 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (55 / 16 : ℚ), (6506 : ℚ), .directW⟩,
    ⟨12, 0, (7 / 2 : ℚ), (67497 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (57 / 16 : ℚ), (70003 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (29 / 8 : ℚ), (72581 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (59 / 16 : ℚ), (75229 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (15 / 4 : ℚ), (77953 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (61 / 16 : ℚ), (40376 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (31 / 8 : ℚ), (83631 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (63 / 16 : ℚ), (43294 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (4 : ℚ), (44814 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (65 / 16 : ℚ), (46377 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (33 / 8 : ℚ), (95963 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (67 / 16 : ℚ), (99261 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (17 / 4 : ℚ), (51326 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (69 / 16 : ℚ), (53066 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (35 / 8 : ℚ), (109711 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (71 / 16 : ℚ), (56691 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (9 / 2 : ℚ), (117159 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (5 : ℚ), (15125 : ℚ), .directW⟩,
    ⟨12, 0, (11 / 2 : ℚ), (96656 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (1 : ℚ), (6447 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (17 / 16 : ℚ), (274 : ℚ), .directW⟩,
    ⟨12, 2, (9 / 8 : ℚ), (7253 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (19 / 16 : ℚ), (7656 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (5 / 4 : ℚ), (6447 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (21 / 16 : ℚ), (33847 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (11 / 8 : ℚ), (35459 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (23 / 16 : ℚ), (37331 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (3 / 2 : ℚ), (9923 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (25 / 16 : ℚ), (42127 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (13 / 8 : ℚ), (11161 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (27 / 16 : ℚ), (47237 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (7 / 4 : ℚ), (49913 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (29 / 16 : ℚ), (13169 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (15 / 8 : ℚ), (27763 / 50 : ℚ), .directW⟩,
    ⟨12, 2, (31 / 16 : ℚ), (58463 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (2 : ℚ), (61489 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (33 / 16 : ℚ), (16153 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (17 / 8 : ℚ), (16958 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (35 / 16 : ℚ), (71147 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (9 / 4 : ℚ), (14913 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (37 / 16 : ℚ), (78087 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (19 / 8 : ℚ), (16343 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (39 / 16 : ℚ), (21364 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (5 / 2 : ℚ), (89309 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (41 / 16 : ℚ), (46637 / 50 : ℚ), .directW⟩,
    ⟨12, 2, (21 / 8 : ℚ), (19471 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (43 / 16 : ℚ), (20311 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (11 / 4 : ℚ), (21177 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (45 / 16 : ℚ), (22069 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (23 / 8 : ℚ), (11493 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (47 / 16 : ℚ), (5983 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (3 : ℚ), (24903 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (49 / 16 : ℚ), (25903 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (25 / 8 : ℚ), (6733 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (51 / 16 : ℚ), (6998 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (13 / 4 : ℚ), (29081 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (53 / 16 : ℚ), (30201 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (27 / 8 : ℚ), (31353 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (55 / 16 : ℚ), (32539 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (7 / 2 : ℚ), (33757 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (57 / 16 : ℚ), (35011 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (29 / 8 : ℚ), (1815 : ℚ), .directW⟩,
    ⟨12, 2, (59 / 16 : ℚ), (9406 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (15 / 4 : ℚ), (38987 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (61 / 16 : ℚ), (40387 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (31 / 8 : ℚ), (41827 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (63 / 16 : ℚ), (21653 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (4 : ℚ), (22413 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (65 / 16 : ℚ), (46389 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (33 / 8 : ℚ), (23997 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (67 / 16 : ℚ), (12411 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (17 / 4 : ℚ), (51339 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (69 / 16 : ℚ), (2654 : ℚ), .directW⟩,
    ⟨12, 2, (35 / 8 : ℚ), (5487 / 2 : ℚ), .directW⟩,
    ⟨12, 2, (71 / 16 : ℚ), (28353 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (9 / 2 : ℚ), (11719 / 4 : ℚ), .directW⟩,
    ⟨12, 2, (5 : ℚ), (15129 / 4 : ℚ), .directW⟩,
    ⟨12, 2, (11 / 2 : ℚ), (48341 / 10 : ℚ), .directW⟩,
    ⟨12, 3, (21 / 16 : ℚ), (9713 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (11 / 8 : ℚ), (20351 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (23 / 16 : ℚ), (5319 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (3 / 2 : ℚ), (5564 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (25 / 16 : ℚ), (23269 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (13 / 8 : ℚ), (24293 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (27 / 16 : ℚ), (12663 / 50 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (7 / 4 : ℚ), (26369 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (29 / 16 : ℚ), (1371 / 5 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (15 / 8 : ℚ), (28479 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (31 / 16 : ℚ), (5909 / 20 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (2 : ℚ), (30753 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (33 / 16 : ℚ), (16157 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (17 / 8 : ℚ), (1357 / 4 : ℚ), .directW⟩,
    ⟨12, 3, (35 / 16 : ℚ), (35583 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (9 / 4 : ℚ), (9323 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (37 / 16 : ℚ), (19527 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (19 / 8 : ℚ), (10217 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (39 / 16 : ℚ), (42739 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (5 / 2 : ℚ), (22333 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (41 / 16 : ℚ), (933 / 2 : ℚ), .directW⟩,
    ⟨12, 3, (21 / 8 : ℚ), (48691 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (43 / 16 : ℚ), (50793 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (11 / 4 : ℚ), (26479 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (45 / 16 : ℚ), (13797 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (23 / 8 : ℚ), (28741 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (47 / 16 : ℚ), (29923 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (3 : ℚ), (15569 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (49 / 16 : ℚ), (64777 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (25 / 8 : ℚ), (67349 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (51 / 16 : ℚ), (69999 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (13 / 4 : ℚ), (36361 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (53 / 16 : ℚ), (18881 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (27 / 8 : ℚ), (19601 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (55 / 16 : ℚ), (81369 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (7 / 2 : ℚ), (84417 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (57 / 16 : ℚ), (21888 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (29 / 8 : ℚ), (22694 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (59 / 16 : ℚ), (94087 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (15 / 4 : ℚ), (48747 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (61 / 16 : ℚ), (20199 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (31 / 8 : ℚ), (20919 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (63 / 16 : ℚ), (10829 / 10 : ℚ), .directW⟩,
    ⟨12, 3, (4 : ℚ), (22419 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (65 / 16 : ℚ), (23201 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (33 / 8 : ℚ), (24003 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (67 / 16 : ℚ), (6207 / 5 : ℚ), .directW⟩,
    ⟨12, 3, (17 / 4 : ℚ), (6419 / 5 : ℚ), .directW⟩,
    ⟨12, 3, (69 / 16 : ℚ), (26547 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (35 / 8 : ℚ), (13721 / 10 : ℚ), .directW⟩,
    ⟨12, 3, (71 / 16 : ℚ), (28361 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (9 / 2 : ℚ), (5861 / 4 : ℚ), .directW⟩,
    ⟨12, 3, (5 : ℚ), (37833 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (11 / 2 : ℚ), (24177 / 10 : ℚ), .directW⟩,
    ⟨12, 4, (7 / 4 : ℚ), (7567 / 50 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (29 / 16 : ℚ), (15737 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (15 / 8 : ℚ), (4086 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (31 / 16 : ℚ), (4239 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (2 : ℚ), (17573 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (33 / 16 : ℚ), (18193 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (17 / 8 : ℚ), (4704 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (35 / 16 : ℚ), (9721 / 50 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (9 / 4 : ℚ), (5018 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (37 / 16 : ℚ), (5176 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (19 / 8 : ℚ), (21339 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (39 / 16 : ℚ), (5494 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (5 / 2 : ℚ), (22339 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (41 / 16 : ℚ), (23331 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (21 / 8 : ℚ), (6088 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (43 / 16 : ℚ), (25403 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (11 / 4 : ℚ), (13243 / 50 : ℚ), .directW⟩,
    ⟨12, 4, (45 / 16 : ℚ), (27601 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (23 / 8 : ℚ), (28749 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (47 / 16 : ℚ), (29931 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (3 : ℚ), (15573 / 50 : ℚ), .directW⟩,
    ⟨12, 4, (49 / 16 : ℚ), (32397 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (25 / 8 : ℚ), (33683 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (51 / 16 : ℚ), (35009 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (13 / 4 : ℚ), (36371 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (53 / 16 : ℚ), (9443 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (27 / 8 : ℚ), (39213 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (55 / 16 : ℚ), (8139 / 20 : ℚ), .directW⟩,
    ⟨12, 4, (7 / 2 : ℚ), (2111 / 5 : ℚ), .directW⟩,
    ⟨12, 4, (57 / 16 : ℚ), (10947 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (29 / 8 : ℚ), (454 : ℚ), .directW⟩,
    ⟨12, 4, (59 / 16 : ℚ), (11764 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (15 / 4 : ℚ), (2438 / 5 : ℚ), .directW⟩,
    ⟨12, 4, (61 / 16 : ℚ), (50511 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (31 / 8 : ℚ), (13078 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (63 / 16 : ℚ), (54161 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (4 : ℚ), (56063 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (65 / 16 : ℚ), (29009 / 50 : ℚ), .directW⟩,
    ⟨12, 4, (33 / 8 : ℚ), (2401 / 4 : ℚ), .directW⟩,
    ⟨12, 4, (67 / 16 : ℚ), (15522 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (17 / 4 : ℚ), (64209 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (69 / 16 : ℚ), (33193 / 50 : ℚ), .directW⟩,
    ⟨12, 4, (35 / 8 : ℚ), (2745 / 4 : ℚ), .directW⟩,
    ⟨12, 4, (71 / 16 : ℚ), (70921 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (9 / 2 : ℚ), (18321 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (5 : ℚ), (23652 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (11 / 2 : ℚ), (24183 / 20 : ℚ), .directW⟩,
    ⟨12, 5, (9 / 4 : ℚ), (576 / 5 : ℚ), .schurWJensen⟩,
    ⟨12, 5, (37 / 16 : ℚ), (11883 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 5, (19 / 8 : ℚ), (12247 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 5, (39 / 16 : ℚ), (12613 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 5, (5 / 2 : ℚ), (3047 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (41 / 16 : ℚ), (3123 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (21 / 8 : ℚ), (12797 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (43 / 16 : ℚ), (6551 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (11 / 4 : ℚ), (13407 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (45 / 16 : ℚ), (3451 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (23 / 8 : ℚ), (7189 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (47 / 16 : ℚ), (14969 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (3 : ℚ), (15577 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (49 / 16 : ℚ), (16203 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (25 / 8 : ℚ), (8423 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (51 / 16 : ℚ), (17509 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (13 / 4 : ℚ), (1819 / 10 : ℚ), .directW⟩,
    ⟨12, 5, (53 / 16 : ℚ), (18891 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (27 / 8 : ℚ), (19611 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (55 / 16 : ℚ), (20353 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (7 / 2 : ℚ), (4223 / 20 : ℚ), .directW⟩,
    ⟨12, 5, (57 / 16 : ℚ), (21899 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (29 / 8 : ℚ), (11353 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (59 / 16 : ℚ), (11767 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (15 / 4 : ℚ), (12193 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (61 / 16 : ℚ), (12631 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (31 / 8 : ℚ), (26163 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (63 / 16 : ℚ), (6772 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (4 : ℚ), (28039 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (65 / 16 : ℚ), (29017 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (33 / 8 : ℚ), (1501 / 5 : ℚ), .directW⟩,
    ⟨12, 5, (67 / 16 : ℚ), (7763 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (17 / 4 : ℚ), (32113 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (69 / 16 : ℚ), (16601 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (35 / 8 : ℚ), (34321 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (71 / 16 : ℚ), (3547 / 10 : ℚ), .directW⟩,
    ⟨12, 5, (9 / 2 : ℚ), (9163 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (5 : ℚ), (47317 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (11 / 2 : ℚ), (2419 / 4 : ℚ), .directW⟩,
    ⟨12, 6, (5 / 2 : ℚ), (1399 / 20 : ℚ), .directW⟩,
    ⟨12, 6, (41 / 16 : ℚ), (717 / 10 : ℚ), .directW⟩,
    ⟨12, 6, (21 / 8 : ℚ), (1836 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (43 / 16 : ℚ), (7519 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (11 / 4 : ℚ), (3847 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (45 / 16 : ℚ), (7869 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (23 / 8 : ℚ), (2011 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (47 / 16 : ℚ), (8219 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (3 : ℚ), (4197 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (49 / 16 : ℚ), (8569 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (25 / 8 : ℚ), (8743 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (51 / 16 : ℚ), (4459 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (13 / 4 : ℚ), (9097 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (53 / 16 : ℚ), (2362 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (27 / 8 : ℚ), (2452 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (55 / 16 : ℚ), (10179 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (7 / 2 : ℚ), (528 / 5 : ℚ), .directW⟩,
    ⟨12, 6, (57 / 16 : ℚ), (2738 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (29 / 8 : ℚ), (2839 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (59 / 16 : ℚ), (1177 / 10 : ℚ), .directW⟩,
    ⟨12, 6, (15 / 4 : ℚ), (3049 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (61 / 16 : ℚ), (6317 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (31 / 8 : ℚ), (2617 / 20 : ℚ), .directW⟩,
    ⟨12, 6, (63 / 16 : ℚ), (13547 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (4 : ℚ), (14023 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (65 / 16 : ℚ), (3628 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (33 / 8 : ℚ), (7507 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (67 / 16 : ℚ), (1553 / 10 : ℚ), .directW⟩,
    ⟨12, 6, (17 / 4 : ℚ), (16061 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (69 / 16 : ℚ), (3321 / 20 : ℚ), .directW⟩,
    ⟨12, 6, (35 / 8 : ℚ), (3433 / 20 : ℚ), .directW⟩,
    ⟨12, 6, (71 / 16 : ℚ), (887 / 5 : ℚ), .directW⟩,
    ⟨12, 6, (9 / 2 : ℚ), (1833 / 10 : ℚ), .directW⟩,
    ⟨12, 6, (5 : ℚ), (5916 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (11 / 2 : ℚ), (6049 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (5 / 2 : ℚ), (2007 / 50 : ℚ), .directW⟩,
    ⟨12, 7, (41 / 16 : ℚ), (823 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (21 / 8 : ℚ), (843 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (43 / 16 : ℚ), (863 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (11 / 4 : ℚ), (1104 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (45 / 16 : ℚ), (1129 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (23 / 8 : ℚ), (1154 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (47 / 16 : ℚ), (4717 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (3 : ℚ), (4817 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (49 / 16 : ℚ), (2459 / 50 : ℚ), .directW⟩,
    ⟨12, 7, (25 / 8 : ℚ), (2509 / 50 : ℚ), .directW⟩,
    ⟨12, 7, (51 / 16 : ℚ), (2559 / 50 : ℚ), .directW⟩,
    ⟨12, 7, (13 / 4 : ℚ), (5219 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (53 / 16 : ℚ), (5319 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (27 / 8 : ℚ), (5419 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (55 / 16 : ℚ), (276 / 5 : ℚ), .directW⟩,
    ⟨12, 7, (7 / 2 : ℚ), (281 / 5 : ℚ), .directW⟩,
    ⟨12, 7, (57 / 16 : ℚ), (286 / 5 : ℚ), .directW⟩,
    ⟨12, 7, (29 / 8 : ℚ), (5821 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (59 / 16 : ℚ), (5921 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (15 / 4 : ℚ), (61 : ℚ), .directW⟩,
    ⟨12, 7, (61 / 16 : ℚ), (6319 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (31 / 8 : ℚ), (1636 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (63 / 16 : ℚ), (271 / 4 : ℚ), .directW⟩,
    ⟨12, 7, (4 : ℚ), (7013 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (65 / 16 : ℚ), (3629 / 50 : ℚ), .directW⟩,
    ⟨12, 7, (33 / 8 : ℚ), (7509 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (67 / 16 : ℚ), (7767 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (17 / 4 : ℚ), (2008 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (69 / 16 : ℚ), (1661 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (35 / 8 : ℚ), (1717 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (71 / 16 : ℚ), (2218 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (9 / 2 : ℚ), (9167 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (5 : ℚ), (2367 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (11 / 2 : ℚ), (15127 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (5 / 2 : ℚ), (576 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (41 / 16 : ℚ), (2361 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (21 / 8 : ℚ), (2419 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (43 / 16 : ℚ), (619 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (11 / 4 : ℚ), (1267 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (45 / 16 : ℚ), (648 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (23 / 8 : ℚ), (2649 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (47 / 16 : ℚ), (2707 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (3 : ℚ), (691 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (49 / 16 : ℚ), (1411 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (25 / 8 : ℚ), (144 / 5 : ℚ), .directW⟩,
    ⟨12, 8, (51 / 16 : ℚ), (2937 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (13 / 4 : ℚ), (599 / 20 : ℚ), .directW⟩,
    ⟨12, 8, (53 / 16 : ℚ), (3053 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (27 / 8 : ℚ), (311 / 10 : ℚ), .directW⟩,
    ⟨12, 8, (55 / 16 : ℚ), (792 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (7 / 2 : ℚ), (129 / 4 : ℚ), .directW⟩,
    ⟨12, 8, (57 / 16 : ℚ), (3283 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (29 / 8 : ℚ), (3341 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (59 / 16 : ℚ), (1699 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (15 / 4 : ℚ), (864 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (61 / 16 : ℚ), (3513 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (31 / 8 : ℚ), (3571 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (63 / 16 : ℚ), (3629 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (4 : ℚ), (1843 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (65 / 16 : ℚ), (936 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (33 / 8 : ℚ), (3801 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (67 / 16 : ℚ), (971 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (17 / 4 : ℚ), (4017 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (69 / 16 : ℚ), (4153 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (35 / 8 : ℚ), (4293 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (71 / 16 : ℚ), (4437 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (9 / 2 : ℚ), (917 / 20 : ℚ), .directW⟩,
    ⟨12, 8, (5 : ℚ), (5919 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (11 / 2 : ℚ), (1513 / 20 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
