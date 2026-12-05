module

public import LonelyRunner.Sieve.SchurShapeW

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (`n = 17..20`, `r = 4..11`)

Generated deterministically by `scripts/gen_schur_w_certs.py`.

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932`).

All theorems are verified purely in the Lean kernel (`by decide +kernel`), with
zero `sorry`, zero `native_decide`, zero warnings, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.SchurShapeWCerts

open scoped BigOperators
open LonelyRunner.SchurShapeW

/-! ## §1  Pre-Verified 1D Exponential Grids (`checkBotGridOk`) -/

section Grids

def botGrid_17_c1 : List GridPt := [
    ⟨101, 4096, 1, 2, 1, 1⟩,
    ⟨19, 512, 1, 2, 1, 1⟩,
    ⟨23, 512, 1, 2, 1, 1⟩,
    ⟨13, 256, 1, 2, 1, 1⟩,
    ⟨113, 2048, 1, 2, 1, 1⟩,
    ⟨241, 4096, 1, 2, 1, 1⟩,
    ⟨127, 2048, 1, 2, 1, 1⟩,
    ⟨133, 2048, 1, 2, 1, 1⟩,
    ⟨277, 4096, 1, 2, 1, 1⟩,
    ⟨9, 128, 1, 2, 1, 1⟩,
    ⟨299, 4096, 1, 2, 1, 1⟩,
    ⟨311, 4096, 1, 2, 1, 1⟩,
    ⟨323, 4096, 1, 2, 1, 1⟩,
    ⟨21, 256, 1, 2, 1, 1⟩,
    ⟨351, 4096, 1, 2, 1, 1⟩,
    ⟨23, 256, 1, 2, 1, 1⟩,
    ⟨195, 2048, 1, 2, 1, 1⟩,
    ⟨209, 2048, 1, 2, 1, 1⟩,
    ⟨57, 512, 1, 2, 1, 1⟩,
    ⟨257, 2048, 1, 2, 1, 1⟩,
    ⟨611, 4096, 1, 2, 1, 1⟩,
    ⟨201, 1024, 1, 2, 1, 1⟩,
    ⟨667, 2048, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_17_c1 : checkBotGridOk 17 1 1 4827 3125 botGrid_17_c1 = true := by
  decide +kernel

def botGrid_17_copt : List GridPt := [
    ⟨105, 4096, 3, 4000, 2501, 2500⟩,
    ⟨159, 4096, 3, 2000, 50039, 50000⟩,
    ⟨97, 2048, 9, 4000, 25029, 25000⟩,
    ⟨221, 4096, 11, 4000, 50071, 50000⟩,
    ⟨121, 2048, 13, 4000, 12521, 12500⟩,
    ⟨65, 1024, 3, 800, 50097, 50000⟩,
    ⟨277, 4096, 17, 4000, 5011, 5000⟩,
    ⟨293, 4096, 9, 2000, 12529, 12500⟩,
    ⟨77, 1024, 1, 200, 50129, 50000⟩,
    ⟨81, 1024, 11, 2000, 25071, 25000⟩,
    ⟨341, 4096, 3, 500, 10031, 10000⟩,
    ⟨359, 4096, 27, 4000, 25087, 25000⟩,
    ⟨95, 1024, 3, 400, 50193, 50000⟩,
    ⟨405, 4096, 33, 4000, 12553, 12500⟩,
    ⟨437, 4096, 19, 2000, 10049, 10000⟩,
    ⟨239, 2048, 9, 800, 5029, 5000⟩,
    ⟨535, 4096, 11, 800, 25177, 25000⟩,
    ⟨623, 4096, 73, 4000, 50471, 50000⟩,
    ⟨769, 4096, 53, 2000, 10137, 10000⟩,
    ⟨521, 2048, 9, 200, 3198, 3125⟩,
    ⟨797, 2048, 373, 4000, 1049, 1000⟩,
    ⟨2587, 4096, 107, 500, 279, 250⟩,
    ⟨3655, 4096, 801, 2000, 307, 250⟩,
    ⟨1, 1, 1, 2, 12923, 10000⟩
  ]

theorem botGridOk_17_copt : checkBotGridOk 17 167 100 38451 25000 botGrid_17_copt = true := by
  decide +kernel

def botGrid_18_c1 : List GridPt := [
    ⟨95, 4096, 1, 2, 1, 1⟩,
    ⟨71, 2048, 1, 2, 1, 1⟩,
    ⟨173, 4096, 1, 2, 1, 1⟩,
    ⟨97, 2048, 1, 2, 1, 1⟩,
    ⟨211, 4096, 1, 2, 1, 1⟩,
    ⟨225, 4096, 1, 2, 1, 1⟩,
    ⟨237, 4096, 1, 2, 1, 1⟩,
    ⟨31, 512, 1, 2, 1, 1⟩,
    ⟨259, 4096, 1, 2, 1, 1⟩,
    ⟨269, 4096, 1, 2, 1, 1⟩,
    ⟨279, 4096, 1, 2, 1, 1⟩,
    ⟨289, 4096, 1, 2, 1, 1⟩,
    ⟨75, 1024, 1, 2, 1, 1⟩,
    ⟨39, 512, 1, 2, 1, 1⟩,
    ⟨163, 2048, 1, 2, 1, 1⟩,
    ⟨171, 2048, 1, 2, 1, 1⟩,
    ⟨181, 2048, 1, 2, 1, 1⟩,
    ⟨97, 1024, 1, 2, 1, 1⟩,
    ⟨53, 512, 1, 2, 1, 1⟩,
    ⟨477, 4096, 1, 2, 1, 1⟩,
    ⟨567, 4096, 1, 2, 1, 1⟩,
    ⟨187, 1024, 1, 2, 1, 1⟩,
    ⟨1255, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_18_c1 : checkBotGridOk 18 1 1 75909 50000 botGrid_18_c1 = true := by
  decide +kernel

def botGrid_18_copt : List GridPt := [
    ⟨49, 2048, 3, 4000, 50021, 50000⟩,
    ⟨149, 4096, 1, 800, 10007, 10000⟩,
    ⟨91, 2048, 1, 500, 10011, 10000⟩,
    ⟨103, 2048, 1, 400, 50069, 50000⟩,
    ⟨113, 2048, 11, 4000, 12519, 12500⟩,
    ⟨243, 4096, 13, 4000, 5009, 5000⟩,
    ⟨129, 2048, 3, 800, 50103, 50000⟩,
    ⟨273, 4096, 1, 250, 5011, 5000⟩,
    ⟨287, 4096, 9, 2000, 12531, 12500⟩,
    ⟨151, 2048, 1, 200, 25069, 25000⟩,
    ⟨159, 2048, 21, 4000, 10029, 10000⟩,
    ⟨335, 4096, 3, 500, 10033, 10000⟩,
    ⟨177, 2048, 13, 2000, 50179, 50000⟩,
    ⟨189, 2048, 29, 4000, 251, 250⟩,
    ⟨407, 4096, 17, 2000, 25117, 25000⟩,
    ⟨223, 2048, 1, 100, 2011, 2000⟩,
    ⟨501, 4096, 49, 4000, 50337, 50000⟩,
    ⟨293, 2048, 13, 800, 3153, 3125⟩,
    ⟨729, 4096, 3, 125, 50663, 50000⟩,
    ⟨1005, 4096, 169, 4000, 12793, 12500⟩,
    ⟨197, 512, 183, 2000, 13143, 12500⟩,
    ⟨653, 1024, 871, 4000, 56339, 50000⟩,
    ⟨3685, 4096, 1627, 4000, 7811, 6250⟩,
    ⟨1, 1, 1, 2, 13153, 10000⟩
  ]

theorem botGridOk_18_copt : checkBotGridOk 18 173 100 3781 2500 botGrid_18_copt = true := by
  decide +kernel

def botGrid_19_c1 : List GridPt := [
    ⟨45, 2048, 1, 2, 1, 1⟩,
    ⟨67, 2048, 1, 2, 1, 1⟩,
    ⟨81, 2048, 1, 2, 1, 1⟩,
    ⟨91, 2048, 1, 2, 1, 1⟩,
    ⟨99, 2048, 1, 2, 1, 1⟩,
    ⟨211, 4096, 1, 2, 1, 1⟩,
    ⟨111, 2048, 1, 2, 1, 1⟩,
    ⟨233, 4096, 1, 2, 1, 1⟩,
    ⟨121, 2048, 1, 2, 1, 1⟩,
    ⟨63, 1024, 1, 2, 1, 1⟩,
    ⟨261, 4096, 1, 2, 1, 1⟩,
    ⟨271, 4096, 1, 2, 1, 1⟩,
    ⟨281, 4096, 1, 2, 1, 1⟩,
    ⟨73, 1024, 1, 2, 1, 1⟩,
    ⟨305, 4096, 1, 2, 1, 1⟩,
    ⟨5, 64, 1, 2, 1, 1⟩,
    ⟨169, 2048, 1, 2, 1, 1⟩,
    ⟨181, 2048, 1, 2, 1, 1⟩,
    ⟨395, 4096, 1, 2, 1, 1⟩,
    ⟨445, 4096, 1, 2, 1, 1⟩,
    ⟨529, 4096, 1, 2, 1, 1⟩,
    ⟨175, 1024, 1, 2, 1, 1⟩,
    ⟨593, 2048, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_19_c1 : checkBotGridOk 19 1 1 18683 12500 botGrid_19_c1 = true := by
  decide +kernel

def botGrid_19_copt : List GridPt := [
    ⟨93, 4096, 1, 2000, 10003, 10000⟩,
    ⟨35, 1024, 1, 800, 50037, 50000⟩,
    ⟨171, 4096, 7, 4000, 50051, 50000⟩,
    ⟨193, 4096, 9, 4000, 10013, 10000⟩,
    ⟨53, 1024, 1, 400, 50073, 50000⟩,
    ⟨227, 4096, 3, 1000, 50087, 50000⟩,
    ⟨121, 2048, 13, 4000, 25047, 25000⟩,
    ⟨255, 4096, 7, 2000, 25051, 25000⟩,
    ⟨67, 1024, 1, 250, 12529, 12500⟩,
    ⟨141, 2048, 17, 4000, 50123, 50000⟩,
    ⟨37, 512, 19, 4000, 25069, 25000⟩,
    ⟨39, 512, 21, 4000, 6269, 6250⟩,
    ⟨165, 2048, 23, 4000, 50167, 50000⟩,
    ⟨351, 4096, 13, 2000, 12547, 12500⟩,
    ⟨189, 2048, 29, 4000, 5021, 5000⟩,
    ⟨207, 2048, 7, 800, 50253, 50000⟩,
    ⟨29, 256, 43, 4000, 50311, 50000⟩,
    ⟨541, 4096, 7, 500, 25203, 25000⟩,
    ⟨673, 4096, 83, 4000, 25301, 25000⟩,
    ⟨465, 2048, 37, 1000, 51079, 50000⟩,
    ⟨369, 1024, 327, 4000, 26207, 25000⟩,
    ⟨2511, 4096, 813, 4000, 28109, 25000⟩,
    ⟨455, 512, 159, 400, 786, 625⟩,
    ⟨1, 1, 1, 2, 66709, 50000⟩
  ]

theorem botGridOk_19_copt : checkBotGridOk 19 89 50 18613 12500 botGrid_19_copt = true := by
  decide +kernel

def botGrid_20_c1 : List GridPt := [
    ⟨85, 4096, 1, 2, 1, 1⟩,
    ⟨127, 4096, 1, 2, 1, 1⟩,
    ⟨153, 4096, 1, 2, 1, 1⟩,
    ⟨43, 1024, 1, 2, 1, 1⟩,
    ⟨187, 4096, 1, 2, 1, 1⟩,
    ⟨199, 4096, 1, 2, 1, 1⟩,
    ⟨209, 4096, 1, 2, 1, 1⟩,
    ⟨219, 4096, 1, 2, 1, 1⟩,
    ⟨57, 1024, 1, 2, 1, 1⟩,
    ⟨237, 4096, 1, 2, 1, 1⟩,
    ⟨245, 4096, 1, 2, 1, 1⟩,
    ⟨127, 2048, 1, 2, 1, 1⟩,
    ⟨33, 512, 1, 2, 1, 1⟩,
    ⟨137, 2048, 1, 2, 1, 1⟩,
    ⟨143, 2048, 1, 2, 1, 1⟩,
    ⟨75, 1024, 1, 2, 1, 1⟩,
    ⟨317, 4096, 1, 2, 1, 1⟩,
    ⟨85, 1024, 1, 2, 1, 1⟩,
    ⟨371, 4096, 1, 2, 1, 1⟩,
    ⟨417, 4096, 1, 2, 1, 1⟩,
    ⟨31, 256, 1, 2, 1, 1⟩,
    ⟨657, 4096, 1, 2, 1, 1⟩,
    ⟨1125, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_20_c1 : checkBotGridOk 20 1 1 14733 10000 botGrid_20_c1 = true := by
  decide +kernel

def botGrid_20_copt : List GridPt := [
    ⟨87, 4096, 1, 2000, 3126, 3125⟩,
    ⟨33, 1024, 1, 1000, 50031, 50000⟩,
    ⟨161, 4096, 3, 2000, 25023, 25000⟩,
    ⟨91, 2048, 1, 500, 50061, 50000⟩,
    ⟨199, 4096, 9, 4000, 50069, 50000⟩,
    ⟨107, 2048, 1, 400, 12519, 12500⟩,
    ⟨227, 4096, 3, 1000, 50091, 50000⟩,
    ⟨15, 256, 13, 4000, 50099, 50000⟩,
    ⟨63, 1024, 7, 2000, 25053, 25000⟩,
    ⟨265, 4096, 3, 800, 25057, 25000⟩,
    ⟨139, 2048, 17, 4000, 50129, 50000⟩,
    ⟨73, 1024, 9, 2000, 50137, 50000⟩,
    ⟨309, 4096, 1, 200, 6269, 6250⟩,
    ⟨329, 4096, 23, 4000, 2007, 2000⟩,
    ⟨177, 2048, 13, 2000, 50197, 50000⟩,
    ⟨387, 4096, 31, 4000, 10047, 10000⟩,
    ⟨217, 2048, 19, 2000, 3143, 3125⟩,
    ⟨507, 4096, 1, 80, 2519, 2500⟩,
    ⟨79, 512, 3, 160, 5057, 5000⟩,
    ⟨879, 4096, 67, 2000, 51023, 50000⟩,
    ⟨1417, 4096, 61, 800, 26179, 25000⟩,
    ⟨1233, 2048, 197, 1000, 28161, 25000⟩,
    ⟨1813, 2048, 789, 2000, 31731, 25000⟩,
    ⟨1, 1, 1, 2, 67639, 50000⟩
  ]

theorem botGridOk_20_copt : checkBotGridOk 20 183 100 7341 5000 botGrid_20_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_17_r4_w13_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25321 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (25321 / 50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 27453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w7_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13713 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (13713 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 5947) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1183 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1183 / 2 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((15879 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (15879 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33973 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (33973 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36217 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (36217 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((77581 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (77581 / 100 : ℚ))
    (R_lo_num := 26157) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((87071 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (87071 / 100 : ℚ))
    (R_lo_num := 27889) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24369 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (24369 / 25 : ℚ))
    (R_lo_num := 5947) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4355 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4355 / 4 : ℚ))
    (R_lo_num := 31703) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6068 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (6068 / 5 : ℚ))
    (R_lo_num := 16901) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6751 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6751 / 5 : ℚ))
    (R_lo_num := 901) (R_lo_den := 250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33257 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (33257 / 20 : ℚ))
    (R_lo_num := 4097) (R_lo_den := 1000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20357 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (20357 / 10 : ℚ))
    (R_lo_num := 23287) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((49589 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (49589 / 20 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6013 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6013 / 2 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((87419 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (87419 / 20 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((125523 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (125523 / 20 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((178433 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (178433 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((25155 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (25155 / 2 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((88041 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (88041 / 5 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((490103 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (490103 / 20 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((339297 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (339297 / 10 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((46770 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (46770 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((2056 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (2056 / 5 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10997 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (10997 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((46893 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (46893 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24917 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (24917 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46117 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (46117 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((52809 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (52809 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24521 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (24521 / 50 : ℚ))
    (R_lo_num := 5947) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13953 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (13953 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27389 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (27389 / 50 : ℚ))
    (R_lo_num := 31703) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((58841 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (58841 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3053 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3053 / 5 : ℚ))
    (R_lo_num := 16901) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((67933 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (67933 / 100 : ℚ))
    (R_lo_num := 901) (R_lo_den := 250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((83661 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (83661 / 100 : ℚ))
    (R_lo_num := 4097) (R_lo_den := 1000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5121 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5121 / 5 : ℚ))
    (R_lo_num := 23287) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24949 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (24949 / 20 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((30253 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (30253 / 20 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21991 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (21991 / 10 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((63153 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (63153 / 20 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((89773 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (89773 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((6328 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (6328 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((177181 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (177181 / 20 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((123291 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (123291 / 10 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((85354 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (85354 / 5 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((470621 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (470621 / 20 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30359 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (30359 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16131 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (16131 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7464 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7464 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8547 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (8547 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31349 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (31349 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((36133 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (36133 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16421 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (16421 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38093 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (38093 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6867 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (6867 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((35827 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (35827 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10523 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (10523 / 25 : ℚ))
    (R_lo_num := 4097) (R_lo_den := 1000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5153 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5153 / 10 : ℚ))
    (R_lo_num := 23287) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((62763 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (62763 / 100 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15221 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15221 / 20 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5532 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5532 / 5 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15887 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15887 / 10 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((45167 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (45167 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((12735 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (12735 / 4 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22286 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (22286 / 5 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((124061 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (124061 / 20 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((85887 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (85887 / 10 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((11839 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (11839 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19329 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (19329 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4059 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4059 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10631 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (10631 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24661 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (24661 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5557 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5557 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11597 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11597 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25127 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (25127 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1353 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1353 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((31577 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (31577 / 100 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((3829 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (3829 / 10 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((55667 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (55667 / 100 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((79931 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (79931 / 100 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5681 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (5681 / 5 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((8009 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (8009 / 5 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4485 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (4485 / 2 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((31209 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (31209 / 10 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((86423 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (86423 / 20 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((119129 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (119129 / 20 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12513 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (12513 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13139 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (13139 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2753 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2753 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1439 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1439 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3754 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3754 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16267 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (16267 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17519 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (17519 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1877 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1877 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((20021 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (20021 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28007 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (28007 / 100 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((8043 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (8043 / 20 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28583 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (28583 / 50 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((80591 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (80591 / 100 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4513 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (4513 / 4 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((31403 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (31403 / 20 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43481 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (43481 / 20 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((14984 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (14984 / 5 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8101 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (8101 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4253 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4253 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8911 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (8911 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2329 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2329 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9721 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9721 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10531 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (10531 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11341 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (11341 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3038 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3038 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6481 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6481 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7291 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7291 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((20233 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (20233 / 100 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28761 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (28761 / 100 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((40547 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (40547 / 100 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11353 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (11353 / 20 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((790 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (790 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5469 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (5469 / 5 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((6031 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (6031 / 4 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w5_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2839 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (2839 / 100 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 20903) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w11_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3127 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (3127 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 2303) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w3_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((856 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (856 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 5043) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w13_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((932 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (932 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 27453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w7_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2019 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (2019 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 5947) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((871 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (871 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1169 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1169 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2501 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (2501 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5333 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (5333 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5667 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (5667 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1311 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1311 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1201 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1201 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5507 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (5507 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6347 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (6347 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5769 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5769 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6691 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6691 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6031 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (6031 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6293 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6293 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3409 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3409 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3671 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3671 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7867 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7867 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8391 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8391 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((472 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (472 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((10489 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (10489 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1447 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1447 / 10 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((204 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (204 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1428 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (1428 / 5 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((19873 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (19873 / 50 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((55033 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (55033 / 100 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((75859 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (75859 / 100 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w5_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1837 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (1837 / 100 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 20903) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w11_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((81 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (81 / 4 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 2303) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w3_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2217 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (2217 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 5043) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w13_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2413 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2413 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 27453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w7_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1307 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (1307 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 5947) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2819 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (2819 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((3027 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (3027 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1619 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1619 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((863 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (863 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3669 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (3669 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((679 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (679 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((972 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (972 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((713 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (713 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4109 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4109 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((747 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (747 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1083 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1083 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((976 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (976 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((2037 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (2037 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2207 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2207 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4753 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (4753 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5093 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5093 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1358 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1358 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6111 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (6111 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((679 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (679 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((747 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (747 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10263 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10263 / 100 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14369 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (14369 / 100 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((19997 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (19997 / 100 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6922 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (6922 / 25 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((19083 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (19083 / 50 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w13_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31043 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (31043 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27277) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w7_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6723 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (6723 / 10 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 29537) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18118 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (18118 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((77799 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (77799 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20801 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (20801 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17737 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (17737 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((95557 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (95557 / 100 : ℚ))
    (R_lo_num := 27947) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5386 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (5386 / 5 : ℚ))
    (R_lo_num := 29929) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4845 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4845 / 4 : ℚ))
    (R_lo_num := 32051) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13589 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (13589 / 10 : ℚ))
    (R_lo_num := 8581) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7607 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (7607 / 5 : ℚ))
    (R_lo_num := 18379) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((34003 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (34003 / 20 : ℚ))
    (R_lo_num := 7873) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((42247 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (42247 / 20 : ℚ))
    (R_lo_num := 22573) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((52179 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (52179 / 20 : ℚ))
    (R_lo_num := 51777) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16029 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (16029 / 5 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15687 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15687 / 4 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((116061 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (116061 / 20 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((42404 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (42404 / 5 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((49081 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (49081 / 4 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((176063 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (176063 / 10 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((100349 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (100349 / 4 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((177677 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (177677 / 5 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1001561 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (1001561 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((351293 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (351293 / 5 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((196373 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (196373 / 2 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11934 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (11934 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((12811 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (12811 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10961 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (10961 / 20 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11683 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (11683 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((62071 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (62071 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((56903 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (56903 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16442 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (16442 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((60889 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (60889 / 100 : ℚ))
    (R_lo_num := 32051) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((69503 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (69503 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((68313 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (68313 / 100 : ℚ))
    (R_lo_num := 8581) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18318 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (18318 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38241 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (38241 / 50 : ℚ))
    (R_lo_num := 18379) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((21367 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (21367 / 25 : ℚ))
    (R_lo_num := 7873) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21237 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (21237 / 20 : ℚ))
    (R_lo_num := 22573) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2623 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2623 / 2 : ℚ))
    (R_lo_num := 51777) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32231 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (32231 / 20 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((39429 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (39429 / 20 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14586 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (14586 / 5 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((42633 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (42633 / 10 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24673 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (24673 / 4 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((88507 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (88507 / 10 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((63057 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (63057 / 5 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((178637 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (178637 / 10 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((251743 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (251743 / 10 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((353191 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (353191 / 10 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((98717 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (98717 / 2 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38477 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (38477 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8177 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (8177 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((37481 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (37481 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2166 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2166 / 5 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7871 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (7871 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2289 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2289 / 5 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41229 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (41229 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48263 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (48263 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43103 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (43103 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((22489 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (22489 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((53381 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (53381 / 100 : ℚ))
    (R_lo_num := 22573) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((65931 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (65931 / 100 : ℚ))
    (R_lo_num := 51777) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40507 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (40507 / 50 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((99107 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (99107 / 100 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29329 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (29329 / 20 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((42863 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (42863 / 20 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15504 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (15504 / 5 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((17797 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (17797 / 4 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25359 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (25359 / 4 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((89801 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (89801 / 10 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((253103 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (253103 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((355099 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (355099 / 20 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((124063 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (124063 / 5 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6172 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (6172 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12961 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12961 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15077 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (15077 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27157 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (27157 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3179 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3179 / 10 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28391 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (28391 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((14813 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (14813 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6419 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6419 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34563 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (34563 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20363 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (20363 / 50 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((49821 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (49821 / 100 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3686 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (3686 / 5 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((21547 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (21547 / 20 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6235 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (6235 / 4 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((44733 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (44733 / 20 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3187 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (3187 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((45143 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (45143 / 10 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25447 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (25447 / 4 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((178509 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (178509 / 20 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((124733 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (124733 / 10 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16261 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (16261 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((683 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (683 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4472 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4472 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18701 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (18701 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9757 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9757 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1057 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1057 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11383 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (11383 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6098 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6098 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((26019 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (26019 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((37059 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (37059 / 100 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((2708 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (2708 / 5 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3918 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (3918 / 5 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((22487 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (22487 / 20 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16021 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (16021 / 10 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((45387 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (45387 / 20 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((63961 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (63961 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((22434 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (22434 / 5 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((125407 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (125407 / 20 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10711 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (10711 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11247 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (11247 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5891 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5891 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6159 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (6159 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((12853 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (12853 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3481 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3481 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3749 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3749 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16067 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (16067 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8569 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8569 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((964 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (964 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((13613 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (13613 / 50 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39391 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (39391 / 100 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((28261 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (28261 / 50 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((40269 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (40269 / 50 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((5704 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (5704 / 5 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32153 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (32153 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((4511 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (4511 / 2 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31521 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (31521 / 10 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w5_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3867 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (3867 / 100 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 5201) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w11_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4257 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (4257 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 4581) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w3_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4659 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (4659 / 100 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 25067) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w13_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((507 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (507 / 10 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27277) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w7_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((549 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (549 / 10 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 29537) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2959 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (2959 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((6353 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (6353 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1359 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1359 / 20 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3621 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (3621 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1924 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (1924 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1411 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1411 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4077 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4077 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1852 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1852 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8617 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (8617 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7761 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (7761 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2271 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2271 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8113 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (8113 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((4233 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (4233 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2293 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2293 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9877 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (9877 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10583 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (10583 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2822 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2822 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12699 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (12699 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1411 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1411 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9901 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (9901 / 50 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((28413 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (28413 / 100 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20243 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (20243 / 50 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((14337 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (14337 / 25 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((40409 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (40409 / 50 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((22677 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (22677 / 20 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31691 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (31691 / 20 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w5_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2547 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (2547 / 100 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 5201) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w11_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((701 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (701 / 25 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 4581) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w3_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3069 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (3069 / 100 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 25067) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w13_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3339 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (3339 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27277) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w7_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((904 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (904 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 29537) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1949 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1949 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((837 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (837 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((179 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (179 / 4 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((477 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (477 / 10 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5069 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (5069 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4647 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4647 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5371 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (5371 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4879 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4879 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1419 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1419 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1278 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1278 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1496 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1496 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1336 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1336 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((1394 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (1394 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6041 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6041 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3253 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3253 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((697 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (697 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1487 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1487 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1673 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1673 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((4647 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (4647 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2556 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (2556 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((14283 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (14283 / 100 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5088 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (5088 / 25 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((28829 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (28829 / 100 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((40627 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (40627 / 100 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((56999 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (56999 / 100 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19914 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (19914 / 25 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w3_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17303 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (17303 / 25 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24927) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w13_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18823 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (18823 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27117) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((81501 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (81501 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((87823 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (87823 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((94251 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (94251 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4031 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (4031 / 4 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21479 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (21479 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2313 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (2313 / 2 : ℚ))
    (R_lo_num := 737) (R_lo_den := 250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6542 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (6542 / 5 : ℚ))
    (R_lo_num := 7921) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29529 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (29529 / 20 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33247 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (33247 / 20 : ℚ))
    (R_lo_num := 9149) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37357 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (37357 / 20 : ℚ))
    (R_lo_num := 9833) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((20947 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (20947 / 10 : ℚ))
    (R_lo_num := 42271) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((52423 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (52423 / 20 : ℚ))
    (R_lo_num := 24413) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6521 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6521 / 2 : ℚ))
    (R_lo_num := 56397) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40351 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (40351 / 10 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((9943 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (9943 / 2 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7462 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7462 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((110617 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (110617 / 10 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16234 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (16234 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((472559 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (472559 / 20 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((170753 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (170753 / 5 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((981347 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (981347 / 20 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((701401 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (701401 / 10 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((499086 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (499086 / 5 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2829919 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (2829919 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1998839 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1998839 / 10 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((58759 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (58759 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((63059 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (63059 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2697 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (2697 / 4 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14371 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (14371 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38171 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (38171 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34707 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (34707 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4044 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4044 / 5 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3716 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3716 / 5 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17093 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (17093 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41839 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (41839 / 50 : ℚ))
    (R_lo_num := 9149) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22523 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (22523 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((47011 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (47011 / 50 : ℚ))
    (R_lo_num := 9833) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5272 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5272 / 5 : ℚ))
    (R_lo_num := 42271) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6597 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6597 / 5 : ℚ))
    (R_lo_num := 24413) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8206 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (8206 / 5 : ℚ))
    (R_lo_num := 56397) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20311 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (20311 / 10 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((5005 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (5005 / 2 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((37561 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (37561 / 10 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((111361 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (111361 / 20 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((40858 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (40858 / 5 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((23787 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (23787 / 2 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((68761 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (68761 / 4 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((123494 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (123494 / 5 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((353061 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (353061 / 10 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1004891 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1004891 / 20 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((356121 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (356121 / 5 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1006147 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1006147 / 10 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45111 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (45111 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1923 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (1923 / 4 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((51077 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (51077 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23221 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (23221 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((54113 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (54113 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12191 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12191 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((57181 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (57181 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25543 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (25543 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((60277 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (60277 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13352 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (13352 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((55731 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (55731 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13283 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13283 / 20 : ℚ))
    (R_lo_num := 24413) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((41307 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (41307 / 50 : ℚ))
    (R_lo_num := 56397) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5112 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5112 / 5 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((25193 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (25193 / 20 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18907 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (18907 / 10 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((11211 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (11211 / 4 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((41133 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (41133 / 10 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((23947 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (23947 / 4 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((173059 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (173059 / 20 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((24865 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (24865 / 2 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((177719 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (177719 / 10 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((505827 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (505827 / 20 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((179259 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (179259 / 5 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1012919 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1012919 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7768 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7768 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7241 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7241 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16313 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (16313 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38257 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (38257 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34179 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (34179 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40329 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (40329 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35733 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (35733 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((37287 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (37287 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20197 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (20197 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43501 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (43501 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12866 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (12866 / 25 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((63407 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (63407 / 100 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((95171 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (95171 / 100 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((7054 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (7054 / 5 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4141 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (4141 / 2 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((6027 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (6027 / 2 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21778 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (21778 / 5 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((62581 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (62581 / 10 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((35783 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (35783 / 4 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((63654 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (63654 / 5 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((360931 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (360931 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((509869 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (509869 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20789 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (20789 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5457 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (5457 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5717 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5717 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23907 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (23907 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((24947 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (24947 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13513 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13513 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5821 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5821 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7796 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7796 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((33263 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (33263 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23953 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (23953 / 50 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((17754 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (17754 / 25 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5211 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (5211 / 5 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((15169 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (15169 / 10 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43849 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (43849 / 20 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((31501 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (31501 / 10 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((90059 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (90059 / 20 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((25633 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (25633 / 4 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9084 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (9084 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((25665 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (25665 / 2 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13909 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (13909 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3651 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3651 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((153 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (153 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3199 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3199 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((16691 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (16691 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9041 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (9041 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19473 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (19473 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20863 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (20863 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((11127 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (11127 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6259 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (6259 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((35747 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (35747 / 100 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((52461 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (52461 / 100 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((19089 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (19089 / 25 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5518 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (5518 / 5 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((31713 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (31713 / 20 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((45333 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (45333 / 20 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((64513 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (64513 / 20 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((91451 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (91451 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((129189 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (129189 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w5_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5157 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (5157 / 100 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 2071) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w11_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1419 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1419 / 25 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 22793) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w3_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1552 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (1552 / 25 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24927) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w13_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6753 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (6753 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27117) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((731 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (731 / 10 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7877 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (7877 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((4227 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (4227 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9039 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (9039 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9633 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (9633 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5117 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (5117 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4653 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4653 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10843 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (10843 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9771 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (9771 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11457 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (11457 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2559 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2559 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6039 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6039 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5351 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5351 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11167 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11167 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12097 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (12097 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3257 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3257 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13959 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (13959 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((14889 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (14889 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16751 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (16751 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((4653 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (4653 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((26407 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (26407 / 100 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((7687 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (7687 / 20 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13888 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (13888 / 25 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((19954 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (19954 / 25 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22819 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (22819 / 20 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((16237 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (16237 / 10 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46033 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (46033 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((65029 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (65029 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w5_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((69 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (69 / 2 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 2071) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w11_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1899 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1899 / 50 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 22793) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w3_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4153 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (4153 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24927) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w13_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2259 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2259 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27117) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4891 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (4891 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((527 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (527 / 10 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1414 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1414 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6047 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (6047 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1289 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (1289 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6847 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6847 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3113 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3113 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3627 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3627 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6537 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (6537 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3833 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3833 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1712 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1712 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8081 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (8081 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((358 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (358 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7471 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7471 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4047 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (4047 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2179 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2179 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9339 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (9339 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((4981 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (4981 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11207 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (11207 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((3113 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (3113 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13697 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (13697 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((9673 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (9673 / 50 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27963 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (27963 / 100 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((40177 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (40177 / 100 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((57431 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (57431 / 100 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((81731 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (81731 / 100 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23171 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (23171 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((32733 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (32733 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w3_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4148 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (4148 / 5 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w13_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18041 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (18041 / 20 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 26969) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((97597 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (97597 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4205 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (4205 / 4 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((22561 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (22561 / 20 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24119 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (24119 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25699 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (25699 / 20 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6944 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6944 / 5 : ℚ))
    (R_lo_num := 7763) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7883 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7883 / 5 : ℚ))
    (R_lo_num := 33489) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17853 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (17853 / 10 : ℚ))
    (R_lo_num := 9029) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40341 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (40341 / 20 : ℚ))
    (R_lo_num := 779) (R_lo_den := 200)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11371 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (11371 / 5 : ℚ))
    (R_lo_num := 21003) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((51187 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (51187 / 20 : ℚ))
    (R_lo_num := 45303) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16124 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (16124 / 5 : ℚ))
    (R_lo_num := 52691) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16157 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (16157 / 4 : ℚ))
    (R_lo_num := 15321) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25168 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (25168 / 5 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((124897 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (124897 / 20 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((95039 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (95039 / 10 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((285703 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (285703 / 20 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((425141 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (425141 / 20 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((125481 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (125481 / 4 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((919467 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (919467 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((133951 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (133951 / 2 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((194149 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (194149 / 2 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((560299 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (560299 / 4 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4026653 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (4026653 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((288379 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (288379 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2058923 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (2058923 / 5 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16561 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (16561 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17839 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (17839 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((38283 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (38283 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40927 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (40927 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21804 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (21804 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((92647 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (92647 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((83619 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (83619 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((98141 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (98141 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22472 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (22472 / 25 : ℚ))
    (R_lo_num := 9029) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10369 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (10369 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20311 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (20311 / 20 : ℚ))
    (R_lo_num := 779) (R_lo_den := 200)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21859 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (21859 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22901 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (22901 / 20 : ℚ))
    (R_lo_num := 21003) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6443 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6443 / 5 : ℚ))
    (R_lo_num := 45303) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32473 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (32473 / 20 : ℚ))
    (R_lo_num := 52691) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20337 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (20337 / 10 : ℚ))
    (R_lo_num := 15321) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((50687 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (50687 / 20 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15721 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15721 / 5 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((47851 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (47851 / 10 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((35962 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (35962 / 5 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((214053 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (214053 / 20 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((315891 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (315891 / 20 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23147 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (23147 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((674427 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (674427 / 20 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((977517 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (977517 / 20 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1410519 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1410519 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((506843 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (506843 / 5 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((725977 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (725977 / 5 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4146573 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (4146573 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27779 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (27779 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29599 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (29599 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15721 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (15721 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14189 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (14189 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((66613 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (66613 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29797 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (29797 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35191 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (35191 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15608 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (15608 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((37093 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (37093 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6527 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (6527 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((68107 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (68107 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((81749 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (81749 / 100 : ℚ))
    (R_lo_num := 52691) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20479 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (20479 / 20 : ℚ))
    (R_lo_num := 15321) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1276 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1276 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((31661 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (31661 / 20 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12046 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (12046 / 5 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((14485 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (14485 / 4 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((107773 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (107773 / 20 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((159047 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (159047 / 20 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46617 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (46617 / 4 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((169783 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (169783 / 10 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((123042 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (123042 / 5 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((710179 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (710179 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1020757 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (1020757 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1462083 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1462083 / 20 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((208775 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (208775 / 2 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21341 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (21341 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((38523 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (38523 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((45213 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (45213 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40449 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (40449 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((47771 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (47771 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1695 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1695 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25177 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (25177 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44301 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (44301 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11557 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11557 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2504 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2504 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13483 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (13483 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32123 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (32123 / 50 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15941 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15941 / 20 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1213 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1213 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((7293 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (7293 / 4 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27131 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (27131 / 10 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((40039 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (40039 / 10 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23471 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (23471 / 4 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((170967 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (170967 / 20 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12390 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (12390 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((357567 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (357567 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((513939 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (513939 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((736141 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (736141 / 20 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1051157 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (1051157 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((26147 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (26147 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5491 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (5491 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14381 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (14381 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34177 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (34177 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30069 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (30069 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((31377 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (31377 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8498 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (8498 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18303 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (18303 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((39221 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (39221 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10459 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10459 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30537 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (30537 / 50 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((91799 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (91799 / 100 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1366 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1366 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((20159 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (20159 / 10 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((59087 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (59087 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((4304 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (4304 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31191 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (31191 / 5 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((18003 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (18003 / 2 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((129381 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (129381 / 10 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((185319 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (185319 / 10 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((105849 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (105849 / 4 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17747 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (17747 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3727 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3727 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9761 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (9761 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20409 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (20409 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((21297 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (21297 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5768 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5768 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12423 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (12423 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26621 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (26621 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((7099 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (7099 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6389 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (6389 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((2311 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (2311 / 5 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((68777 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (68777 / 100 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((20299 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (20299 / 20 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29749 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (29749 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((2167 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (2167 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((62817 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (62817 / 20 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((90643 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (90643 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((130283 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (130283 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((46653 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (46653 / 5 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((66617 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (66617 / 5 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w5_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3373 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (3373 / 50 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 20627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w11_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3709 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (3709 / 50 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 5671) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w3_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8111 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (8111 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w13_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((441 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (441 / 5 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 26969) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9543 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (9543 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10279 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (10279 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1103 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1103 / 10 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11791 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (11791 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3141 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (3141 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6673 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6673 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6023 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (6023 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7069 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7069 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3162 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3162 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7469 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (7469 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((265 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (265 / 2 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3149 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3149 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13853 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (13853 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((2891 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (2891 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((783 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (783 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4216 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (4216 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18069 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (18069 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((9637 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (9637 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21683 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (21683 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((6023 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (6023 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8657 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (8657 / 25 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((51103 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (51103 / 100 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((74893 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (74893 / 100 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((21821 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (21821 / 20 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31627 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (31627 / 20 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((45637 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (45637 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16399 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (16399 / 5 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((23489 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (23489 / 5 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((134163 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (134163 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w5_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2289 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (2289 / 50 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 20627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w11_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1007 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1007 / 20 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 5671) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w3_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1101 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (1101 / 20 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w13_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2993 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2993 / 50 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 26969) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6477 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (6477 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6977 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (6977 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((3743 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (3743 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8003 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (8003 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2132 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (2132 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9059 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (9059 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2044 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2044 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2399 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2399 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1717 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1717 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10139 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (10139 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4497 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4497 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10687 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (10687 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4701 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (4701 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9811 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9811 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10629 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (10629 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5723 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5723 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3066 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3066 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6541 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6541 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14717 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (14717 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((4088 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (4088 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4497 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (4497 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((2573 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (2573 / 10 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((37707 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (37707 / 100 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((54933 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (54933 / 100 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((79621 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (79621 / 100 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((11489 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (11489 / 10 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16513 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (16513 / 10 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((23653 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (23653 / 10 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((67549 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (67549 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWEntry`) -/

section LookupInterface

/-- Certificate family for a `(n, r, W_lo)` entry. -/
inductive SchurWKind
  | directW
  | schurWJensen
  deriving DecidableEq, Repr

/-- Certified `(n, r, W_lo, H_val, kind)` entry in `schurWTable`. -/
structure SchurWEntry where
  n : ℕ
  r : ℕ
  W_lo : ℚ
  H_val : ℚ
  kind : SchurWKind
  deriving DecidableEq, Repr

/-- Complete table of all verified `(n, r, W_lo)` certificates. -/
def schurWTable : List SchurWEntry := [
    ⟨17, 4, (13 / 8 : ℚ), (25321 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (7 / 4 : ℚ), (13713 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (15 / 8 : ℚ), (1183 / 2 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (2 : ℚ), (15879 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (17 / 8 : ℚ), (33973 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (9 / 4 : ℚ), (36217 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (19 / 8 : ℚ), (77581 / 100 : ℚ), .directW⟩,
    ⟨17, 4, (5 / 2 : ℚ), (87071 / 100 : ℚ), .directW⟩,
    ⟨17, 4, (21 / 8 : ℚ), (24369 / 25 : ℚ), .directW⟩,
    ⟨17, 4, (11 / 4 : ℚ), (4355 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (23 / 8 : ℚ), (6068 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (3 : ℚ), (6751 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (13 / 4 : ℚ), (33257 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (7 / 2 : ℚ), (20357 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (15 / 4 : ℚ), (49589 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (4 : ℚ), (6013 / 2 : ℚ), .directW⟩,
    ⟨17, 4, (9 / 2 : ℚ), (87419 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (5 : ℚ), (125523 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (11 / 2 : ℚ), (178433 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (6 : ℚ), (25155 / 2 : ℚ), .directW⟩,
    ⟨17, 4, (13 / 2 : ℚ), (88041 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (7 : ℚ), (490103 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (15 / 2 : ℚ), (339297 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (8 : ℚ), (46770 : ℚ), .directW⟩,
    ⟨17, 5, (2 : ℚ), (2056 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (17 / 8 : ℚ), (10997 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (9 / 4 : ℚ), (46893 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (19 / 8 : ℚ), (24917 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (5 / 2 : ℚ), (46117 / 100 : ℚ), .directW⟩,
    ⟨17, 5, (5 / 2 : ℚ), (52809 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (21 / 8 : ℚ), (24521 / 50 : ℚ), .directW⟩,
    ⟨17, 5, (21 / 8 : ℚ), (13953 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (11 / 4 : ℚ), (27389 / 50 : ℚ), .directW⟩,
    ⟨17, 5, (11 / 4 : ℚ), (58841 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (23 / 8 : ℚ), (3053 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (3 : ℚ), (67933 / 100 : ℚ), .directW⟩,
    ⟨17, 5, (13 / 4 : ℚ), (83661 / 100 : ℚ), .directW⟩,
    ⟨17, 5, (7 / 2 : ℚ), (5121 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (15 / 4 : ℚ), (24949 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (4 : ℚ), (30253 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (9 / 2 : ℚ), (21991 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (5 : ℚ), (63153 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (11 / 2 : ℚ), (89773 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (6 : ℚ), (6328 : ℚ), .directW⟩,
    ⟨17, 5, (13 / 2 : ℚ), (177181 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (7 : ℚ), (123291 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (15 / 2 : ℚ), (85354 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (8 : ℚ), (470621 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (9 / 4 : ℚ), (30359 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (19 / 8 : ℚ), (16131 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (5 / 2 : ℚ), (7464 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (5 / 2 : ℚ), (8547 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (21 / 8 : ℚ), (31349 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (21 / 8 : ℚ), (36133 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (11 / 4 : ℚ), (16421 / 50 : ℚ), .directW⟩,
    ⟨17, 6, (11 / 4 : ℚ), (38093 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (23 / 8 : ℚ), (6867 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (3 : ℚ), (35827 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (13 / 4 : ℚ), (10523 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (7 / 2 : ℚ), (5153 / 10 : ℚ), .directW⟩,
    ⟨17, 6, (15 / 4 : ℚ), (62763 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (4 : ℚ), (15221 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (9 / 2 : ℚ), (5532 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (5 : ℚ), (15887 / 10 : ℚ), .directW⟩,
    ⟨17, 6, (11 / 2 : ℚ), (45167 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (6 : ℚ), (12735 / 4 : ℚ), .directW⟩,
    ⟨17, 6, (13 / 2 : ℚ), (22286 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (7 : ℚ), (124061 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (15 / 2 : ℚ), (85887 / 10 : ℚ), .directW⟩,
    ⟨17, 6, (8 : ℚ), (11839 : ℚ), .directW⟩,
    ⟨17, 7, (5 / 2 : ℚ), (19329 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (21 / 8 : ℚ), (4059 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (11 / 4 : ℚ), (10631 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (11 / 4 : ℚ), (24661 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (23 / 8 : ℚ), (5557 / 25 : ℚ), .directW⟩,
    ⟨17, 7, (3 : ℚ), (11597 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (13 / 4 : ℚ), (25127 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (7 / 2 : ℚ), (1353 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (15 / 4 : ℚ), (31577 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (4 : ℚ), (3829 / 10 : ℚ), .directW⟩,
    ⟨17, 7, (9 / 2 : ℚ), (55667 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (5 : ℚ), (79931 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (11 / 2 : ℚ), (5681 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (6 : ℚ), (8009 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (13 / 2 : ℚ), (4485 / 2 : ℚ), .directW⟩,
    ⟨17, 7, (7 : ℚ), (31209 / 10 : ℚ), .directW⟩,
    ⟨17, 7, (15 / 2 : ℚ), (86423 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (8 : ℚ), (119129 / 20 : ℚ), .directW⟩,
    ⟨17, 8, (5 / 2 : ℚ), (12513 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (21 / 8 : ℚ), (13139 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (11 / 4 : ℚ), (2753 / 20 : ℚ), .directW⟩,
    ⟨17, 8, (23 / 8 : ℚ), (1439 / 10 : ℚ), .directW⟩,
    ⟨17, 8, (3 : ℚ), (3754 / 25 : ℚ), .directW⟩,
    ⟨17, 8, (13 / 4 : ℚ), (16267 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (7 / 2 : ℚ), (17519 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (15 / 4 : ℚ), (1877 / 10 : ℚ), .directW⟩,
    ⟨17, 8, (4 : ℚ), (20021 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (9 / 2 : ℚ), (28007 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (5 : ℚ), (8043 / 20 : ℚ), .directW⟩,
    ⟨17, 8, (11 / 2 : ℚ), (28583 / 50 : ℚ), .directW⟩,
    ⟨17, 8, (6 : ℚ), (80591 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (13 / 2 : ℚ), (4513 / 4 : ℚ), .directW⟩,
    ⟨17, 8, (7 : ℚ), (31403 / 20 : ℚ), .directW⟩,
    ⟨17, 8, (15 / 2 : ℚ), (43481 / 20 : ℚ), .directW⟩,
    ⟨17, 8, (8 : ℚ), (14984 / 5 : ℚ), .directW⟩,
    ⟨17, 9, (5 / 2 : ℚ), (8101 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (21 / 8 : ℚ), (4253 / 50 : ℚ), .directW⟩,
    ⟨17, 9, (11 / 4 : ℚ), (8911 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (23 / 8 : ℚ), (2329 / 25 : ℚ), .directW⟩,
    ⟨17, 9, (3 : ℚ), (9721 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (13 / 4 : ℚ), (10531 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (7 / 2 : ℚ), (11341 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (15 / 4 : ℚ), (3038 / 25 : ℚ), .directW⟩,
    ⟨17, 9, (4 : ℚ), (6481 / 50 : ℚ), .directW⟩,
    ⟨17, 9, (9 / 2 : ℚ), (7291 / 50 : ℚ), .directW⟩,
    ⟨17, 9, (5 : ℚ), (20233 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (11 / 2 : ℚ), (28761 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (6 : ℚ), (40547 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (13 / 2 : ℚ), (11353 / 20 : ℚ), .directW⟩,
    ⟨17, 9, (7 : ℚ), (790 : ℚ), .directW⟩,
    ⟨17, 9, (15 / 2 : ℚ), (5469 / 5 : ℚ), .directW⟩,
    ⟨17, 9, (8 : ℚ), (6031 / 4 : ℚ), .directW⟩,
    ⟨17, 10, (5 / 4 : ℚ), (2839 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (11 / 8 : ℚ), (3127 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (3 / 2 : ℚ), (856 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (13 / 8 : ℚ), (932 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (7 / 4 : ℚ), (2019 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (15 / 8 : ℚ), (871 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (2 : ℚ), (1169 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (17 / 8 : ℚ), (2501 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (9 / 4 : ℚ), (5333 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (19 / 8 : ℚ), (5667 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (5 / 2 : ℚ), (1311 / 25 : ℚ), .directW⟩,
    ⟨17, 10, (5 / 2 : ℚ), (1201 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (21 / 8 : ℚ), (5507 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (21 / 8 : ℚ), (6347 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (11 / 4 : ℚ), (5769 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (11 / 4 : ℚ), (6691 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (23 / 8 : ℚ), (6031 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (3 : ℚ), (6293 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (13 / 4 : ℚ), (3409 / 50 : ℚ), .directW⟩,
    ⟨17, 10, (7 / 2 : ℚ), (3671 / 50 : ℚ), .directW⟩,
    ⟨17, 10, (15 / 4 : ℚ), (7867 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (4 : ℚ), (8391 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (9 / 2 : ℚ), (472 / 5 : ℚ), .directW⟩,
    ⟨17, 10, (5 : ℚ), (10489 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (11 / 2 : ℚ), (1447 / 10 : ℚ), .directW⟩,
    ⟨17, 10, (6 : ℚ), (204 : ℚ), .directW⟩,
    ⟨17, 10, (13 / 2 : ℚ), (1428 / 5 : ℚ), .directW⟩,
    ⟨17, 10, (7 : ℚ), (19873 / 50 : ℚ), .directW⟩,
    ⟨17, 10, (15 / 2 : ℚ), (55033 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (8 : ℚ), (75859 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (5 / 4 : ℚ), (1837 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (11 / 8 : ℚ), (81 / 4 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (3 / 2 : ℚ), (2217 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (13 / 8 : ℚ), (2413 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (7 / 4 : ℚ), (1307 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (15 / 8 : ℚ), (2819 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (2 : ℚ), (3027 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (17 / 8 : ℚ), (1619 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (9 / 4 : ℚ), (863 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (19 / 8 : ℚ), (3669 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (5 / 2 : ℚ), (679 / 20 : ℚ), .directW⟩,
    ⟨17, 11, (5 / 2 : ℚ), (972 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (21 / 8 : ℚ), (713 / 20 : ℚ), .directW⟩,
    ⟨17, 11, (21 / 8 : ℚ), (4109 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (11 / 4 : ℚ), (747 / 20 : ℚ), .directW⟩,
    ⟨17, 11, (11 / 4 : ℚ), (1083 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (23 / 8 : ℚ), (976 / 25 : ℚ), .directW⟩,
    ⟨17, 11, (3 : ℚ), (2037 / 50 : ℚ), .directW⟩,
    ⟨17, 11, (13 / 4 : ℚ), (2207 / 50 : ℚ), .directW⟩,
    ⟨17, 11, (7 / 2 : ℚ), (4753 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (15 / 4 : ℚ), (5093 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (4 : ℚ), (1358 / 25 : ℚ), .directW⟩,
    ⟨17, 11, (9 / 2 : ℚ), (6111 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (5 : ℚ), (679 / 10 : ℚ), .directW⟩,
    ⟨17, 11, (11 / 2 : ℚ), (747 / 10 : ℚ), .directW⟩,
    ⟨17, 11, (6 : ℚ), (10263 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (13 / 2 : ℚ), (14369 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (7 : ℚ), (19997 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (15 / 2 : ℚ), (6922 / 25 : ℚ), .directW⟩,
    ⟨17, 11, (8 : ℚ), (19083 / 50 : ℚ), .directW⟩,
    ⟨18, 4, (13 / 8 : ℚ), (31043 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (7 / 4 : ℚ), (6723 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (15 / 8 : ℚ), (18118 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (2 : ℚ), (77799 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (17 / 8 : ℚ), (20801 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (9 / 4 : ℚ), (17737 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (19 / 8 : ℚ), (95557 / 100 : ℚ), .directW⟩,
    ⟨18, 4, (5 / 2 : ℚ), (5386 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (21 / 8 : ℚ), (4845 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (11 / 4 : ℚ), (13589 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (23 / 8 : ℚ), (7607 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (3 : ℚ), (34003 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (13 / 4 : ℚ), (42247 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (7 / 2 : ℚ), (52179 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (15 / 4 : ℚ), (16029 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (4 : ℚ), (15687 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (9 / 2 : ℚ), (116061 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (5 : ℚ), (42404 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (11 / 2 : ℚ), (49081 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (6 : ℚ), (176063 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (13 / 2 : ℚ), (100349 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (7 : ℚ), (177677 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (15 / 2 : ℚ), (1001561 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (8 : ℚ), (351293 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (17 / 2 : ℚ), (196373 / 2 : ℚ), .directW⟩,
    ⟨18, 5, (15 / 8 : ℚ), (11934 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (2 : ℚ), (12811 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (17 / 8 : ℚ), (10961 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (9 / 4 : ℚ), (11683 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (19 / 8 : ℚ), (62071 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (5 / 2 : ℚ), (56903 / 100 : ℚ), .directW⟩,
    ⟨18, 5, (5 / 2 : ℚ), (16442 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (21 / 8 : ℚ), (60889 / 100 : ℚ), .directW⟩,
    ⟨18, 5, (21 / 8 : ℚ), (69503 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (11 / 4 : ℚ), (68313 / 100 : ℚ), .directW⟩,
    ⟨18, 5, (11 / 4 : ℚ), (18318 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (23 / 8 : ℚ), (38241 / 50 : ℚ), .directW⟩,
    ⟨18, 5, (3 : ℚ), (21367 / 25 : ℚ), .directW⟩,
    ⟨18, 5, (13 / 4 : ℚ), (21237 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (7 / 2 : ℚ), (2623 / 2 : ℚ), .directW⟩,
    ⟨18, 5, (15 / 4 : ℚ), (32231 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (4 : ℚ), (39429 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (9 / 2 : ℚ), (14586 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (5 : ℚ), (42633 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (11 / 2 : ℚ), (24673 / 4 : ℚ), .directW⟩,
    ⟨18, 5, (6 : ℚ), (88507 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (13 / 2 : ℚ), (63057 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (7 : ℚ), (178637 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (15 / 2 : ℚ), (251743 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (8 : ℚ), (353191 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (17 / 2 : ℚ), (98717 / 2 : ℚ), .directW⟩,
    ⟨18, 6, (9 / 4 : ℚ), (38477 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (19 / 8 : ℚ), (8177 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (5 / 2 : ℚ), (37481 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (5 / 2 : ℚ), (2166 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (21 / 8 : ℚ), (7871 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (21 / 8 : ℚ), (2289 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (11 / 4 : ℚ), (41229 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (11 / 4 : ℚ), (48263 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (23 / 8 : ℚ), (43103 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (3 : ℚ), (22489 / 50 : ℚ), .directW⟩,
    ⟨18, 6, (13 / 4 : ℚ), (53381 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (7 / 2 : ℚ), (65931 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (15 / 4 : ℚ), (40507 / 50 : ℚ), .directW⟩,
    ⟨18, 6, (4 : ℚ), (99107 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (9 / 2 : ℚ), (29329 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (5 : ℚ), (42863 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (11 / 2 : ℚ), (15504 / 5 : ℚ), .directW⟩,
    ⟨18, 6, (6 : ℚ), (17797 / 4 : ℚ), .directW⟩,
    ⟨18, 6, (13 / 2 : ℚ), (25359 / 4 : ℚ), .directW⟩,
    ⟨18, 6, (7 : ℚ), (89801 / 10 : ℚ), .directW⟩,
    ⟨18, 6, (15 / 2 : ℚ), (253103 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (8 : ℚ), (355099 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (17 / 2 : ℚ), (124063 / 5 : ℚ), .directW⟩,
    ⟨18, 7, (5 / 2 : ℚ), (6172 / 25 : ℚ), .directW⟩,
    ⟨18, 7, (21 / 8 : ℚ), (12961 / 50 : ℚ), .directW⟩,
    ⟨18, 7, (21 / 8 : ℚ), (15077 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (11 / 4 : ℚ), (27157 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (11 / 4 : ℚ), (3179 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (23 / 8 : ℚ), (28391 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (3 : ℚ), (14813 / 50 : ℚ), .directW⟩,
    ⟨18, 7, (13 / 4 : ℚ), (6419 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (7 / 2 : ℚ), (34563 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (15 / 4 : ℚ), (20363 / 50 : ℚ), .directW⟩,
    ⟨18, 7, (4 : ℚ), (49821 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (9 / 2 : ℚ), (3686 / 5 : ℚ), .directW⟩,
    ⟨18, 7, (5 : ℚ), (21547 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (11 / 2 : ℚ), (6235 / 4 : ℚ), .directW⟩,
    ⟨18, 7, (6 : ℚ), (44733 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (13 / 2 : ℚ), (3187 : ℚ), .directW⟩,
    ⟨18, 7, (7 : ℚ), (45143 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (15 / 2 : ℚ), (25447 / 4 : ℚ), .directW⟩,
    ⟨18, 7, (8 : ℚ), (178509 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (17 / 2 : ℚ), (124733 / 10 : ℚ), .directW⟩,
    ⟨18, 8, (5 / 2 : ℚ), (16261 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (21 / 8 : ℚ), (683 / 4 : ℚ), .directW⟩,
    ⟨18, 8, (11 / 4 : ℚ), (4472 / 25 : ℚ), .directW⟩,
    ⟨18, 8, (23 / 8 : ℚ), (18701 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (3 : ℚ), (9757 / 50 : ℚ), .directW⟩,
    ⟨18, 8, (13 / 4 : ℚ), (1057 / 5 : ℚ), .directW⟩,
    ⟨18, 8, (7 / 2 : ℚ), (11383 / 50 : ℚ), .directW⟩,
    ⟨18, 8, (15 / 4 : ℚ), (6098 / 25 : ℚ), .directW⟩,
    ⟨18, 8, (4 : ℚ), (26019 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (9 / 2 : ℚ), (37059 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (5 : ℚ), (2708 / 5 : ℚ), .directW⟩,
    ⟨18, 8, (11 / 2 : ℚ), (3918 / 5 : ℚ), .directW⟩,
    ⟨18, 8, (6 : ℚ), (22487 / 20 : ℚ), .directW⟩,
    ⟨18, 8, (13 / 2 : ℚ), (16021 / 10 : ℚ), .directW⟩,
    ⟨18, 8, (7 : ℚ), (45387 / 20 : ℚ), .directW⟩,
    ⟨18, 8, (15 / 2 : ℚ), (63961 / 20 : ℚ), .directW⟩,
    ⟨18, 8, (8 : ℚ), (22434 / 5 : ℚ), .directW⟩,
    ⟨18, 8, (17 / 2 : ℚ), (125407 / 20 : ℚ), .directW⟩,
    ⟨18, 9, (5 / 2 : ℚ), (10711 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (21 / 8 : ℚ), (11247 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (11 / 4 : ℚ), (5891 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (23 / 8 : ℚ), (6159 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (3 : ℚ), (12853 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (13 / 4 : ℚ), (3481 / 25 : ℚ), .directW⟩,
    ⟨18, 9, (7 / 2 : ℚ), (3749 / 25 : ℚ), .directW⟩,
    ⟨18, 9, (15 / 4 : ℚ), (16067 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (4 : ℚ), (8569 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (9 / 2 : ℚ), (964 / 5 : ℚ), .directW⟩,
    ⟨18, 9, (5 : ℚ), (13613 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (11 / 2 : ℚ), (39391 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (6 : ℚ), (28261 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (13 / 2 : ℚ), (40269 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (7 : ℚ), (5704 / 5 : ℚ), .directW⟩,
    ⟨18, 9, (15 / 2 : ℚ), (32153 / 20 : ℚ), .directW⟩,
    ⟨18, 9, (8 : ℚ), (4511 / 2 : ℚ), .directW⟩,
    ⟨18, 9, (17 / 2 : ℚ), (31521 / 10 : ℚ), .directW⟩,
    ⟨18, 10, (5 / 4 : ℚ), (3867 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (11 / 8 : ℚ), (4257 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (3 / 2 : ℚ), (4659 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (13 / 8 : ℚ), (507 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (7 / 4 : ℚ), (549 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (15 / 8 : ℚ), (2959 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (2 : ℚ), (6353 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (17 / 8 : ℚ), (1359 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (9 / 4 : ℚ), (3621 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (19 / 8 : ℚ), (1924 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (5 / 2 : ℚ), (1411 / 20 : ℚ), .directW⟩,
    ⟨18, 10, (5 / 2 : ℚ), (4077 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (21 / 8 : ℚ), (1852 / 25 : ℚ), .directW⟩,
    ⟨18, 10, (21 / 8 : ℚ), (8617 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (11 / 4 : ℚ), (7761 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (11 / 4 : ℚ), (2271 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (23 / 8 : ℚ), (8113 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (3 : ℚ), (4233 / 50 : ℚ), .directW⟩,
    ⟨18, 10, (13 / 4 : ℚ), (2293 / 25 : ℚ), .directW⟩,
    ⟨18, 10, (7 / 2 : ℚ), (9877 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (15 / 4 : ℚ), (10583 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (4 : ℚ), (2822 / 25 : ℚ), .directW⟩,
    ⟨18, 10, (9 / 2 : ℚ), (12699 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (5 : ℚ), (1411 / 10 : ℚ), .directW⟩,
    ⟨18, 10, (11 / 2 : ℚ), (9901 / 50 : ℚ), .directW⟩,
    ⟨18, 10, (6 : ℚ), (28413 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (13 / 2 : ℚ), (20243 / 50 : ℚ), .directW⟩,
    ⟨18, 10, (7 : ℚ), (14337 / 25 : ℚ), .directW⟩,
    ⟨18, 10, (15 / 2 : ℚ), (40409 / 50 : ℚ), .directW⟩,
    ⟨18, 10, (8 : ℚ), (22677 / 20 : ℚ), .directW⟩,
    ⟨18, 10, (17 / 2 : ℚ), (31691 / 20 : ℚ), .directW⟩,
    ⟨18, 11, (5 / 4 : ℚ), (2547 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (11 / 8 : ℚ), (701 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (3 / 2 : ℚ), (3069 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (13 / 8 : ℚ), (3339 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (7 / 4 : ℚ), (904 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (15 / 8 : ℚ), (1949 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (2 : ℚ), (837 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (17 / 8 : ℚ), (179 / 4 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (9 / 4 : ℚ), (477 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (19 / 8 : ℚ), (5069 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (5 / 2 : ℚ), (4647 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (5 / 2 : ℚ), (5371 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (21 / 8 : ℚ), (4879 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (21 / 8 : ℚ), (1419 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (11 / 4 : ℚ), (1278 / 25 : ℚ), .directW⟩,
    ⟨18, 11, (11 / 4 : ℚ), (1496 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (23 / 8 : ℚ), (1336 / 25 : ℚ), .directW⟩,
    ⟨18, 11, (3 : ℚ), (1394 / 25 : ℚ), .directW⟩,
    ⟨18, 11, (13 / 4 : ℚ), (6041 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (7 / 2 : ℚ), (3253 / 50 : ℚ), .directW⟩,
    ⟨18, 11, (15 / 4 : ℚ), (697 / 10 : ℚ), .directW⟩,
    ⟨18, 11, (4 : ℚ), (1487 / 20 : ℚ), .directW⟩,
    ⟨18, 11, (9 / 2 : ℚ), (1673 / 20 : ℚ), .directW⟩,
    ⟨18, 11, (5 : ℚ), (4647 / 50 : ℚ), .directW⟩,
    ⟨18, 11, (11 / 2 : ℚ), (2556 / 25 : ℚ), .directW⟩,
    ⟨18, 11, (6 : ℚ), (14283 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (13 / 2 : ℚ), (5088 / 25 : ℚ), .directW⟩,
    ⟨18, 11, (7 : ℚ), (28829 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (15 / 2 : ℚ), (40627 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (8 : ℚ), (56999 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (17 / 2 : ℚ), (19914 / 25 : ℚ), .directW⟩,
    ⟨19, 4, (3 / 2 : ℚ), (17303 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (13 / 8 : ℚ), (18823 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (7 / 4 : ℚ), (81501 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (15 / 8 : ℚ), (87823 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (2 : ℚ), (94251 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (17 / 8 : ℚ), (4031 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (9 / 4 : ℚ), (21479 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (19 / 8 : ℚ), (2313 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (5 / 2 : ℚ), (6542 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (21 / 8 : ℚ), (29529 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (11 / 4 : ℚ), (33247 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (23 / 8 : ℚ), (37357 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (3 : ℚ), (20947 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (13 / 4 : ℚ), (52423 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (7 / 2 : ℚ), (6521 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (15 / 4 : ℚ), (40351 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (4 : ℚ), (9943 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (9 / 2 : ℚ), (7462 : ℚ), .directW⟩,
    ⟨19, 4, (5 : ℚ), (110617 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (11 / 2 : ℚ), (16234 : ℚ), .directW⟩,
    ⟨19, 4, (6 : ℚ), (472559 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (13 / 2 : ℚ), (170753 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (7 : ℚ), (981347 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (15 / 2 : ℚ), (701401 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (8 : ℚ), (499086 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (17 / 2 : ℚ), (2829919 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (9 : ℚ), (1998839 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (15 / 8 : ℚ), (58759 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (2 : ℚ), (63059 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (17 / 8 : ℚ), (2697 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (9 / 4 : ℚ), (14371 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (19 / 8 : ℚ), (38171 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (5 / 2 : ℚ), (34707 / 50 : ℚ), .directW⟩,
    ⟨19, 5, (5 / 2 : ℚ), (4044 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (21 / 8 : ℚ), (3716 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (21 / 8 : ℚ), (17093 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (11 / 4 : ℚ), (41839 / 50 : ℚ), .directW⟩,
    ⟨19, 5, (11 / 4 : ℚ), (22523 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (23 / 8 : ℚ), (47011 / 50 : ℚ), .directW⟩,
    ⟨19, 5, (3 : ℚ), (5272 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (13 / 4 : ℚ), (6597 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (7 / 2 : ℚ), (8206 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (15 / 4 : ℚ), (20311 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (4 : ℚ), (5005 / 2 : ℚ), .directW⟩,
    ⟨19, 5, (9 / 2 : ℚ), (37561 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (5 : ℚ), (111361 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (11 / 2 : ℚ), (40858 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (6 : ℚ), (23787 / 2 : ℚ), .directW⟩,
    ⟨19, 5, (13 / 2 : ℚ), (68761 / 4 : ℚ), .directW⟩,
    ⟨19, 5, (7 : ℚ), (123494 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (15 / 2 : ℚ), (353061 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (8 : ℚ), (1004891 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (17 / 2 : ℚ), (356121 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (9 : ℚ), (1006147 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (17 / 8 : ℚ), (45111 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (9 / 4 : ℚ), (1923 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (19 / 8 : ℚ), (51077 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (5 / 2 : ℚ), (23221 / 50 : ℚ), .directW⟩,
    ⟨19, 6, (5 / 2 : ℚ), (54113 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (21 / 8 : ℚ), (12191 / 25 : ℚ), .directW⟩,
    ⟨19, 6, (21 / 8 : ℚ), (57181 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (11 / 4 : ℚ), (25543 / 50 : ℚ), .directW⟩,
    ⟨19, 6, (11 / 4 : ℚ), (60277 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (23 / 8 : ℚ), (13352 / 25 : ℚ), .directW⟩,
    ⟨19, 6, (3 : ℚ), (55731 / 100 : ℚ), .directW⟩,
    ⟨19, 6, (13 / 4 : ℚ), (13283 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (7 / 2 : ℚ), (41307 / 50 : ℚ), .directW⟩,
    ⟨19, 6, (15 / 4 : ℚ), (5112 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (4 : ℚ), (25193 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (9 / 2 : ℚ), (18907 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (5 : ℚ), (11211 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (11 / 2 : ℚ), (41133 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (6 : ℚ), (23947 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (13 / 2 : ℚ), (173059 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (7 : ℚ), (24865 / 2 : ℚ), .directW⟩,
    ⟨19, 6, (15 / 2 : ℚ), (177719 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (8 : ℚ), (505827 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (17 / 2 : ℚ), (179259 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (9 : ℚ), (1012919 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (5 / 2 : ℚ), (7768 / 25 : ℚ), .directW⟩,
    ⟨19, 7, (5 / 2 : ℚ), (7241 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (21 / 8 : ℚ), (16313 / 50 : ℚ), .directW⟩,
    ⟨19, 7, (21 / 8 : ℚ), (38257 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (11 / 4 : ℚ), (34179 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (11 / 4 : ℚ), (40329 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (23 / 8 : ℚ), (35733 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (3 : ℚ), (37287 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (13 / 4 : ℚ), (20197 / 50 : ℚ), .directW⟩,
    ⟨19, 7, (7 / 2 : ℚ), (43501 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (15 / 4 : ℚ), (12866 / 25 : ℚ), .directW⟩,
    ⟨19, 7, (4 : ℚ), (63407 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (9 / 2 : ℚ), (95171 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (5 : ℚ), (7054 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (11 / 2 : ℚ), (4141 / 2 : ℚ), .directW⟩,
    ⟨19, 7, (6 : ℚ), (6027 / 2 : ℚ), .directW⟩,
    ⟨19, 7, (13 / 2 : ℚ), (21778 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (7 : ℚ), (62581 / 10 : ℚ), .directW⟩,
    ⟨19, 7, (15 / 2 : ℚ), (35783 / 4 : ℚ), .directW⟩,
    ⟨19, 7, (8 : ℚ), (63654 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (17 / 2 : ℚ), (360931 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (9 : ℚ), (509869 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (5 / 2 : ℚ), (20789 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (21 / 8 : ℚ), (5457 / 25 : ℚ), .directW⟩,
    ⟨19, 8, (11 / 4 : ℚ), (5717 / 25 : ℚ), .directW⟩,
    ⟨19, 8, (23 / 8 : ℚ), (23907 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (3 : ℚ), (24947 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (13 / 4 : ℚ), (13513 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (7 / 2 : ℚ), (5821 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (15 / 4 : ℚ), (7796 / 25 : ℚ), .directW⟩,
    ⟨19, 8, (4 : ℚ), (33263 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (9 / 2 : ℚ), (23953 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (5 : ℚ), (17754 / 25 : ℚ), .directW⟩,
    ⟨19, 8, (11 / 2 : ℚ), (5211 / 5 : ℚ), .directW⟩,
    ⟨19, 8, (6 : ℚ), (15169 / 10 : ℚ), .directW⟩,
    ⟨19, 8, (13 / 2 : ℚ), (43849 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (7 : ℚ), (31501 / 10 : ℚ), .directW⟩,
    ⟨19, 8, (15 / 2 : ℚ), (90059 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (8 : ℚ), (25633 / 4 : ℚ), .directW⟩,
    ⟨19, 8, (17 / 2 : ℚ), (9084 : ℚ), .directW⟩,
    ⟨19, 8, (9 : ℚ), (25665 / 2 : ℚ), .directW⟩,
    ⟨19, 9, (5 / 2 : ℚ), (13909 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (21 / 8 : ℚ), (3651 / 25 : ℚ), .directW⟩,
    ⟨19, 9, (11 / 4 : ℚ), (153 : ℚ), .directW⟩,
    ⟨19, 9, (23 / 8 : ℚ), (3199 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (3 : ℚ), (16691 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (13 / 4 : ℚ), (9041 / 50 : ℚ), .directW⟩,
    ⟨19, 9, (7 / 2 : ℚ), (19473 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (15 / 4 : ℚ), (20863 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (4 : ℚ), (11127 / 50 : ℚ), .directW⟩,
    ⟨19, 9, (9 / 2 : ℚ), (6259 / 25 : ℚ), .directW⟩,
    ⟨19, 9, (5 : ℚ), (35747 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (11 / 2 : ℚ), (52461 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (6 : ℚ), (19089 / 25 : ℚ), .directW⟩,
    ⟨19, 9, (13 / 2 : ℚ), (5518 / 5 : ℚ), .directW⟩,
    ⟨19, 9, (7 : ℚ), (31713 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (15 / 2 : ℚ), (45333 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (8 : ℚ), (64513 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (17 / 2 : ℚ), (91451 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (9 : ℚ), (129189 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (5 / 4 : ℚ), (5157 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (11 / 8 : ℚ), (1419 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (3 / 2 : ℚ), (1552 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (13 / 8 : ℚ), (6753 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (7 / 4 : ℚ), (731 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (15 / 8 : ℚ), (7877 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (2 : ℚ), (4227 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (17 / 8 : ℚ), (9039 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (9 / 4 : ℚ), (9633 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (19 / 8 : ℚ), (5117 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (5 / 2 : ℚ), (4653 / 50 : ℚ), .directW⟩,
    ⟨19, 10, (5 / 2 : ℚ), (10843 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (21 / 8 : ℚ), (9771 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (21 / 8 : ℚ), (11457 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (11 / 4 : ℚ), (2559 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (11 / 4 : ℚ), (6039 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (23 / 8 : ℚ), (5351 / 50 : ℚ), .directW⟩,
    ⟨19, 10, (3 : ℚ), (11167 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (13 / 4 : ℚ), (12097 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (7 / 2 : ℚ), (3257 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (15 / 4 : ℚ), (13959 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (4 : ℚ), (14889 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (9 / 2 : ℚ), (16751 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (5 : ℚ), (4653 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (11 / 2 : ℚ), (26407 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (6 : ℚ), (7687 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (13 / 2 : ℚ), (13888 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (7 : ℚ), (19954 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (15 / 2 : ℚ), (22819 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (8 : ℚ), (16237 / 10 : ℚ), .directW⟩,
    ⟨19, 10, (17 / 2 : ℚ), (46033 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (9 : ℚ), (65029 / 20 : ℚ), .directW⟩,
    ⟨19, 11, (5 / 4 : ℚ), (69 / 2 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (11 / 8 : ℚ), (1899 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (3 / 2 : ℚ), (4153 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (13 / 8 : ℚ), (2259 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (7 / 4 : ℚ), (4891 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (15 / 8 : ℚ), (527 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (2 : ℚ), (1414 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (17 / 8 : ℚ), (6047 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (9 / 4 : ℚ), (1289 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (19 / 8 : ℚ), (6847 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (5 / 2 : ℚ), (3113 / 50 : ℚ), .directW⟩,
    ⟨19, 11, (5 / 2 : ℚ), (3627 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (21 / 8 : ℚ), (6537 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (21 / 8 : ℚ), (3833 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (11 / 4 : ℚ), (1712 / 25 : ℚ), .directW⟩,
    ⟨19, 11, (11 / 4 : ℚ), (8081 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (23 / 8 : ℚ), (358 / 5 : ℚ), .directW⟩,
    ⟨19, 11, (3 : ℚ), (7471 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (13 / 4 : ℚ), (4047 / 50 : ℚ), .directW⟩,
    ⟨19, 11, (7 / 2 : ℚ), (2179 / 25 : ℚ), .directW⟩,
    ⟨19, 11, (15 / 4 : ℚ), (9339 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (4 : ℚ), (4981 / 50 : ℚ), .directW⟩,
    ⟨19, 11, (9 / 2 : ℚ), (11207 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (5 : ℚ), (3113 / 25 : ℚ), .directW⟩,
    ⟨19, 11, (11 / 2 : ℚ), (13697 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (6 : ℚ), (9673 / 50 : ℚ), .directW⟩,
    ⟨19, 11, (13 / 2 : ℚ), (27963 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (7 : ℚ), (40177 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (15 / 2 : ℚ), (57431 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (8 : ℚ), (81731 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (17 / 2 : ℚ), (23171 / 20 : ℚ), .directW⟩,
    ⟨19, 11, (9 : ℚ), (32733 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (3 / 2 : ℚ), (4148 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (13 / 8 : ℚ), (18041 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (7 / 4 : ℚ), (97597 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (15 / 8 : ℚ), (4205 / 4 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (2 : ℚ), (22561 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (17 / 8 : ℚ), (24119 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (9 / 4 : ℚ), (25699 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (19 / 8 : ℚ), (6944 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (5 / 2 : ℚ), (7883 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (21 / 8 : ℚ), (17853 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (11 / 4 : ℚ), (40341 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (23 / 8 : ℚ), (11371 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (3 : ℚ), (51187 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (13 / 4 : ℚ), (16124 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (7 / 2 : ℚ), (16157 / 4 : ℚ), .directW⟩,
    ⟨20, 4, (15 / 4 : ℚ), (25168 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (4 : ℚ), (124897 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (9 / 2 : ℚ), (95039 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (5 : ℚ), (285703 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (11 / 2 : ℚ), (425141 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (6 : ℚ), (125481 / 4 : ℚ), .directW⟩,
    ⟨20, 4, (13 / 2 : ℚ), (919467 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (7 : ℚ), (133951 / 2 : ℚ), .directW⟩,
    ⟨20, 4, (15 / 2 : ℚ), (194149 / 2 : ℚ), .directW⟩,
    ⟨20, 4, (8 : ℚ), (560299 / 4 : ℚ), .directW⟩,
    ⟨20, 4, (17 / 2 : ℚ), (4026653 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (9 : ℚ), (288379 : ℚ), .directW⟩,
    ⟨20, 4, (19 / 2 : ℚ), (2058923 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (7 / 4 : ℚ), (16561 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (15 / 8 : ℚ), (17839 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (2 : ℚ), (38283 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (17 / 8 : ℚ), (40927 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (9 / 4 : ℚ), (21804 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (19 / 8 : ℚ), (92647 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (5 / 2 : ℚ), (83619 / 100 : ℚ), .directW⟩,
    ⟨20, 5, (5 / 2 : ℚ), (98141 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (21 / 8 : ℚ), (22472 / 25 : ℚ), .directW⟩,
    ⟨20, 5, (21 / 8 : ℚ), (10369 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (11 / 4 : ℚ), (20311 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (11 / 4 : ℚ), (21859 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (23 / 8 : ℚ), (22901 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (3 : ℚ), (6443 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (13 / 4 : ℚ), (32473 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (7 / 2 : ℚ), (20337 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (15 / 4 : ℚ), (50687 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (4 : ℚ), (15721 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (9 / 2 : ℚ), (47851 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (5 : ℚ), (35962 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (11 / 2 : ℚ), (214053 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (6 : ℚ), (315891 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (13 / 2 : ℚ), (23147 : ℚ), .directW⟩,
    ⟨20, 5, (7 : ℚ), (674427 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (15 / 2 : ℚ), (977517 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (8 : ℚ), (1410519 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (17 / 2 : ℚ), (506843 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (9 : ℚ), (725977 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (19 / 2 : ℚ), (4146573 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (17 / 8 : ℚ), (27779 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (9 / 4 : ℚ), (29599 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (19 / 8 : ℚ), (15721 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (5 / 2 : ℚ), (14189 / 25 : ℚ), .directW⟩,
    ⟨20, 6, (5 / 2 : ℚ), (66613 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (21 / 8 : ℚ), (29797 / 50 : ℚ), .directW⟩,
    ⟨20, 6, (21 / 8 : ℚ), (35191 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (11 / 4 : ℚ), (15608 / 25 : ℚ), .directW⟩,
    ⟨20, 6, (11 / 4 : ℚ), (37093 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (23 / 8 : ℚ), (6527 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (3 : ℚ), (68107 / 100 : ℚ), .directW⟩,
    ⟨20, 6, (13 / 4 : ℚ), (81749 / 100 : ℚ), .directW⟩,
    ⟨20, 6, (7 / 2 : ℚ), (20479 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (15 / 4 : ℚ), (1276 : ℚ), .directW⟩,
    ⟨20, 6, (4 : ℚ), (31661 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (9 / 2 : ℚ), (12046 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (5 : ℚ), (14485 / 4 : ℚ), .directW⟩,
    ⟨20, 6, (11 / 2 : ℚ), (107773 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (6 : ℚ), (159047 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (13 / 2 : ℚ), (46617 / 4 : ℚ), .directW⟩,
    ⟨20, 6, (7 : ℚ), (169783 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (15 / 2 : ℚ), (123042 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (8 : ℚ), (710179 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (17 / 2 : ℚ), (1020757 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (9 : ℚ), (1462083 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (19 / 2 : ℚ), (208775 / 2 : ℚ), .directW⟩,
    ⟨20, 7, (19 / 8 : ℚ), (21341 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (5 / 2 : ℚ), (38523 / 100 : ℚ), .directW⟩,
    ⟨20, 7, (5 / 2 : ℚ), (45213 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (21 / 8 : ℚ), (40449 / 100 : ℚ), .directW⟩,
    ⟨20, 7, (21 / 8 : ℚ), (47771 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (11 / 4 : ℚ), (1695 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (11 / 4 : ℚ), (25177 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (23 / 8 : ℚ), (44301 / 100 : ℚ), .directW⟩,
    ⟨20, 7, (3 : ℚ), (11557 / 25 : ℚ), .directW⟩,
    ⟨20, 7, (13 / 4 : ℚ), (2504 / 5 : ℚ), .directW⟩,
    ⟨20, 7, (7 / 2 : ℚ), (13483 / 25 : ℚ), .directW⟩,
    ⟨20, 7, (15 / 4 : ℚ), (32123 / 50 : ℚ), .directW⟩,
    ⟨20, 7, (4 : ℚ), (15941 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (9 / 2 : ℚ), (1213 : ℚ), .directW⟩,
    ⟨20, 7, (5 : ℚ), (7293 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (11 / 2 : ℚ), (27131 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (6 : ℚ), (40039 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (13 / 2 : ℚ), (23471 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (7 : ℚ), (170967 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (15 / 2 : ℚ), (12390 : ℚ), .directW⟩,
    ⟨20, 7, (8 : ℚ), (357567 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (17 / 2 : ℚ), (513939 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (9 : ℚ), (736141 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (19 / 2 : ℚ), (1051157 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (5 / 2 : ℚ), (26147 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (21 / 8 : ℚ), (5491 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (11 / 4 : ℚ), (14381 / 50 : ℚ), .directW⟩,
    ⟨20, 8, (11 / 4 : ℚ), (34177 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (23 / 8 : ℚ), (30069 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (3 : ℚ), (31377 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (13 / 4 : ℚ), (8498 / 25 : ℚ), .directW⟩,
    ⟨20, 8, (7 / 2 : ℚ), (18303 / 50 : ℚ), .directW⟩,
    ⟨20, 8, (15 / 4 : ℚ), (39221 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (4 : ℚ), (10459 / 25 : ℚ), .directW⟩,
    ⟨20, 8, (9 / 2 : ℚ), (30537 / 50 : ℚ), .directW⟩,
    ⟨20, 8, (5 : ℚ), (91799 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (11 / 2 : ℚ), (1366 : ℚ), .directW⟩,
    ⟨20, 8, (6 : ℚ), (20159 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (13 / 2 : ℚ), (59087 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (7 : ℚ), (4304 : ℚ), .directW⟩,
    ⟨20, 8, (15 / 2 : ℚ), (31191 / 5 : ℚ), .directW⟩,
    ⟨20, 8, (8 : ℚ), (18003 / 2 : ℚ), .directW⟩,
    ⟨20, 8, (17 / 2 : ℚ), (129381 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (9 : ℚ), (185319 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (19 / 2 : ℚ), (105849 / 4 : ℚ), .directW⟩,
    ⟨20, 9, (5 / 2 : ℚ), (17747 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (21 / 8 : ℚ), (3727 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (11 / 4 : ℚ), (9761 / 50 : ℚ), .directW⟩,
    ⟨20, 9, (23 / 8 : ℚ), (20409 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (3 : ℚ), (21297 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (13 / 4 : ℚ), (5768 / 25 : ℚ), .directW⟩,
    ⟨20, 9, (7 / 2 : ℚ), (12423 / 50 : ℚ), .directW⟩,
    ⟨20, 9, (15 / 4 : ℚ), (26621 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (4 : ℚ), (7099 / 25 : ℚ), .directW⟩,
    ⟨20, 9, (9 / 2 : ℚ), (6389 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (5 : ℚ), (2311 / 5 : ℚ), .directW⟩,
    ⟨20, 9, (11 / 2 : ℚ), (68777 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (6 : ℚ), (20299 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (13 / 2 : ℚ), (29749 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (7 : ℚ), (2167 : ℚ), .directW⟩,
    ⟨20, 9, (15 / 2 : ℚ), (62817 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (8 : ℚ), (90643 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (17 / 2 : ℚ), (130283 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (9 : ℚ), (46653 / 5 : ℚ), .directW⟩,
    ⟨20, 9, (19 / 2 : ℚ), (66617 / 5 : ℚ), .directW⟩,
    ⟨20, 10, (5 / 4 : ℚ), (3373 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (11 / 8 : ℚ), (3709 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (3 / 2 : ℚ), (8111 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (13 / 8 : ℚ), (441 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (7 / 4 : ℚ), (9543 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (15 / 8 : ℚ), (10279 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (2 : ℚ), (1103 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (17 / 8 : ℚ), (11791 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (9 / 4 : ℚ), (3141 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (19 / 8 : ℚ), (6673 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (5 / 2 : ℚ), (6023 / 50 : ℚ), .directW⟩,
    ⟨20, 10, (5 / 2 : ℚ), (7069 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (21 / 8 : ℚ), (3162 / 25 : ℚ), .directW⟩,
    ⟨20, 10, (21 / 8 : ℚ), (7469 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (11 / 4 : ℚ), (265 / 2 : ℚ), .directW⟩,
    ⟨20, 10, (11 / 4 : ℚ), (3149 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (23 / 8 : ℚ), (13853 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (3 : ℚ), (2891 / 20 : ℚ), .directW⟩,
    ⟨20, 10, (13 / 4 : ℚ), (783 / 5 : ℚ), .directW⟩,
    ⟨20, 10, (7 / 2 : ℚ), (4216 / 25 : ℚ), .directW⟩,
    ⟨20, 10, (15 / 4 : ℚ), (18069 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (4 : ℚ), (9637 / 50 : ℚ), .directW⟩,
    ⟨20, 10, (9 / 2 : ℚ), (21683 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (5 : ℚ), (6023 / 25 : ℚ), .directW⟩,
    ⟨20, 10, (11 / 2 : ℚ), (8657 / 25 : ℚ), .directW⟩,
    ⟨20, 10, (6 : ℚ), (51103 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (13 / 2 : ℚ), (74893 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (7 : ℚ), (21821 / 20 : ℚ), .directW⟩,
    ⟨20, 10, (15 / 2 : ℚ), (31627 / 20 : ℚ), .directW⟩,
    ⟨20, 10, (8 : ℚ), (45637 / 20 : ℚ), .directW⟩,
    ⟨20, 10, (17 / 2 : ℚ), (16399 / 5 : ℚ), .directW⟩,
    ⟨20, 10, (9 : ℚ), (23489 / 5 : ℚ), .directW⟩,
    ⟨20, 10, (19 / 2 : ℚ), (134163 / 20 : ℚ), .directW⟩,
    ⟨20, 11, (5 / 4 : ℚ), (2289 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (11 / 8 : ℚ), (1007 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (3 / 2 : ℚ), (1101 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (13 / 8 : ℚ), (2993 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (7 / 4 : ℚ), (6477 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (15 / 8 : ℚ), (6977 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (2 : ℚ), (3743 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (17 / 8 : ℚ), (8003 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (9 / 4 : ℚ), (2132 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (19 / 8 : ℚ), (9059 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (5 / 2 : ℚ), (2044 / 25 : ℚ), .directW⟩,
    ⟨20, 11, (5 / 2 : ℚ), (2399 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (21 / 8 : ℚ), (1717 / 20 : ℚ), .directW⟩,
    ⟨20, 11, (21 / 8 : ℚ), (10139 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (11 / 4 : ℚ), (4497 / 50 : ℚ), .directW⟩,
    ⟨20, 11, (11 / 4 : ℚ), (10687 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (23 / 8 : ℚ), (4701 / 50 : ℚ), .directW⟩,
    ⟨20, 11, (3 : ℚ), (9811 / 100 : ℚ), .directW⟩,
    ⟨20, 11, (13 / 4 : ℚ), (10629 / 100 : ℚ), .directW⟩,
    ⟨20, 11, (7 / 2 : ℚ), (5723 / 50 : ℚ), .directW⟩,
    ⟨20, 11, (15 / 4 : ℚ), (3066 / 25 : ℚ), .directW⟩,
    ⟨20, 11, (4 : ℚ), (6541 / 50 : ℚ), .directW⟩,
    ⟨20, 11, (9 / 2 : ℚ), (14717 / 100 : ℚ), .directW⟩,
    ⟨20, 11, (5 : ℚ), (4088 / 25 : ℚ), .directW⟩,
    ⟨20, 11, (11 / 2 : ℚ), (4497 / 25 : ℚ), .directW⟩,
    ⟨20, 11, (6 : ℚ), (2573 / 10 : ℚ), .directW⟩,
    ⟨20, 11, (13 / 2 : ℚ), (37707 / 100 : ℚ), .directW⟩,
    ⟨20, 11, (7 : ℚ), (54933 / 100 : ℚ), .directW⟩,
    ⟨20, 11, (15 / 2 : ℚ), (79621 / 100 : ℚ), .directW⟩,
    ⟨20, 11, (8 : ℚ), (11489 / 10 : ℚ), .directW⟩,
    ⟨20, 11, (17 / 2 : ℚ), (16513 / 10 : ℚ), .directW⟩,
    ⟨20, 11, (9 : ℚ), (23653 / 10 : ℚ), .directW⟩,
    ⟨20, 11, (19 / 2 : ℚ), (67549 / 20 : ℚ), .directW⟩
  ]

/-- Sharpest verified `SchurWEntry` for `(n, r)` valid on `[W_lo, ∞)`. -/
def bestSchurWEntry (n r : ℕ) (W_lo : ℚ) : Option SchurWEntry :=
  (schurWTable.filter (fun e => decide (e.n = n ∧ e.r = r ∧ e.W_lo ≤ W_lo))).foldl
    (fun acc e => match acc with | none => some e | some b => if b.H_val ≤ e.H_val then some e else some b)
    none

/-- Best certified `H_val` for `(n, r)` at energy floor `W_lo` (or `0` if none). -/
def bestSchurWH (n r : ℕ) (W_lo : ℚ) : ℚ :=
  match bestSchurWEntry n r W_lo with
  | none => 0
  | some e => e.H_val

end LookupInterface

end LonelyRunner.SchurShapeWCerts
