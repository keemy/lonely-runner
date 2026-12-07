module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLowBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 6..10)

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

def botGrid_6_c1 : List GridPt := [
    ⟨1, 8, 1, 2, 1, 1⟩,
    ⟨963, 4096, 1, 2, 1, 1⟩,
    ⟨725, 2048, 1, 2, 1, 1⟩,
    ⟨1015, 2048, 1, 2, 1, 1⟩,
    ⟨681, 1024, 1, 2, 1, 1⟩,
    ⟨861, 1024, 1, 2, 1, 1⟩,
    ⟨1971, 2048, 1, 2, 1, 1⟩,
    ⟨4087, 4096, 1, 2, 1, 1⟩,
    ⟨4095, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_6_c1 : checkBotGridOk 6 1 1 99991 50000 botGrid_6_c1 = true := by
  decide +kernel

def botGrid_6_copt : List GridPt := [
    ⟨627, 4096, 37, 2000, 5013, 5000⟩,
    ⟨81, 256, 131, 2000, 2523, 2500⟩,
    ⟨533, 1024, 613, 4000, 51083, 50000⟩,
    ⟨387, 512, 589, 2000, 52101, 50000⟩,
    ⟨959, 1024, 879, 2000, 3323, 3125⟩,
    ⟨4079, 4096, 62, 125, 5359, 5000⟩,
    ⟨4095, 4096, 1, 2, 2681, 2500⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_6_copt : checkBotGridOk 6 23 20 46613 25000 botGrid_6_copt = true := by
  decide +kernel

def botGrid_7_c1 : List GridPt := [
    ⟨181, 2048, 1, 2, 1, 1⟩,
    ⟨625, 4096, 1, 2, 1, 1⟩,
    ⟨27, 128, 1, 2, 1, 1⟩,
    ⟨555, 2048, 1, 2, 1, 1⟩,
    ⟨695, 2048, 1, 2, 1, 1⟩,
    ⟨865, 2048, 1, 2, 1, 1⟩,
    ⟨1081, 2048, 1, 2, 1, 1⟩,
    ⟨677, 1024, 1, 2, 1, 1⟩,
    ⟨3331, 4096, 1, 2, 1, 1⟩,
    ⟨3851, 4096, 1, 2, 1, 1⟩,
    ⟨2035, 2048, 1, 2, 1, 1⟩,
    ⟨2047, 2048, 1, 2, 1, 1⟩,
    ⟨4095, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_7_c1 : checkBotGridOk 7 1 1 99981 50000 botGrid_7_c1 = true := by
  decide +kernel

def botGrid_7_copt : List GridPt := [
    ⟨115, 1024, 21, 2000, 25037, 25000⟩,
    ⟨891, 4096, 137, 4000, 628, 625⟩,
    ⟨351, 1024, 3, 40, 50527, 50000⟩,
    ⟨2077, 4096, 293, 2000, 10207, 10000⟩,
    ⟨2921, 4096, 1061, 4000, 51889, 50000⟩,
    ⟨231, 256, 1637, 4000, 3309, 3125⟩,
    ⟨2025, 2048, 489, 1000, 53537, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 26809, 25000⟩,
    ⟨4095, 4096, 1, 2, 2681, 2500⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_7_copt : checkBotGridOk 7 23 20 18647 10000 botGrid_7_copt = true := by
  decide +kernel

def botGrid_8_c1 : List GridPt := [
    ⟨1, 16, 1, 2, 1, 1⟩,
    ⟨101, 1024, 1, 2, 1, 1⟩,
    ⟨509, 4096, 1, 2, 1, 1⟩,
    ⟨37, 256, 1, 2, 1, 1⟩,
    ⟨331, 2048, 1, 2, 1, 1⟩,
    ⟨725, 4096, 1, 2, 1, 1⟩,
    ⟨49, 256, 1, 2, 1, 1⟩,
    ⟨105, 512, 1, 2, 1, 1⟩,
    ⟨897, 4096, 1, 2, 1, 1⟩,
    ⟨239, 1024, 1, 2, 1, 1⟩,
    ⟨509, 2048, 1, 2, 1, 1⟩,
    ⟨1087, 4096, 1, 2, 1, 1⟩,
    ⟨291, 1024, 1, 2, 1, 1⟩,
    ⟨627, 2048, 1, 2, 1, 1⟩,
    ⟨1361, 4096, 1, 2, 1, 1⟩,
    ⟨747, 2048, 1, 2, 1, 1⟩,
    ⟨831, 2048, 1, 2, 1, 1⟩,
    ⟨471, 1024, 1, 2, 1, 1⟩,
    ⟨545, 1024, 1, 2, 1, 1⟩,
    ⟨2577, 4096, 1, 2, 1, 1⟩,
    ⟨385, 512, 1, 2, 1, 1⟩,
    ⟨3615, 4096, 1, 2, 1, 1⟩,
    ⟨249, 256, 1, 2, 1, 1⟩,
    ⟨2045, 2048, 1, 2, 1, 1⟩,
    ⟨4095, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_8_c1 : checkBotGridOk 8 1 1 6249 3125 botGrid_8_c1 = true := by
  decide +kernel

def botGrid_8_copt : List GridPt := [
    ⟨337, 4096, 3, 500, 25021, 25000⟩,
    ⟨603, 4096, 69, 4000, 50121, 50000⟩,
    ⟨109, 512, 33, 1000, 6279, 6250⟩,
    ⟨149, 512, 227, 4000, 50399, 50000⟩,
    ⟨1613, 4096, 19, 200, 50669, 50000⟩,
    ⟨1099, 2048, 323, 2000, 25571, 25000⟩,
    ⟨739, 1024, 271, 1000, 51931, 50000⟩,
    ⟨921, 1024, 1627, 4000, 2117, 2000⟩,
    ⟨4043, 4096, 1949, 4000, 13381, 12500⟩,
    ⟨2047, 2048, 1999, 4000, 26809, 25000⟩,
    ⟨4095, 4096, 1, 2, 2681, 2500⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_8_copt : checkBotGridOk 8 23 20 9323 5000 botGrid_8_copt = true := by
  decide +kernel

def botGrid_9_c1 : List GridPt := [
    ⟨13, 256, 1, 2, 1, 1⟩,
    ⟨317, 4096, 1, 2, 1, 1⟩,
    ⟨97, 1024, 1, 2, 1, 1⟩,
    ⟨219, 2048, 1, 2, 1, 1⟩,
    ⟨119, 1024, 1, 2, 1, 1⟩,
    ⟨253, 2048, 1, 2, 1, 1⟩,
    ⟨531, 4096, 1, 2, 1, 1⟩,
    ⟨551, 4096, 1, 2, 1, 1⟩,
    ⟨569, 4096, 1, 2, 1, 1⟩,
    ⟨73, 512, 1, 2, 1, 1⟩,
    ⟨299, 2048, 1, 2, 1, 1⟩,
    ⟨305, 2048, 1, 2, 1, 1⟩,
    ⟨621, 4096, 1, 2, 1, 1⟩,
    ⟨631, 4096, 1, 2, 1, 1⟩,
    ⟨641, 4096, 1, 2, 1, 1⟩,
    ⟨649, 4096, 1, 2, 1, 1⟩,
    ⟨657, 4096, 1, 2, 1, 1⟩,
    ⟨665, 4096, 1, 2, 1, 1⟩,
    ⟨21, 128, 1, 2, 1, 1⟩,
    ⟨679, 4096, 1, 2, 1, 1⟩,
    ⟨343, 2048, 1, 2, 1, 1⟩,
    ⟨693, 4096, 1, 2, 1, 1⟩,
    ⟨699, 4096, 1, 2, 1, 1⟩,
    ⟨705, 4096, 1, 2, 1, 1⟩,
    ⟨711, 4096, 1, 2, 1, 1⟩,
    ⟨717, 4096, 1, 2, 1, 1⟩,
    ⟨723, 4096, 1, 2, 1, 1⟩,
    ⟨729, 4096, 1, 2, 1, 1⟩,
    ⟨735, 4096, 1, 2, 1, 1⟩,
    ⟨741, 4096, 1, 2, 1, 1⟩,
    ⟨747, 4096, 1, 2, 1, 1⟩,
    ⟨753, 4096, 1, 2, 1, 1⟩,
    ⟨759, 4096, 1, 2, 1, 1⟩,
    ⟨765, 4096, 1, 2, 1, 1⟩,
    ⟨193, 1024, 1, 2, 1, 1⟩,
    ⟨389, 2048, 1, 2, 1, 1⟩,
    ⟨785, 4096, 1, 2, 1, 1⟩,
    ⟨99, 512, 1, 2, 1, 1⟩,
    ⟨25, 128, 1, 2, 1, 1⟩,
    ⟨101, 512, 1, 2, 1, 1⟩,
    ⟨51, 256, 1, 2, 1, 1⟩,
    ⟨825, 4096, 1, 2, 1, 1⟩,
    ⟨835, 4096, 1, 2, 1, 1⟩,
    ⟨845, 4096, 1, 2, 1, 1⟩,
    ⟨857, 4096, 1, 2, 1, 1⟩,
    ⟨869, 4096, 1, 2, 1, 1⟩,
    ⟨883, 4096, 1, 2, 1, 1⟩,
    ⟨449, 2048, 1, 2, 1, 1⟩,
    ⟨915, 4096, 1, 2, 1, 1⟩,
    ⟨467, 2048, 1, 2, 1, 1⟩,
    ⟨239, 1024, 1, 2, 1, 1⟩,
    ⟨491, 2048, 1, 2, 1, 1⟩,
    ⟨1013, 4096, 1, 2, 1, 1⟩,
    ⟨1049, 4096, 1, 2, 1, 1⟩,
    ⟨547, 2048, 1, 2, 1, 1⟩,
    ⟨575, 2048, 1, 2, 1, 1⟩,
    ⟨611, 2048, 1, 2, 1, 1⟩,
    ⟨1317, 4096, 1, 2, 1, 1⟩,
    ⟨181, 512, 1, 2, 1, 1⟩,
    ⟨409, 1024, 1, 2, 1, 1⟩,
    ⟨15, 32, 1, 2, 1, 1⟩,
    ⟨1185, 2048, 1, 2, 1, 1⟩,
    ⟨773, 1024, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_9_c1 : checkBotGridOk 9 1 1 96959 50000 botGrid_9_c1 = true := by
  decide +kernel

def botGrid_9_copt : List GridPt := [
    ⟨247, 4096, 7, 2000, 2001, 2000⟩,
    ⟨203, 2048, 17, 2000, 2503, 2500⟩,
    ⟨267, 2048, 11, 800, 50097, 50000⟩,
    ⟨327, 2048, 79, 4000, 50139, 50000⟩,
    ⟨777, 4096, 27, 1000, 5019, 5000⟩,
    ⟨915, 4096, 143, 4000, 50251, 50000⟩,
    ⟨1083, 4096, 6, 125, 50337, 50000⟩,
    ⟨1301, 4096, 33, 500, 3154, 3125⟩,
    ⟨401, 1024, 377, 4000, 50663, 50000⟩,
    ⟨1021, 2048, 569, 4000, 10201, 10000⟩,
    ⟨2661, 4096, 9, 40, 25799, 25000⟩,
    ⟨1695, 2048, 1391, 4000, 52491, 50000⟩,
    ⟨3927, 4096, 23, 50, 53321, 50000⟩,
    ⟨2043, 2048, 1991, 4000, 53603, 50000⟩,
    ⟨4095, 4096, 1, 2, 2681, 2500⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_9_copt : checkBotGridOk 9 23 20 9323 5000 botGrid_9_copt = true := by
  decide +kernel

def botGrid_10_c1 : List GridPt := [
    ⟨91, 2048, 1, 2, 1, 1⟩,
    ⟨69, 1024, 1, 2, 1, 1⟩,
    ⟨335, 4096, 1, 2, 1, 1⟩,
    ⟨377, 4096, 1, 2, 1, 1⟩,
    ⟨51, 512, 1, 2, 1, 1⟩,
    ⟨433, 4096, 1, 2, 1, 1⟩,
    ⟨453, 4096, 1, 2, 1, 1⟩,
    ⟨235, 2048, 1, 2, 1, 1⟩,
    ⟨121, 1024, 1, 2, 1, 1⟩,
    ⟨31, 256, 1, 2, 1, 1⟩,
    ⟨507, 4096, 1, 2, 1, 1⟩,
    ⟨517, 4096, 1, 2, 1, 1⟩,
    ⟨263, 2048, 1, 2, 1, 1⟩,
    ⟨267, 2048, 1, 2, 1, 1⟩,
    ⟨541, 4096, 1, 2, 1, 1⟩,
    ⟨137, 1024, 1, 2, 1, 1⟩,
    ⟨277, 2048, 1, 2, 1, 1⟩,
    ⟨35, 256, 1, 2, 1, 1⟩,
    ⟨283, 2048, 1, 2, 1, 1⟩,
    ⟨571, 4096, 1, 2, 1, 1⟩,
    ⟨9, 64, 1, 2, 1, 1⟩,
    ⟨581, 4096, 1, 2, 1, 1⟩,
    ⟨293, 2048, 1, 2, 1, 1⟩,
    ⟨591, 4096, 1, 2, 1, 1⟩,
    ⟨595, 4096, 1, 2, 1, 1⟩,
    ⟨75, 512, 1, 2, 1, 1⟩,
    ⟨151, 1024, 1, 2, 1, 1⟩,
    ⟨609, 4096, 1, 2, 1, 1⟩,
    ⟨613, 4096, 1, 2, 1, 1⟩,
    ⟨309, 2048, 1, 2, 1, 1⟩,
    ⟨311, 2048, 1, 2, 1, 1⟩,
    ⟨627, 4096, 1, 2, 1, 1⟩,
    ⟨631, 4096, 1, 2, 1, 1⟩,
    ⟨159, 1024, 1, 2, 1, 1⟩,
    ⟨641, 4096, 1, 2, 1, 1⟩,
    ⟨323, 2048, 1, 2, 1, 1⟩,
    ⟨651, 4096, 1, 2, 1, 1⟩,
    ⟨41, 256, 1, 2, 1, 1⟩,
    ⟨661, 4096, 1, 2, 1, 1⟩,
    ⟨667, 4096, 1, 2, 1, 1⟩,
    ⟨673, 4096, 1, 2, 1, 1⟩,
    ⟨85, 512, 1, 2, 1, 1⟩,
    ⟨687, 4096, 1, 2, 1, 1⟩,
    ⟨347, 2048, 1, 2, 1, 1⟩,
    ⟨351, 2048, 1, 2, 1, 1⟩,
    ⟨711, 4096, 1, 2, 1, 1⟩,
    ⟨721, 4096, 1, 2, 1, 1⟩,
    ⟨183, 1024, 1, 2, 1, 1⟩,
    ⟨93, 512, 1, 2, 1, 1⟩,
    ⟨379, 2048, 1, 2, 1, 1⟩,
    ⟨773, 4096, 1, 2, 1, 1⟩,
    ⟨99, 512, 1, 2, 1, 1⟩,
    ⟨813, 4096, 1, 2, 1, 1⟩,
    ⟨839, 4096, 1, 2, 1, 1⟩,
    ⟨435, 2048, 1, 2, 1, 1⟩,
    ⟨909, 4096, 1, 2, 1, 1⟩,
    ⟨15, 64, 1, 2, 1, 1⟩,
    ⟨1027, 4096, 1, 2, 1, 1⟩,
    ⟨1121, 4096, 1, 2, 1, 1⟩,
    ⟨1259, 4096, 1, 2, 1, 1⟩,
    ⟨1477, 4096, 1, 2, 1, 1⟩,
    ⟨1855, 4096, 1, 2, 1, 1⟩,
    ⟨2587, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_10_c1 : checkBotGridOk 10 1 1 18639 10000 botGrid_10_c1 = true := by
  decide +kernel

def botGrid_10_copt : List GridPt := [
    ⟨23, 512, 1, 500, 25007, 25000⟩,
    ⟨35, 512, 17, 4000, 5003, 5000⟩,
    ⟨171, 2048, 1, 160, 12511, 12500⟩,
    ⟨385, 4096, 3, 400, 50053, 50000⟩,
    ⟨209, 2048, 7, 800, 25031, 25000⟩,
    ⟨111, 1024, 1, 100, 5007, 5000⟩,
    ⟨465, 4096, 43, 4000, 12519, 12500⟩,
    ⟨483, 4096, 23, 2000, 50081, 50000⟩,
    ⟨499, 4096, 49, 4000, 25043, 25000⟩,
    ⟨1, 8, 51, 4000, 5009, 5000⟩,
    ⟨131, 1024, 53, 4000, 50093, 50000⟩,
    ⟨267, 2048, 11, 800, 50097, 50000⟩,
    ⟨17, 128, 57, 4000, 501, 500⟩,
    ⟨553, 4096, 59, 4000, 6263, 6250⟩,
    ⟨561, 4096, 3, 200, 10021, 10000⟩,
    ⟨71, 512, 31, 2000, 50109, 50000⟩,
    ⟨575, 4096, 63, 4000, 50111, 50000⟩,
    ⟨291, 2048, 2, 125, 3132, 3125⟩,
    ⟨589, 4096, 33, 2000, 12529, 12500⟩,
    ⟨595, 4096, 67, 4000, 25059, 25000⟩,
    ⟨601, 4096, 17, 1000, 50119, 50000⟩,
    ⟨303, 2048, 69, 4000, 50121, 50000⟩,
    ⟨153, 1024, 7, 400, 50123, 50000⟩,
    ⟨617, 4096, 71, 4000, 401, 400⟩,
    ⟨623, 4096, 73, 4000, 3133, 3125⟩,
    ⟨157, 1024, 37, 2000, 5013, 5000⟩,
    ⟨317, 2048, 3, 160, 12533, 12500⟩,
    ⟨639, 4096, 19, 1000, 50133, 50000⟩,
    ⟨161, 1024, 77, 4000, 10027, 10000⟩,
    ⟨325, 2048, 39, 2000, 50137, 50000⟩,
    ⟨655, 4096, 1, 50, 2507, 2500⟩,
    ⟨661, 4096, 81, 4000, 25071, 25000⟩,
    ⟨333, 2048, 41, 2000, 3134, 3125⟩,
    ⟨21, 128, 83, 4000, 25073, 25000⟩,
    ⟨339, 2048, 17, 800, 50149, 50000⟩,
    ⟨685, 4096, 43, 2000, 50151, 50000⟩,
    ⟨691, 4096, 87, 4000, 50153, 50000⟩,
    ⟨349, 2048, 89, 4000, 12539, 12500⟩,
    ⟨353, 2048, 91, 4000, 627, 625⟩,
    ⟨713, 4096, 23, 1000, 50161, 50000⟩,
    ⟨361, 2048, 19, 800, 50167, 50000⟩,
    ⟨731, 4096, 97, 4000, 5017, 5000⟩,
    ⟨185, 1024, 99, 4000, 25087, 25000⟩,
    ⟨751, 4096, 101, 4000, 50177, 50000⟩,
    ⟨763, 4096, 13, 500, 50183, 50000⟩,
    ⟨775, 4096, 107, 4000, 12547, 12500⟩,
    ⟨395, 2048, 111, 4000, 10039, 10000⟩,
    ⟨403, 2048, 23, 800, 25101, 25000⟩,
    ⟨825, 4096, 3, 100, 50211, 50000⟩,
    ⟨847, 4096, 1, 32, 50219, 50000⟩,
    ⟨873, 4096, 33, 1000, 6279, 6250⟩,
    ⟨903, 4096, 7, 200, 25123, 25000⟩,
    ⟨235, 1024, 3, 80, 50263, 50000⟩,
    ⟨987, 4096, 41, 1000, 3143, 3125⟩,
    ⟨523, 2048, 181, 4000, 25159, 25000⟩,
    ⟨1123, 4096, 41, 800, 1259, 1250⟩,
    ⟨307, 1024, 239, 4000, 2521, 2500⟩,
    ⟨1375, 4096, 29, 400, 5051, 5000⟩,
    ⟨1591, 4096, 93, 1000, 10131, 10000⟩,
    ⟨959, 2048, 511, 4000, 50901, 50000⟩,
    ⟨2413, 4096, 759, 4000, 3209, 3125⟩,
    ⟨3093, 4096, 147, 500, 26049, 25000⟩,
    ⟨471, 512, 849, 2000, 53057, 50000⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_10_copt : checkBotGridOk 10 23 20 46461 25000 botGrid_10_copt = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem directW_6_r1_w13_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5197 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (5197 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w13_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5197 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((5197 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w27_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5397 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (5397 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w27_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5397 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((5397 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w7_4 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5597 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (5597 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w7_4 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5597 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((5597 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w29_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5797 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (5797 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w29_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5797 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((5797 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w15_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5997 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (5997 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w15_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5997 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((5997 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w31_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6197 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (6197 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w31_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6197 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((6197 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w2_1 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((6397 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (6397 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w2_1 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((6397 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((6397 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w33_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6597 / 100 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (6597 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w33_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6597 / 50 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((6597 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w17_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1699 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1699 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w17_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3398 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1699 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w35_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1749 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (1749 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w35_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3498 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1749 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w9_4 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1799 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (1799 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w9_4 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3598 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1799 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w37_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1849 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (1849 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w37_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3698 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1849 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w19_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1899 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (1899 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w19_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3798 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1899 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w39_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1949 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (1949 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w39_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3898 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1949 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w5_2 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1999 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1999 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w5_2 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3998 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1999 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w41_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2049 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (2049 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w41_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4098 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((2049 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w21_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2099 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2099 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w21_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4198 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((2099 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w43_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2149 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2149 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w43_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4298 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((2149 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w11_4 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2199 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2199 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w11_4 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4398 / 25 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((2199 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w45_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1799 / 20 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (1799 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w45_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1799 / 10 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1799 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w23_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1839 / 20 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1839 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w23_8 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1839 / 10 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1839 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_6_r1_w47_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1879 / 20 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 6) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1879 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_6_c1 (by decide +kernel) u hu0 hu hW

theorem directW_6_r0_w47_16 :
    ∀ (u : Fin 6 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1879 / 10 : ℚ) : ℝ) * (∏ i : Fin 6, u i) ^ ((2 : ℝ) / 6) ≤
        totalW u * ∏ i : Fin 6, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_6_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 6) (by omega) ((1879 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w5_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((799 / 10 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (799 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w5_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((799 / 5 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((799 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w21_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((839 / 10 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (839 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w21_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((839 / 5 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w21_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((839 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w11_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8789 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (8789 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w11_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8789 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((8789 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w23_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9189 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (9189 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w23_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9189 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w23_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((9189 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w3_2 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (9589 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w3_2 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((9589 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w25_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2497 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (2497 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w25_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4994 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w25_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((2497 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w13_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2597 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2597 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w13_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5194 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((2597 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w27_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10787 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (10787 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w27_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10787 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((10787 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w7_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11187 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (11187 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w7_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11187 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((11187 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w29_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5793 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (5793 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w29_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5793 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((5793 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w15_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5993 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (5993 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w15_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5993 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((5993 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w31_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2477 / 20 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (2477 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w31_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2477 / 10 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((2477 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w2_1 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((2557 / 20 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (2557 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w2_1 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((2557 / 10 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((2557 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w33_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3296 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (3296 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w33_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6592 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((3296 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w17_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3396 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (3396 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w17_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6792 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((3396 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w35_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3496 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (3496 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w35_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6992 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((3496 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w9_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14383 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (14383 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w9_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14383 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((14383 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w37_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14783 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (14783 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w37_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14783 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((14783 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w19_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7591 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (7591 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w19_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7591 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((7591 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w39_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7791 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (7791 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w39_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7791 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((7791 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w5_2 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15981 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (15981 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w5_2 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15981 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((15981 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w41_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16381 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (16381 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w41_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16381 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((16381 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w21_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((839 / 5 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (839 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w21_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1678 / 5 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((839 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w43_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((859 / 5 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (859 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w43_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1718 / 5 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((859 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w11_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17579 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (17579 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w11_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17579 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((17579 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w45_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17979 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (17979 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w45_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17979 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((17979 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w23_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18379 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (18379 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w23_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18379 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((18379 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w47_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9389 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (9389 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w47_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9389 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((9389 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w3_1 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9589 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w3_1 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((9589 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w49_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19577 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (19577 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w49_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19577 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w49_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((19577 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w25_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19977 / 100 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (19977 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w25_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19977 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w25_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((19977 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w51_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5094 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (5094 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w51_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10188 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w51_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((5094 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w13_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5194 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5194 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w13_4 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10388 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((5194 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w53_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((847 / 4 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (847 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w53_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((847 / 2 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w53_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((847 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w27_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((863 / 4 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (863 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w27_8 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((863 / 2 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w27_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((863 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_7_r1_w55_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10987 / 50 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 7) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (10987 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_7_c1 (by decide +kernel) u hu0 hu hW

theorem directW_7_r0_w55_16 :
    ∀ (u : Fin 7 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10987 / 25 : ℚ) : ℝ) * (∏ i : Fin 7, u i) ^ ((2 : ℝ) / 7) ≤
        totalW u * ∏ i : Fin 7, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_7_r1_w55_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 7) (by omega) ((10987 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w1_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((2557 / 20 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (2557 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w1_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((2557 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((2557 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w17_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3396 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (3396 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w17_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6792 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w17_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((3396 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w9_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14383 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (14383 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w9_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14383 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((14383 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w19_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7591 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (7591 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w19_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7591 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w19_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((7591 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w5_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7991 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (7991 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w5_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7991 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((7991 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w21_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16781 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (16781 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w21_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16781 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w21_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((16781 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w11_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((879 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (879 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w11_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1758 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((879 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w23_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18379 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (18379 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w23_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18379 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w23_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((18379 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w3_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (9589 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w3_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((9589 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w25_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19977 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (19977 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w25_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19977 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w25_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((19977 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w13_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5194 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (5194 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w13_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10388 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((5194 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w27_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((863 / 4 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (863 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w27_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((863 / 2 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((863 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w7_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11187 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (11187 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w7_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11187 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((11187 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w29_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11587 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (11587 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w29_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11587 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((11587 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w15_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23973 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (23973 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w15_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23973 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((23973 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w31_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6193 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (6193 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w31_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12386 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((6193 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w2_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((25571 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (25571 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w2_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((25571 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((25571 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w33_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2637 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (2637 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w33_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2637 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((2637 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w17_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27169 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (27169 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w17_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27169 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((27169 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w35_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6992 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (6992 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w35_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13984 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((6992 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w9_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28767 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (28767 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w9_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28767 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((28767 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w37_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14783 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (14783 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w37_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14783 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((14783 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w19_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6073 / 20 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6073 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w19_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6073 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((6073 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w39_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6233 / 20 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (6233 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w39_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6233 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((6233 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w5_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7991 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7991 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w5_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15982 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((7991 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w41_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32763 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (32763 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w41_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32763 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((32763 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w21_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16781 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (16781 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w21_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16781 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((16781 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w43_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34361 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (34361 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w43_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34361 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((34361 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w11_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1758 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1758 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w11_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3516 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((1758 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w45_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35959 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (35959 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w45_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35959 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((35959 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w23_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18379 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (18379 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w23_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18379 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((18379 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w47_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37557 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (37557 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w47_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37557 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((37557 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w3_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((38357 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (38357 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w3_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((38357 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((38357 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w49_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9789 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (9789 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w49_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19578 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w49_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((9789 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w25_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7991 / 20 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (7991 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w25_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7991 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w25_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((7991 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w51_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20377 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (20377 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w51_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20377 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w51_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((20377 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w13_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41553 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (41553 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w13_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41553 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((41553 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w53_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10588 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (10588 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w53_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21176 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w53_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((10588 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w27_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43151 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (43151 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w27_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43151 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w27_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((43151 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w55_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((879 / 2 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (879 / 2 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w55_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((879 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w55_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((879 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w7_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((44749 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (44749 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w7_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((44749 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((44749 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w57_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11387 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (11387 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w57_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22774 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w57_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((11387 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w29_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11587 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (11587 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w29_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23174 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w29_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((11587 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w59_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47147 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (47147 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w59_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47147 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w59_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((47147 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w15_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23973 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (23973 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w15_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23973 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((23973 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w61_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9749 / 20 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (9749 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w61_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9749 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w61_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((9749 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w31_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12386 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (12386 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w31_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24772 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w31_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((12386 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w63_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50343 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (50343 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w63_16 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50343 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w63_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((50343 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w7_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4374 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (4374 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w7_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8748 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4374 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w1_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((4999 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (4999 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w1_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((9998 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4999 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w17_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4249 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (4249 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w17_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4249 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w17_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4249 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w9_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4499 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (4499 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w9_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4499 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4499 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w19_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4749 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (4749 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w19_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4749 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w19_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4749 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w5_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4999 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (4999 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w5_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4999 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4999 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w21_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6561 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (6561 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w21_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13122 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w21_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((6561 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w11_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13747 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (13747 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w11_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13747 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((13747 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w23_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7186 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (7186 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w23_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14372 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w23_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((7186 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w3_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14997 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (14997 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w3_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14997 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((14997 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w25_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31243 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (31243 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w25_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31243 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w25_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((31243 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w13_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32493 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (32493 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w13_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32493 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((32493 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w27_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33743 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (33743 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w27_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33743 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((33743 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w7_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34993 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (34993 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w7_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34993 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((34993 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w29_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18121 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (18121 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w29_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18121 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((18121 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w15_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9373 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (9373 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w15_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18746 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((9373 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w31_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19371 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (19371 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w31_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19371 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((19371 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w2_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((9998 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (9998 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w2_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((19996 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((9998 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w33_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41241 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (41241 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w33_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41241 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((41241 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w17_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((42491 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (42491 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w17_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((42491 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((42491 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w35_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43741 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (43741 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w35_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43741 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((43741 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w9_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((44991 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (44991 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w9_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((44991 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((44991 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w37_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2312 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (2312 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w37_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4624 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((2312 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w19_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4749 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (4749 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w19_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4749 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4749 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w39_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2437 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (2437 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w39_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4874 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((2437 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w5_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4999 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4999 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w5_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4999 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4999 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w41_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51239 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (51239 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w41_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51239 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((51239 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w21_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52489 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (52489 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w21_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52489 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((52489 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w43_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53739 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (53739 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w43_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53739 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((53739 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w11_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((55027 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (55027 / 100 : ℚ))
    (R_lo_num := 2739) (R_lo_den := 2000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w11_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((55027 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((55027 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w45_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56771 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (56771 / 100 : ℚ))
    (R_lo_num := 2763) (R_lo_den := 2000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w45_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56771 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((56771 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w23_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((58541 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (58541 / 100 : ℚ))
    (R_lo_num := 871) (R_lo_den := 625)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w23_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((58541 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((58541 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w47_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((60337 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (60337 / 100 : ℚ))
    (R_lo_num := 7029) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w47_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((60337 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((60337 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w3_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15541 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15541 / 25 : ℚ))
    (R_lo_num := 7091) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w3_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((31082 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((15541 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w49_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32007 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (32007 / 50 : ℚ))
    (R_lo_num := 7153) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w49_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32007 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w49_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((32007 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w25_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16474 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (16474 / 25 : ℚ))
    (R_lo_num := 902) (R_lo_den := 625)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w25_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32948 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w25_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((16474 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w51_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((67801 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (67801 / 100 : ℚ))
    (R_lo_num := 7279) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w51_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((67801 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w51_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((67801 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w13_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34869 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (34869 / 50 : ℚ))
    (R_lo_num := 7343) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w13_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34869 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((34869 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w53_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((71703 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (71703 / 100 : ℚ))
    (R_lo_num := 2963) (R_lo_den := 2000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w53_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((71703 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w53_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((71703 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w27_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((73697 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (73697 / 100 : ℚ))
    (R_lo_num := 2989) (R_lo_den := 2000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w27_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((73697 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w27_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((73697 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w55_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3786 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (3786 / 5 : ℚ))
    (R_lo_num := 3769) (R_lo_den := 2500)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w55_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7572 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w55_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((3786 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w7_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19443 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (19443 / 25 : ℚ))
    (R_lo_num := 1901) (R_lo_den := 1250)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w7_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((38886 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((19443 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w57_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39929 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (39929 / 50 : ℚ))
    (R_lo_num := 7671) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w57_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39929 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w57_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((39929 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w29_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((81969 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (81969 / 100 : ℚ))
    (R_lo_num := 3869) (R_lo_den := 2500)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w29_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((81969 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w29_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((81969 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w59_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16823 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (16823 / 20 : ℚ))
    (R_lo_num := 3903) (R_lo_den := 2500)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w59_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16823 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w59_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((16823 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w15_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((86291 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (86291 / 100 : ℚ))
    (R_lo_num := 15749) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w15_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((86291 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((86291 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w61_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44249 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (44249 / 50 : ℚ))
    (R_lo_num := 15887) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w61_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44249 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w61_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((44249 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w31_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45371 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (45371 / 50 : ℚ))
    (R_lo_num := 16027) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w31_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45371 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w31_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((45371 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w63_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((93011 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (93011 / 100 : ℚ))
    (R_lo_num := 16167) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w63_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((93011 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w63_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((93011 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w4_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((95317 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (95317 / 100 : ℚ))
    (R_lo_num := 16309) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w4_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((95317 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((95317 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w65_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19531 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (19531 / 20 : ℚ))
    (R_lo_num := 4113) (R_lo_den := 2500)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w65_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19531 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w65_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((19531 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w33_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10003 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (10003 / 10 : ℚ))
    (R_lo_num := 16597) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w33_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10003 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w33_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((10003 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w67_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10243 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (10243 / 10 : ℚ))
    (R_lo_num := 8371) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w67_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10243 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w67_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((10243 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w17_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4195 / 4 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (4195 / 4 : ℚ))
    (R_lo_num := 16889) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w17_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4195 / 2 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w17_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4195 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w69_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2147 / 2 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (2147 / 2 : ℚ))
    (R_lo_num := 17037) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w69_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2147 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w69_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((2147 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w35_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21973 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (21973 / 20 : ℚ))
    (R_lo_num := 17187) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w35_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21973 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w35_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((21973 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w71_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22481 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (22481 / 20 : ℚ))
    (R_lo_num := 17337) (R_lo_den := 10000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w71_16 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22481 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w71_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((22481 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w7_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24383 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (24383 / 100 : ℚ))
    (R_lo_num := 5269) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w7_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24383 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((24383 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w1_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((7089 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (7089 / 25 : ℚ))
    (R_lo_num := 10723) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w1_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((14178 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((7089 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w17_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7598 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 16 : ℚ)) (H_val := (7598 / 25 : ℚ))
    (R_lo_num := 10817) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w17_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15196 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w17_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((7598 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w9_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32463 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (32463 / 100 : ℚ))
    (R_lo_num := 682) (R_lo_den := 625)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w9_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32463 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((32463 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w19_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8642 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 16 : ℚ)) (H_val := (8642 / 25 : ℚ))
    (R_lo_num := 688) (R_lo_den := 625)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w19_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17284 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w19_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((8642 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w5_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9177 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (9177 / 25 : ℚ))
    (R_lo_num := 2221) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w5_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18354 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((9177 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w21_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1944 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 16 : ℚ)) (H_val := (1944 / 5 : ℚ))
    (R_lo_num := 5601) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w21_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3888 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w21_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((1944 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w11_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10272 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (10272 / 25 : ℚ))
    (R_lo_num := 113) (R_lo_den := 100)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w11_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20544 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((10272 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w23_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10833 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 16 : ℚ)) (H_val := (10833 / 25 : ℚ))
    (R_lo_num := 11399) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w23_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21666 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w23_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((10833 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w3_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11404 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (11404 / 25 : ℚ))
    (R_lo_num := 23) (R_lo_den := 20)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w3_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22808 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((11404 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w25_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4793 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (4793 / 10 : ℚ))
    (R_lo_num := 29) (R_lo_den := 25)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w25_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4793 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w25_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((4793 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w13_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25143 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (25143 / 50 : ℚ))
    (R_lo_num := 5851) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w13_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25143 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((25143 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w27_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2634 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (2634 / 5 : ℚ))
    (R_lo_num := 2361) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w27_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5268 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w27_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((2634 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w7_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((55107 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (55107 / 100 : ℚ))
    (R_lo_num := 2977) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w7_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((55107 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((55107 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w29_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57579 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (57579 / 100 : ℚ))
    (R_lo_num := 12013) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w29_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57579 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w29_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((57579 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w15_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12017 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (12017 / 20 : ℚ))
    (R_lo_num := 6059) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w15_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12017 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((12017 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w31_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15659 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (15659 / 25 : ℚ))
    (R_lo_num := 489) (R_lo_den := 400)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w31_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31318 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w31_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((15659 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w2_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((32611 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (32611 / 50 : ℚ))
    (R_lo_num := 3083) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w2_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((32611 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((32611 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w33_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1357 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (1357 / 2 : ℚ))
    (R_lo_num := 311) (R_lo_den := 250)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w33_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1357 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w33_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((1357 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w17_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35259 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (35259 / 50 : ℚ))
    (R_lo_num := 12549) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w17_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35259 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((35259 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w35_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((73229 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (73229 / 100 : ℚ))
    (R_lo_num := 12659) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w35_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((73229 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w35_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((73229 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w9_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((75981 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (75981 / 100 : ℚ))
    (R_lo_num := 1277) (R_lo_den := 1000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w9_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((75981 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((75981 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w37_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((78777 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (78777 / 100 : ℚ))
    (R_lo_num := 6441) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w37_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((78777 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w37_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((78777 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w19_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20404 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (20404 / 25 : ℚ))
    (R_lo_num := 2599) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w19_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40808 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((20404 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w39_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42249 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (42249 / 50 : ℚ))
    (R_lo_num := 13109) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w39_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42249 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w39_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((42249 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w5_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3497 / 4 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3497 / 4 : ℚ))
    (R_lo_num := 1653) (R_lo_den := 1250)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w5_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3497 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((3497 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w41_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22601 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (22601 / 25 : ℚ))
    (R_lo_num := 13341) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w41_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45202 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w41_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((22601 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w21_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((93421 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (93421 / 100 : ℚ))
    (R_lo_num := 6729) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w21_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((93421 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((93421 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w43_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24121 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (24121 / 25 : ℚ))
    (R_lo_num := 1697) (R_lo_den := 1250)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w43_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48242 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w43_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((24121 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w11_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((99593 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (99593 / 100 : ℚ))
    (R_lo_num := 2739) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w11_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((99593 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((99593 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w45_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20549 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (20549 / 20 : ℚ))
    (R_lo_num := 2763) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w45_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20549 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w45_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((20549 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w23_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2119 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2119 / 2 : ℚ))
    (R_lo_num := 871) (R_lo_den := 625)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w23_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2119 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((2119 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w47_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1092 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1092 : ℚ))
    (R_lo_num := 7029) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w47_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2184 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w47_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((1092 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w3_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11251 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11251 / 10 : ℚ))
    (R_lo_num := 7091) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w3_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11251 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((11251 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w49_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23171 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (23171 / 20 : ℚ))
    (R_lo_num := 7153) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w49_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23171 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w49_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((23171 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w25_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23853 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (23853 / 20 : ℚ))
    (R_lo_num := 902) (R_lo_den := 625)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w25_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23853 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w25_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((23853 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w51_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12271 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (12271 / 10 : ℚ))
    (R_lo_num := 7279) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w51_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12271 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w51_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((12271 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w13_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25243 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (25243 / 20 : ℚ))
    (R_lo_num := 7343) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w13_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25243 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((25243 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w53_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5191 / 4 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (5191 / 4 : ℚ))
    (R_lo_num := 2963) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w53_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5191 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w53_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((5191 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w27_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6669 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (6669 / 5 : ℚ))
    (R_lo_num := 2989) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w27_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13338 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w27_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((6669 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w55_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27409 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (27409 / 20 : ℚ))
    (R_lo_num := 3769) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w55_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27409 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w55_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((27409 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w7_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28151 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (28151 / 20 : ℚ))
    (R_lo_num := 1901) (R_lo_den := 1250)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w7_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28151 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((28151 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w57_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28907 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (28907 / 20 : ℚ))
    (R_lo_num := 7671) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w57_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28907 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w57_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((28907 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w29_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29671 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (29671 / 20 : ℚ))
    (R_lo_num := 3869) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w29_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29671 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w29_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((29671 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w59_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30447 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (30447 / 20 : ℚ))
    (R_lo_num := 3903) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w59_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30447 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w59_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((30447 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w15_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6247 / 4 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6247 / 4 : ℚ))
    (R_lo_num := 15749) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w15_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6247 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((6247 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w61_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16017 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (16017 / 10 : ℚ))
    (R_lo_num := 15887) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w61_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16017 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w61_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((16017 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w31_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16423 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (16423 / 10 : ℚ))
    (R_lo_num := 16027) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w31_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16423 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w31_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((16423 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w63_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33667 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (33667 / 20 : ℚ))
    (R_lo_num := 16167) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w63_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33667 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w63_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((33667 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w4_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((17251 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (17251 / 10 : ℚ))
    (R_lo_num := 16309) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w4_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((17251 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((17251 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w65_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35349 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (35349 / 20 : ℚ))
    (R_lo_num := 4113) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w65_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35349 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w65_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((35349 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w33_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((36209 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (36209 / 20 : ℚ))
    (R_lo_num := 16597) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w33_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((36209 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w33_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((36209 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w67_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37079 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (37079 / 20 : ℚ))
    (R_lo_num := 8371) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w67_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37079 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w67_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((37079 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w17_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18981 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (18981 / 10 : ℚ))
    (R_lo_num := 16889) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w17_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18981 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w17_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((18981 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w69_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19429 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (19429 / 10 : ℚ))
    (R_lo_num := 17037) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w69_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19429 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w69_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((19429 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w35_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39769 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (39769 / 20 : ℚ))
    (R_lo_num := 17187) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w35_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39769 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w35_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((39769 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w71_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40689 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (40689 / 20 : ℚ))
    (R_lo_num := 17337) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w71_16 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40689 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w71_16 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((40689 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w9_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20813 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (20813 / 10 : ℚ))
    (R_lo_num := 1749) (R_lo_den := 1000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w9_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20813 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w9_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((20813 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_low1 : List SchurWEntry := [
    ⟨6, 0, (13 / 8 : ℚ), (5197 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (27 / 16 : ℚ), (5397 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (7 / 4 : ℚ), (5597 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (29 / 16 : ℚ), (5797 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (15 / 8 : ℚ), (5997 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (31 / 16 : ℚ), (6197 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (2 : ℚ), (6397 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (33 / 16 : ℚ), (6597 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (17 / 8 : ℚ), (3398 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (35 / 16 : ℚ), (3498 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (9 / 4 : ℚ), (3598 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (37 / 16 : ℚ), (3698 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (19 / 8 : ℚ), (3798 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (39 / 16 : ℚ), (3898 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (5 / 2 : ℚ), (3998 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (41 / 16 : ℚ), (4098 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (21 / 8 : ℚ), (4198 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (43 / 16 : ℚ), (4298 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (11 / 4 : ℚ), (4398 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (45 / 16 : ℚ), (1799 / 10 : ℚ), .directW⟩,
    ⟨6, 0, (23 / 8 : ℚ), (1839 / 10 : ℚ), .directW⟩,
    ⟨6, 0, (47 / 16 : ℚ), (1879 / 10 : ℚ), .directW⟩,
    ⟨7, 0, (5 / 4 : ℚ), (799 / 5 : ℚ), .directW⟩,
    ⟨7, 0, (21 / 16 : ℚ), (839 / 5 : ℚ), .directW⟩,
    ⟨7, 0, (11 / 8 : ℚ), (8789 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (23 / 16 : ℚ), (9189 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (3 / 2 : ℚ), (9589 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (25 / 16 : ℚ), (4994 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (13 / 8 : ℚ), (5194 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (27 / 16 : ℚ), (10787 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (7 / 4 : ℚ), (11187 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (29 / 16 : ℚ), (5793 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (15 / 8 : ℚ), (5993 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (31 / 16 : ℚ), (2477 / 10 : ℚ), .directW⟩,
    ⟨7, 0, (2 : ℚ), (2557 / 10 : ℚ), .directW⟩,
    ⟨7, 0, (33 / 16 : ℚ), (6592 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (17 / 8 : ℚ), (6792 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (35 / 16 : ℚ), (6992 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (9 / 4 : ℚ), (14383 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (37 / 16 : ℚ), (14783 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (19 / 8 : ℚ), (7591 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (39 / 16 : ℚ), (7791 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (5 / 2 : ℚ), (15981 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (41 / 16 : ℚ), (16381 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (21 / 8 : ℚ), (1678 / 5 : ℚ), .directW⟩,
    ⟨7, 0, (43 / 16 : ℚ), (1718 / 5 : ℚ), .directW⟩,
    ⟨7, 0, (11 / 4 : ℚ), (17579 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (45 / 16 : ℚ), (17979 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (23 / 8 : ℚ), (18379 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (47 / 16 : ℚ), (9389 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (3 : ℚ), (9589 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (49 / 16 : ℚ), (19577 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (25 / 8 : ℚ), (19977 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (51 / 16 : ℚ), (10188 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (13 / 4 : ℚ), (10388 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (53 / 16 : ℚ), (847 / 2 : ℚ), .directW⟩,
    ⟨7, 0, (27 / 8 : ℚ), (863 / 2 : ℚ), .directW⟩,
    ⟨7, 0, (55 / 16 : ℚ), (10987 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (1 : ℚ), (2557 / 10 : ℚ), .directW⟩,
    ⟨8, 0, (17 / 16 : ℚ), (6792 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (9 / 8 : ℚ), (14383 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (19 / 16 : ℚ), (7591 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (5 / 4 : ℚ), (7991 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (21 / 16 : ℚ), (16781 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (11 / 8 : ℚ), (1758 / 5 : ℚ), .directW⟩,
    ⟨8, 0, (23 / 16 : ℚ), (18379 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (3 / 2 : ℚ), (9589 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (25 / 16 : ℚ), (19977 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (13 / 8 : ℚ), (10388 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (27 / 16 : ℚ), (863 / 2 : ℚ), .directW⟩,
    ⟨8, 0, (7 / 4 : ℚ), (11187 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (29 / 16 : ℚ), (11587 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (15 / 8 : ℚ), (23973 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (31 / 16 : ℚ), (12386 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (2 : ℚ), (25571 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (33 / 16 : ℚ), (2637 / 5 : ℚ), .directW⟩,
    ⟨8, 0, (17 / 8 : ℚ), (27169 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (35 / 16 : ℚ), (13984 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (9 / 4 : ℚ), (28767 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (37 / 16 : ℚ), (14783 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (19 / 8 : ℚ), (6073 / 10 : ℚ), .directW⟩,
    ⟨8, 0, (39 / 16 : ℚ), (6233 / 10 : ℚ), .directW⟩,
    ⟨8, 0, (5 / 2 : ℚ), (15982 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (41 / 16 : ℚ), (32763 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (21 / 8 : ℚ), (16781 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (43 / 16 : ℚ), (34361 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (11 / 4 : ℚ), (3516 / 5 : ℚ), .directW⟩,
    ⟨8, 0, (45 / 16 : ℚ), (35959 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (23 / 8 : ℚ), (18379 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (47 / 16 : ℚ), (37557 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (3 : ℚ), (38357 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (49 / 16 : ℚ), (19578 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (25 / 8 : ℚ), (7991 / 10 : ℚ), .directW⟩,
    ⟨8, 0, (51 / 16 : ℚ), (20377 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (13 / 4 : ℚ), (41553 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (53 / 16 : ℚ), (21176 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (27 / 8 : ℚ), (43151 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (55 / 16 : ℚ), (879 : ℚ), .directW⟩,
    ⟨8, 0, (7 / 2 : ℚ), (44749 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (57 / 16 : ℚ), (22774 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (29 / 8 : ℚ), (23174 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (59 / 16 : ℚ), (47147 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (15 / 4 : ℚ), (23973 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (61 / 16 : ℚ), (9749 / 10 : ℚ), .directW⟩,
    ⟨8, 0, (31 / 8 : ℚ), (24772 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (63 / 16 : ℚ), (50343 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (7 / 8 : ℚ), (8748 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (1 : ℚ), (9998 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (17 / 16 : ℚ), (4249 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (9 / 8 : ℚ), (4499 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (19 / 16 : ℚ), (4749 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (5 / 4 : ℚ), (4999 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (21 / 16 : ℚ), (13122 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (11 / 8 : ℚ), (13747 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (23 / 16 : ℚ), (14372 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (3 / 2 : ℚ), (14997 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (25 / 16 : ℚ), (31243 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (13 / 8 : ℚ), (32493 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (27 / 16 : ℚ), (33743 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (7 / 4 : ℚ), (34993 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (29 / 16 : ℚ), (18121 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (15 / 8 : ℚ), (18746 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (31 / 16 : ℚ), (19371 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (2 : ℚ), (19996 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (33 / 16 : ℚ), (41241 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (17 / 8 : ℚ), (42491 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (35 / 16 : ℚ), (43741 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (9 / 4 : ℚ), (44991 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (37 / 16 : ℚ), (4624 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (19 / 8 : ℚ), (4749 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (39 / 16 : ℚ), (4874 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (5 / 2 : ℚ), (4999 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (41 / 16 : ℚ), (51239 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (21 / 8 : ℚ), (52489 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (43 / 16 : ℚ), (53739 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (11 / 4 : ℚ), (55027 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (45 / 16 : ℚ), (56771 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (23 / 8 : ℚ), (58541 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (47 / 16 : ℚ), (60337 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (3 : ℚ), (31082 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (49 / 16 : ℚ), (32007 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (25 / 8 : ℚ), (32948 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (51 / 16 : ℚ), (67801 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (13 / 4 : ℚ), (34869 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (53 / 16 : ℚ), (71703 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (27 / 8 : ℚ), (73697 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (55 / 16 : ℚ), (7572 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (7 / 2 : ℚ), (38886 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (57 / 16 : ℚ), (39929 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (29 / 8 : ℚ), (81969 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (59 / 16 : ℚ), (16823 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (15 / 4 : ℚ), (86291 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (61 / 16 : ℚ), (44249 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (31 / 8 : ℚ), (45371 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (63 / 16 : ℚ), (93011 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (4 : ℚ), (95317 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (65 / 16 : ℚ), (19531 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (33 / 8 : ℚ), (10003 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (67 / 16 : ℚ), (10243 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (17 / 4 : ℚ), (4195 / 2 : ℚ), .directW⟩,
    ⟨9, 0, (69 / 16 : ℚ), (2147 : ℚ), .directW⟩,
    ⟨9, 0, (35 / 8 : ℚ), (21973 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (71 / 16 : ℚ), (22481 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (7 / 8 : ℚ), (24383 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (1 : ℚ), (14178 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (17 / 16 : ℚ), (15196 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (9 / 8 : ℚ), (32463 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (19 / 16 : ℚ), (17284 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (5 / 4 : ℚ), (18354 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (21 / 16 : ℚ), (3888 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (11 / 8 : ℚ), (20544 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (23 / 16 : ℚ), (21666 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (3 / 2 : ℚ), (22808 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (25 / 16 : ℚ), (4793 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (13 / 8 : ℚ), (25143 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (27 / 16 : ℚ), (5268 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (7 / 4 : ℚ), (55107 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (29 / 16 : ℚ), (57579 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (15 / 8 : ℚ), (12017 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (31 / 16 : ℚ), (31318 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (2 : ℚ), (32611 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (33 / 16 : ℚ), (1357 : ℚ), .directW⟩,
    ⟨10, 0, (17 / 8 : ℚ), (35259 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (35 / 16 : ℚ), (73229 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (9 / 4 : ℚ), (75981 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (37 / 16 : ℚ), (78777 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (19 / 8 : ℚ), (40808 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (39 / 16 : ℚ), (42249 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (5 / 2 : ℚ), (3497 / 2 : ℚ), .directW⟩,
    ⟨10, 0, (41 / 16 : ℚ), (45202 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (21 / 8 : ℚ), (93421 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (43 / 16 : ℚ), (48242 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (11 / 4 : ℚ), (99593 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (45 / 16 : ℚ), (20549 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (23 / 8 : ℚ), (2119 : ℚ), .directW⟩,
    ⟨10, 0, (47 / 16 : ℚ), (2184 : ℚ), .directW⟩,
    ⟨10, 0, (3 : ℚ), (11251 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (49 / 16 : ℚ), (23171 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (25 / 8 : ℚ), (23853 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (51 / 16 : ℚ), (12271 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (13 / 4 : ℚ), (25243 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (53 / 16 : ℚ), (5191 / 2 : ℚ), .directW⟩,
    ⟨10, 0, (27 / 8 : ℚ), (13338 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (55 / 16 : ℚ), (27409 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (7 / 2 : ℚ), (28151 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (57 / 16 : ℚ), (28907 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (29 / 8 : ℚ), (29671 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (59 / 16 : ℚ), (30447 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (15 / 4 : ℚ), (6247 / 2 : ℚ), .directW⟩,
    ⟨10, 0, (61 / 16 : ℚ), (16017 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (31 / 8 : ℚ), (16423 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (63 / 16 : ℚ), (33667 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (4 : ℚ), (17251 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (65 / 16 : ℚ), (35349 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (33 / 8 : ℚ), (36209 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (67 / 16 : ℚ), (37079 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (17 / 4 : ℚ), (18981 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (69 / 16 : ℚ), (19429 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (35 / 8 : ℚ), (39769 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (71 / 16 : ℚ), (40689 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (9 / 2 : ℚ), (20813 / 5 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
