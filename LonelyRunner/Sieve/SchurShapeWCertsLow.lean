module

public import LonelyRunner.Sieve.SchurShapeW

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 6..16)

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
    ⟨405, 4096, 1, 2, 1, 1⟩,
    ⟨255, 2048, 1, 2, 1, 1⟩,
    ⟨593, 4096, 1, 2, 1, 1⟩,
    ⟨83, 512, 1, 2, 1, 1⟩,
    ⟨727, 4096, 1, 2, 1, 1⟩,
    ⟨393, 2048, 1, 2, 1, 1⟩,
    ⟨843, 4096, 1, 2, 1, 1⟩,
    ⟨901, 4096, 1, 2, 1, 1⟩,
    ⟨15, 64, 1, 2, 1, 1⟩,
    ⟨1, 4, 1, 2, 1, 1⟩,
    ⟨547, 2048, 1, 2, 1, 1⟩,
    ⟨1173, 4096, 1, 2, 1, 1⟩,
    ⟨1265, 4096, 1, 2, 1, 1⟩,
    ⟨43, 128, 1, 2, 1, 1⟩,
    ⟨1513, 4096, 1, 2, 1, 1⟩,
    ⟨211, 512, 1, 2, 1, 1⟩,
    ⟨15, 32, 1, 2, 1, 1⟩,
    ⟨1115, 2048, 1, 2, 1, 1⟩,
    ⟨2645, 4096, 1, 2, 1, 1⟩,
    ⟨3163, 4096, 1, 2, 1, 1⟩,
    ⟨1845, 2048, 1, 2, 1, 1⟩,
    ⟨4019, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_8_c1 : checkBotGridOk 8 1 1 49981 25000 botGrid_8_c1 = true := by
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
    ⟨27, 512, 1, 2, 1, 1⟩,
    ⟨21, 256, 1, 2, 1, 1⟩,
    ⟨417, 4096, 1, 2, 1, 1⟩,
    ⟨479, 4096, 1, 2, 1, 1⟩,
    ⟨265, 2048, 1, 2, 1, 1⟩,
    ⟨287, 2048, 1, 2, 1, 1⟩,
    ⟨613, 4096, 1, 2, 1, 1⟩,
    ⟨325, 2048, 1, 2, 1, 1⟩,
    ⟨343, 2048, 1, 2, 1, 1⟩,
    ⟨721, 4096, 1, 2, 1, 1⟩,
    ⟨757, 4096, 1, 2, 1, 1⟩,
    ⟨795, 4096, 1, 2, 1, 1⟩,
    ⟨837, 4096, 1, 2, 1, 1⟩,
    ⟨441, 2048, 1, 2, 1, 1⟩,
    ⟨935, 4096, 1, 2, 1, 1⟩,
    ⟨997, 4096, 1, 2, 1, 1⟩,
    ⟨537, 2048, 1, 2, 1, 1⟩,
    ⟨293, 1024, 1, 2, 1, 1⟩,
    ⟨651, 2048, 1, 2, 1, 1⟩,
    ⟨1487, 4096, 1, 2, 1, 1⟩,
    ⟨441, 1024, 1, 2, 1, 1⟩,
    ⟨2209, 4096, 1, 2, 1, 1⟩,
    ⟨2955, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_9_c1 : checkBotGridOk 9 1 1 96099 50000 botGrid_9_c1 = true := by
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
    ⟨189, 4096, 1, 2, 1, 1⟩,
    ⟨291, 4096, 1, 2, 1, 1⟩,
    ⟨359, 4096, 1, 2, 1, 1⟩,
    ⟨205, 2048, 1, 2, 1, 1⟩,
    ⟨451, 4096, 1, 2, 1, 1⟩,
    ⟨243, 2048, 1, 2, 1, 1⟩,
    ⟨517, 4096, 1, 2, 1, 1⟩,
    ⟨273, 2048, 1, 2, 1, 1⟩,
    ⟨573, 4096, 1, 2, 1, 1⟩,
    ⟨601, 4096, 1, 2, 1, 1⟩,
    ⟨157, 1024, 1, 2, 1, 1⟩,
    ⟨657, 4096, 1, 2, 1, 1⟩,
    ⟨43, 256, 1, 2, 1, 1⟩,
    ⟨723, 4096, 1, 2, 1, 1⟩,
    ⟨381, 2048, 1, 2, 1, 1⟩,
    ⟨101, 512, 1, 2, 1, 1⟩,
    ⟨865, 4096, 1, 2, 1, 1⟩,
    ⟨937, 4096, 1, 2, 1, 1⟩,
    ⟨1035, 4096, 1, 2, 1, 1⟩,
    ⟨1175, 4096, 1, 2, 1, 1⟩,
    ⟨697, 2048, 1, 2, 1, 1⟩,
    ⟨1771, 4096, 1, 2, 1, 1⟩,
    ⟨2511, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_10_c1 : checkBotGridOk 10 1 1 92493 50000 botGrid_10_c1 = true := by
  decide +kernel

def botGrid_10_copt : List GridPt := [
    ⟨193, 4096, 9, 4000, 3126, 3125⟩,
    ⟨299, 4096, 19, 4000, 25017, 25000⟩,
    ⟨371, 4096, 7, 1000, 50049, 50000⟩,
    ⟨213, 2048, 37, 4000, 10013, 10000⟩,
    ⟨59, 512, 11, 1000, 50077, 50000⟩,
    ⟨511, 4096, 51, 4000, 5009, 5000⟩,
    ⟨547, 4096, 29, 2000, 25051, 25000⟩,
    ⟨291, 2048, 2, 125, 3132, 3125⟩,
    ⟨615, 4096, 71, 4000, 401, 400⟩,
    ⟨649, 4096, 39, 2000, 50137, 50000⟩,
    ⟨685, 4096, 43, 2000, 50151, 50000⟩,
    ⟨723, 4096, 19, 800, 50167, 50000⟩,
    ⟨383, 2048, 21, 800, 6273, 6250⟩,
    ⟨815, 4096, 117, 4000, 10041, 10000⟩,
    ⟨873, 4096, 33, 1000, 6279, 6250⟩,
    ⟨59, 256, 151, 4000, 10053, 10000⟩,
    ⟨259, 1024, 89, 2000, 6289, 6250⟩,
    ⟨1159, 4096, 27, 500, 50379, 50000⟩,
    ⟨667, 2048, 11, 160, 50483, 50000⟩,
    ⟨797, 2048, 373, 4000, 3166, 3125⟩,
    ⟨2001, 4096, 11, 80, 50971, 50000⟩,
    ⟨2629, 4096, 881, 4000, 12891, 12500⟩,
    ⟨863, 1024, 1439, 4000, 52579, 50000⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_10_copt : checkBotGridOk 10 23 20 92073 50000 botGrid_10_copt = true := by
  decide +kernel

def botGrid_11_c1 : List GridPt := [
    ⟨21, 512, 1, 2, 1, 1⟩,
    ⟨257, 4096, 1, 2, 1, 1⟩,
    ⟨315, 4096, 1, 2, 1, 1⟩,
    ⟨359, 4096, 1, 2, 1, 1⟩,
    ⟨393, 4096, 1, 2, 1, 1⟩,
    ⟨423, 4096, 1, 2, 1, 1⟩,
    ⟨449, 4096, 1, 2, 1, 1⟩,
    ⟨473, 4096, 1, 2, 1, 1⟩,
    ⟨495, 4096, 1, 2, 1, 1⟩,
    ⟨259, 2048, 1, 2, 1, 1⟩,
    ⟨135, 1024, 1, 2, 1, 1⟩,
    ⟨141, 1024, 1, 2, 1, 1⟩,
    ⟨589, 4096, 1, 2, 1, 1⟩,
    ⟨617, 4096, 1, 2, 1, 1⟩,
    ⟨81, 512, 1, 2, 1, 1⟩,
    ⟨343, 2048, 1, 2, 1, 1⟩,
    ⟨731, 4096, 1, 2, 1, 1⟩,
    ⟨395, 2048, 1, 2, 1, 1⟩,
    ⟨869, 4096, 1, 2, 1, 1⟩,
    ⟨123, 512, 1, 2, 1, 1⟩,
    ⟨1167, 4096, 1, 2, 1, 1⟩,
    ⟨749, 2048, 1, 2, 1, 1⟩,
    ⟨69, 128, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_11_c1 : checkBotGridOk 11 1 1 89351 50000 botGrid_11_c1 = true := by
  decide +kernel

def botGrid_11_copt : List GridPt := [
    ⟨173, 4096, 7, 4000, 2501, 2500⟩,
    ⟨267, 4096, 1, 250, 10009, 10000⟩,
    ⟨165, 2048, 23, 4000, 10013, 10000⟩,
    ⟨379, 4096, 3, 400, 12521, 12500⟩,
    ⟨209, 2048, 7, 800, 25049, 25000⟩,
    ⟨453, 4096, 41, 4000, 10023, 10000⟩,
    ⟨485, 4096, 23, 2000, 50129, 50000⟩,
    ⟨515, 4096, 13, 1000, 25073, 25000⟩,
    ⟨545, 4096, 57, 4000, 627, 625⟩,
    ⟨9, 64, 63, 4000, 50177, 50000⟩,
    ⟨19, 128, 7, 400, 12549, 12500⟩,
    ⟨643, 4096, 77, 4000, 6277, 6250⟩,
    ⟨341, 2048, 17, 800, 25119, 25000⟩,
    ⟨91, 512, 3, 125, 50269, 50000⟩,
    ⟨49, 256, 109, 4000, 10061, 10000⟩,
    ⟨427, 2048, 127, 4000, 12589, 12500⟩,
    ⟨947, 4096, 19, 500, 25213, 25000⟩,
    ⟨1077, 4096, 19, 400, 50533, 50000⟩,
    ⟨1269, 4096, 63, 1000, 12677, 12500⟩,
    ⟨785, 2048, 363, 4000, 51023, 50000⟩,
    ⟨1029, 2048, 577, 4000, 12909, 12500⟩,
    ⟨2801, 4096, 197, 800, 2113, 2000⟩,
    ⟨1817, 2048, 317, 800, 54623, 50000⟩,
    ⟨1, 1, 1, 2, 27951, 25000⟩
  ]

theorem botGridOk_11_copt : checkBotGridOk 11 5 4 17769 10000 botGrid_11_copt = true := by
  decide +kernel

def botGrid_12_c1 : List GridPt := [
    ⟨151, 4096, 1, 2, 1, 1⟩,
    ⟨115, 2048, 1, 2, 1, 1⟩,
    ⟨141, 2048, 1, 2, 1, 1⟩,
    ⟨319, 4096, 1, 2, 1, 1⟩,
    ⟨175, 2048, 1, 2, 1, 1⟩,
    ⟨375, 4096, 1, 2, 1, 1⟩,
    ⟨397, 4096, 1, 2, 1, 1⟩,
    ⟨209, 2048, 1, 2, 1, 1⟩,
    ⟨437, 4096, 1, 2, 1, 1⟩,
    ⟨57, 512, 1, 2, 1, 1⟩,
    ⟨475, 4096, 1, 2, 1, 1⟩,
    ⟨495, 4096, 1, 2, 1, 1⟩,
    ⟨129, 1024, 1, 2, 1, 1⟩,
    ⟨135, 1024, 1, 2, 1, 1⟩,
    ⟨283, 2048, 1, 2, 1, 1⟩,
    ⟨299, 2048, 1, 2, 1, 1⟩,
    ⟨159, 1024, 1, 2, 1, 1⟩,
    ⟨685, 4096, 1, 2, 1, 1⟩,
    ⟨47, 256, 1, 2, 1, 1⟩,
    ⟨425, 2048, 1, 2, 1, 1⟩,
    ⟨1009, 4096, 1, 2, 1, 1⟩,
    ⟨163, 512, 1, 2, 1, 1⟩,
    ⟨495, 1024, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_12_c1 : checkBotGridOk 12 1 1 10827 6250 botGrid_12_c1 = true := by
  decide +kernel

def botGrid_12_copt : List GridPt := [
    ⟨157, 4096, 3, 2000, 50023, 50000⟩,
    ⟨121, 2048, 13, 4000, 50049, 50000⟩,
    ⟨75, 1024, 19, 4000, 6259, 6250⟩,
    ⟨43, 512, 1, 160, 25047, 25000⟩,
    ⟨95, 1024, 3, 400, 50113, 50000⟩,
    ⟨413, 4096, 7, 800, 12533, 12500⟩,
    ⟨443, 4096, 39, 4000, 50147, 50000⟩,
    ⟨471, 4096, 11, 1000, 25083, 25000⟩,
    ⟨501, 4096, 49, 4000, 10037, 10000⟩,
    ⟨531, 4096, 11, 800, 50207, 50000⟩,
    ⟨141, 1024, 61, 4000, 5023, 5000⟩,
    ⟨601, 4096, 17, 1000, 3141, 3125⟩,
    ⟨161, 1024, 77, 4000, 5029, 5000⟩,
    ⟨697, 4096, 89, 4000, 10067, 10000⟩,
    ⟨765, 4096, 21, 800, 12599, 12500⟩,
    ⟨107, 512, 4, 125, 50483, 50000⟩,
    ⟨493, 2048, 163, 4000, 6327, 6250⟩,
    ⟨1185, 4096, 7, 125, 3178, 3125⟩,
    ⟨1509, 4096, 17, 200, 12823, 12500⟩,
    ⟨2051, 4096, 573, 4000, 52197, 50000⟩,
    ⟨1431, 2048, 1023, 4000, 53989, 50000⟩,
    ⟨1839, 2048, 811, 2000, 56471, 50000⟩,
    ⟨4051, 4096, 1957, 4000, 14477, 12500⟩,
    ⟨1, 1, 1, 2, 11619, 10000⟩
  ]

theorem botGridOk_12_copt : checkBotGridOk 12 27 20 86029 50000 botGrid_12_copt = true := by
  decide +kernel

def botGrid_13_c1 : List GridPt := [
    ⟨69, 2048, 1, 2, 1, 1⟩,
    ⟨209, 4096, 1, 2, 1, 1⟩,
    ⟨255, 4096, 1, 2, 1, 1⟩,
    ⟨9, 128, 1, 2, 1, 1⟩,
    ⟨315, 4096, 1, 2, 1, 1⟩,
    ⟨337, 4096, 1, 2, 1, 1⟩,
    ⟨357, 4096, 1, 2, 1, 1⟩,
    ⟨375, 4096, 1, 2, 1, 1⟩,
    ⟨49, 512, 1, 2, 1, 1⟩,
    ⟨51, 512, 1, 2, 1, 1⟩,
    ⟨425, 4096, 1, 2, 1, 1⟩,
    ⟨221, 2048, 1, 2, 1, 1⟩,
    ⟨115, 1024, 1, 2, 1, 1⟩,
    ⟨481, 4096, 1, 2, 1, 1⟩,
    ⟨503, 4096, 1, 2, 1, 1⟩,
    ⟨265, 2048, 1, 2, 1, 1⟩,
    ⟨141, 1024, 1, 2, 1, 1⟩,
    ⟨303, 2048, 1, 2, 1, 1⟩,
    ⟨665, 4096, 1, 2, 1, 1⟩,
    ⟨375, 2048, 1, 2, 1, 1⟩,
    ⟨891, 4096, 1, 2, 1, 1⟩,
    ⟨1157, 4096, 1, 2, 1, 1⟩,
    ⟨1799, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_13_c1 : checkBotGridOk 13 1 1 84237 50000 botGrid_13_c1 = true := by
  decide +kernel

def botGrid_13_copt : List GridPt := [
    ⟨71, 2048, 1, 800, 25011, 25000⟩,
    ⟨217, 4096, 11, 4000, 50047, 50000⟩,
    ⟨67, 1024, 1, 250, 12517, 12500⟩,
    ⟨153, 2048, 1, 200, 10017, 10000⟩,
    ⟨21, 256, 3, 500, 25051, 25000⟩,
    ⟨363, 4096, 27, 4000, 25057, 25000⟩,
    ⟨97, 1024, 31, 4000, 50131, 50000⟩,
    ⟨411, 4096, 17, 2000, 3134, 3125⟩,
    ⟨217, 2048, 19, 2000, 50161, 50000⟩,
    ⟨457, 4096, 21, 2000, 50177, 50000⟩,
    ⟨481, 4096, 23, 2000, 25097, 25000⟩,
    ⟨127, 1024, 1, 80, 50211, 50000⟩,
    ⟨269, 2048, 7, 500, 50237, 50000⟩,
    ⟨573, 4096, 63, 4000, 25133, 25000⟩,
    ⟨617, 4096, 71, 4000, 503, 500⟩,
    ⟨21, 128, 83, 4000, 50351, 50000⟩,
    ⟨747, 4096, 1, 40, 50423, 50000⟩,
    ⟨427, 2048, 127, 4000, 25269, 25000⟩,
    ⟨255, 1024, 173, 4000, 50733, 50000⟩,
    ⟨649, 2048, 131, 2000, 10223, 10000⟩,
    ⟨447, 1024, 227, 2000, 51947, 50000⟩,
    ⟨163, 256, 869, 4000, 3362, 3125⟩,
    ⟨1787, 2048, 48, 125, 56897, 50000⟩,
    ⟨1, 1, 1, 2, 59161, 50000⟩
  ]

theorem botGridOk_13_copt : checkBotGridOk 13 7 5 5237 3125 botGrid_13_copt = true := by
  decide +kernel

def botGrid_14_c1 : List GridPt := [
    ⟨63, 2048, 1, 2, 1, 1⟩,
    ⟨191, 4096, 1, 2, 1, 1⟩,
    ⟨29, 512, 1, 2, 1, 1⟩,
    ⟨263, 4096, 1, 2, 1, 1⟩,
    ⟨143, 2048, 1, 2, 1, 1⟩,
    ⟨153, 2048, 1, 2, 1, 1⟩,
    ⟨81, 1024, 1, 2, 1, 1⟩,
    ⟨85, 1024, 1, 2, 1, 1⟩,
    ⟨355, 4096, 1, 2, 1, 1⟩,
    ⟨369, 4096, 1, 2, 1, 1⟩,
    ⟨3, 32, 1, 2, 1, 1⟩,
    ⟨399, 4096, 1, 2, 1, 1⟩,
    ⟨13, 128, 1, 2, 1, 1⟩,
    ⟨433, 4096, 1, 2, 1, 1⟩,
    ⟨227, 2048, 1, 2, 1, 1⟩,
    ⟨477, 4096, 1, 2, 1, 1⟩,
    ⟨507, 4096, 1, 2, 1, 1⟩,
    ⟨17, 128, 1, 2, 1, 1⟩,
    ⟨149, 1024, 1, 2, 1, 1⟩,
    ⟨21, 128, 1, 2, 1, 1⟩,
    ⟨399, 2048, 1, 2, 1, 1⟩,
    ⟨1041, 4096, 1, 2, 1, 1⟩,
    ⟨413, 1024, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_14_c1 : checkBotGridOk 14 1 1 1027 625 botGrid_14_c1 = true := by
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
    ⟨1701, 2048, 7, 20, 7203, 6250⟩,
    ⟨3987, 4096, 237, 500, 15149, 12500⟩,
    ⟨4093, 4096, 999, 2000, 2449, 2000⟩,
    ⟨1, 1, 1, 2, 30619, 25000⟩
  ]

theorem botGridOk_14_copt : checkBotGridOk 14 3 2 81619 50000 botGrid_14_copt = true := by
  decide +kernel

def botGrid_15_c1 : List GridPt := [
    ⟨117, 4096, 1, 2, 1, 1⟩,
    ⟨11, 256, 1, 2, 1, 1⟩,
    ⟨107, 2048, 1, 2, 1, 1⟩,
    ⟨241, 4096, 1, 2, 1, 1⟩,
    ⟨263, 4096, 1, 2, 1, 1⟩,
    ⟨281, 4096, 1, 2, 1, 1⟩,
    ⟨297, 4096, 1, 2, 1, 1⟩,
    ⟨311, 4096, 1, 2, 1, 1⟩,
    ⟨81, 1024, 1, 2, 1, 1⟩,
    ⟨169, 2048, 1, 2, 1, 1⟩,
    ⟨351, 4096, 1, 2, 1, 1⟩,
    ⟨91, 1024, 1, 2, 1, 1⟩,
    ⟨379, 4096, 1, 2, 1, 1⟩,
    ⟨395, 4096, 1, 2, 1, 1⟩,
    ⟨413, 4096, 1, 2, 1, 1⟩,
    ⟨217, 2048, 1, 2, 1, 1⟩,
    ⟨461, 4096, 1, 2, 1, 1⟩,
    ⟨247, 2048, 1, 2, 1, 1⟩,
    ⟨541, 4096, 1, 2, 1, 1⟩,
    ⟨609, 4096, 1, 2, 1, 1⟩,
    ⟨181, 1024, 1, 2, 1, 1⟩,
    ⟨237, 1024, 1, 2, 1, 1⟩,
    ⟨191, 512, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_15_c1 : checkBotGridOk 15 1 1 40163 25000 botGrid_15_c1 = true := by
  decide +kernel

def botGrid_15_copt : List GridPt := [
    ⟨121, 4096, 1, 1000, 25011, 25000⟩,
    ⟨23, 512, 1, 500, 12511, 12500⟩,
    ⟨113, 2048, 11, 4000, 50061, 50000⟩,
    ⟨257, 4096, 3, 800, 50083, 50000⟩,
    ⟨141, 2048, 17, 4000, 25047, 25000⟩,
    ⟨19, 256, 1, 200, 5011, 5000⟩,
    ⟨81, 1024, 11, 2000, 50121, 50000⟩,
    ⟨343, 4096, 1, 160, 25069, 25000⟩,
    ⟨181, 2048, 27, 4000, 50149, 50000⟩,
    ⟨381, 4096, 3, 400, 10033, 10000⟩,
    ⟨201, 2048, 33, 4000, 25091, 25000⟩,
    ⟨53, 512, 9, 1000, 25099, 25000⟩,
    ⟨225, 2048, 1, 100, 2511, 2500⟩,
    ⟨15, 128, 23, 2000, 50253, 50000⟩,
    ⟨259, 2048, 13, 1000, 25143, 25000⟩,
    ⟨567, 4096, 61, 4000, 3146, 3125⟩,
    ⟨159, 1024, 3, 160, 50413, 50000⟩,
    ⟨739, 4096, 99, 4000, 25273, 25000⟩,
    ⟨907, 4096, 141, 4000, 50779, 50000⟩,
    ⟨1209, 4096, 29, 500, 6411, 6250⟩,
    ⟨445, 1024, 9, 80, 52527, 50000⟩,
    ⟨1367, 2048, 59, 250, 55449, 50000⟩,
    ⟨1853, 2048, 329, 800, 479, 400⟩,
    ⟨1, 1, 1, 2, 249, 200⟩
  ]

theorem botGridOk_15_copt : checkBotGridOk 15 31 20 19983 12500 botGrid_15_copt = true := by
  decide +kernel

def botGrid_16_c1 : List GridPt := [
    ⟨27, 1024, 1, 2, 1, 1⟩,
    ⟨163, 4096, 1, 2, 1, 1⟩,
    ⟨99, 2048, 1, 2, 1, 1⟩,
    ⟨223, 4096, 1, 2, 1, 1⟩,
    ⟨243, 4096, 1, 2, 1, 1⟩,
    ⟨259, 4096, 1, 2, 1, 1⟩,
    ⟨137, 2048, 1, 2, 1, 1⟩,
    ⟨287, 4096, 1, 2, 1, 1⟩,
    ⟨299, 4096, 1, 2, 1, 1⟩,
    ⟨311, 4096, 1, 2, 1, 1⟩,
    ⟨323, 4096, 1, 2, 1, 1⟩,
    ⟨335, 4096, 1, 2, 1, 1⟩,
    ⟨87, 1024, 1, 2, 1, 1⟩,
    ⟨363, 4096, 1, 2, 1, 1⟩,
    ⟨379, 4096, 1, 2, 1, 1⟩,
    ⟨399, 4096, 1, 2, 1, 1⟩,
    ⟨211, 2048, 1, 2, 1, 1⟩,
    ⟨453, 4096, 1, 2, 1, 1⟩,
    ⟨495, 4096, 1, 2, 1, 1⟩,
    ⟨279, 2048, 1, 2, 1, 1⟩,
    ⟨331, 2048, 1, 2, 1, 1⟩,
    ⟨435, 2048, 1, 2, 1, 1⟩,
    ⟨89, 256, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_16_c1 : checkBotGridOk 16 1 1 78699 50000 botGrid_16_c1 = true := by
  decide +kernel

def botGrid_16_copt : List GridPt := [
    ⟨7, 256, 3, 4000, 25009, 25000⟩,
    ⟨85, 2048, 7, 4000, 25021, 25000⟩,
    ⟨13, 256, 1, 400, 50059, 50000⟩,
    ⟨237, 4096, 13, 4000, 50077, 50000⟩,
    ⟨65, 1024, 3, 800, 50089, 50000⟩,
    ⟨35, 512, 17, 4000, 501, 500⟩,
    ⟨149, 2048, 19, 4000, 3132, 3125⟩,
    ⟨315, 4096, 21, 4000, 12531, 12500⟩,
    ⟨331, 4096, 23, 4000, 6267, 6250⟩,
    ⟨87, 1024, 1, 160, 12537, 12500⟩,
    ⟨183, 2048, 7, 1000, 10033, 10000⟩,
    ⟨193, 2048, 31, 4000, 50183, 50000⟩,
    ⟨51, 512, 17, 2000, 50201, 50000⟩,
    ⟨217, 2048, 19, 2000, 3139, 3125⟩,
    ⟨467, 4096, 43, 4000, 25127, 25000⟩,
    ⟨509, 4096, 51, 4000, 50301, 50000⟩,
    ⟨71, 512, 31, 2000, 25183, 25000⟩,
    ⟨655, 4096, 1, 50, 50473, 50000⟩,
    ⟨199, 1024, 7, 250, 50663, 50000⟩,
    ⟨1051, 4096, 91, 2000, 51081, 50000⟩,
    ⟨775, 2048, 71, 800, 5213, 5000⟩,
    ⟨1233, 2048, 197, 1000, 54851, 50000⟩,
    ⟨3557, 4096, 761, 2000, 3737, 3125⟩,
    ⟨1, 1, 1, 2, 31623, 25000⟩
  ]

theorem botGridOk_16_copt : checkBotGridOk 16 8 5 78341 50000 botGrid_16_copt = true := by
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

theorem directW_8_r1_w1_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((2553 / 20 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (2553 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w1_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((2553 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((2553 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w9_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14361 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (14361 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w9_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14361 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((14361 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w5_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15957 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (15957 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w5_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15957 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((15957 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w11_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17553 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (17553 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w11_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17553 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((17553 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w3_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4787 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (4787 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w3_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9574 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((4787 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w13_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5186 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (5186 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w13_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10372 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((5186 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w7_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1117 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (1117 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w7_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2234 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((1117 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w15_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5984 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (5984 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w15_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11968 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((5984 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w2_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((25531 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (25531 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w2_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((25531 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((25531 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w17_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27127 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (27127 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w17_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27127 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((27127 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w9_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28723 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (28723 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w9_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28723 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((28723 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w19_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30319 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (30319 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w19_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30319 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((30319 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w5_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15957 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (15957 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w5_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15957 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((15957 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w21_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3351 / 10 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3351 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w21_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3351 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((3351 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w11_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17553 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (17553 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w11_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17553 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((17553 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w23_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18351 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (18351 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w23_8 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18351 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((18351 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w3_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((38297 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (38297 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w3_1 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((38297 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((38297 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w13_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41489 / 100 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (41489 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w13_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41489 / 50 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((41489 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w7_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2234 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2234 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w7_2 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4468 / 5 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((2234 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_8_r1_w15_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11968 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 8) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (11968 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_8_c1 (by decide +kernel) u hu0 hu hW

theorem directW_8_r0_w15_4 :
    ∀ (u : Fin 8 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23936 / 25 : ℚ) : ℝ) * (∏ i : Fin 8, u i) ^ ((2 : ℝ) / 8) ≤
        totalW u * ∏ i : Fin 8, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_8_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 8) (by omega) ((11968 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w7_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4073 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (4073 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w7_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8146 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((4073 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w1_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((931 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (931 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w1_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((1862 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((931 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w9_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5237 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (5237 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w9_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10474 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((5237 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w5_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((931 / 4 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (931 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w5_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((931 / 2 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((931 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w11_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25603 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (25603 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w11_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25603 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((25603 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w3_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2793 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (2793 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w3_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2793 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((2793 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w13_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15129 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (15129 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w13_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15129 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((15129 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w7_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6517 / 20 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (6517 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w7_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6517 / 10 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((6517 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w15_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34913 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (34913 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w15_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34913 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((34913 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w2_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1862 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1862 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w2_1 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((3724 / 5 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((1862 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w17_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9892 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (9892 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_9_c1 (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w17_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19784 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((9892 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w9_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41981 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (41981 / 100 : ℚ))
    (R_lo_num := 1277) (R_lo_den := 1000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w9_4 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((41981 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((41981 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w19_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22547 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (22547 / 50 : ℚ))
    (R_lo_num := 2599) (R_lo_den := 2000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w19_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22547 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((22547 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w5_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12076 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (12076 / 25 : ℚ))
    (R_lo_num := 1653) (R_lo_den := 1250)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w5_2 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24152 / 25 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((12076 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_9_r1_w21_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((51617 / 100 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 9) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (51617 / 100 : ℚ))
    (R_lo_num := 6729) (R_lo_den := 5000)
    botGridOk_9_copt (by decide +kernel) u hu0 hu hW

theorem directW_9_r0_w21_8 :
    ∀ (u : Fin 9 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((51617 / 50 : ℚ) : ℝ) * (∏ i : Fin 9, u i) ^ ((2 : ℝ) / 9) ≤
        totalW u * ∏ i : Fin 9, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_9_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 9) (by omega) ((51617 / 100 : ℚ) : ℝ) u hu0 h1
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

theorem directW_10_r1_w7_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((449 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (449 / 2 : ℚ))
    (R_lo_num := 5269) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w7_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((449 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((449 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w1_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((6527 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (6527 / 25 : ℚ))
    (R_lo_num := 10723) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w1_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((13054 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((6527 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w9_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29889 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (29889 / 100 : ℚ))
    (R_lo_num := 682) (R_lo_den := 625)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w9_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29889 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((29889 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w5_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33797 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (33797 / 100 : ℚ))
    (R_lo_num := 2221) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w5_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33797 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((33797 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w11_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3783 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (3783 / 10 : ℚ))
    (R_lo_num := 113) (R_lo_den := 100)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w11_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3783 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((3783 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w3_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((420 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (420 : ℚ))
    (R_lo_num := 23) (R_lo_den := 20)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w3_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((840 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((420 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w13_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((46299 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (46299 / 100 : ℚ))
    (R_lo_num := 5851) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w13_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((46299 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((46299 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w7_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25369 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (25369 / 50 : ℚ))
    (R_lo_num := 2977) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w7_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25369 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((25369 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w15_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((55321 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (55321 / 100 : ℚ))
    (R_lo_num := 6059) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w15_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((55321 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((55321 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w2_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((60051 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (60051 / 100 : ℚ))
    (R_lo_num := 3083) (R_lo_den := 2500)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w2_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((60051 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((60051 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w17_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((64927 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (64927 / 100 : ℚ))
    (R_lo_num := 12549) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w17_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((64927 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((64927 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w9_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((69957 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (69957 / 100 : ℚ))
    (R_lo_num := 1277) (R_lo_den := 1000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w9_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((69957 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((69957 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w19_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15029 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (15029 / 20 : ℚ))
    (R_lo_num := 2599) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w19_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15029 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((15029 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w5_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((80493 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (80493 / 100 : ℚ))
    (R_lo_num := 1653) (R_lo_den := 1250)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w5_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((80493 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((80493 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w21_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43007 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (43007 / 50 : ℚ))
    (R_lo_num := 6729) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w21_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43007 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((43007 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w11_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((91697 / 100 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (91697 / 100 : ℚ))
    (R_lo_num := 2739) (R_lo_den := 2000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w11_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((91697 / 50 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((91697 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w23_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24388 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (24388 / 25 : ℚ))
    (R_lo_num := 871) (R_lo_den := 625)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w23_8 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48776 / 25 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((24388 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w3_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10359 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (10359 / 10 : ℚ))
    (R_lo_num := 7091) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w3_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10359 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((10359 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w13_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11621 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (11621 / 10 : ℚ))
    (R_lo_num := 7343) (R_lo_den := 5000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w13_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11621 / 5 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((11621 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w7_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25919 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (25919 / 20 : ℚ))
    (R_lo_num := 1901) (R_lo_den := 1250)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w7_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25919 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((25919 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w15_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28759 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (28759 / 20 : ℚ))
    (R_lo_num := 15749) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w15_4 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28759 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((28759 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w4_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((31767 / 20 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (31767 / 20 : ℚ))
    (R_lo_num := 16309) (R_lo_den := 10000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w4_1 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((31767 / 10 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((31767 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_10_r1_w9_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7665 / 4 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 10) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7665 / 4 : ℚ))
    (R_lo_num := 1749) (R_lo_den := 1000)
    botGridOk_10_copt (by decide +kernel) u hu0 hu hW

theorem directW_10_r0_w9_2 :
    ∀ (u : Fin 10 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7665 / 2 : ℚ) : ℝ) * (∏ i : Fin 10, u i) ^ ((2 : ℝ) / 10) ≤
        totalW u * ∏ i : Fin 10, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_10_r1_w9_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 10) (by omega) ((7665 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w7_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((597 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (597 / 2 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w7_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((597 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((597 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w1_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((1754 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (1754 / 5 : ℚ))
    (R_lo_num := 559) (R_lo_den := 500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w1_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((3508 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((1754 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w9_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40581 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (40581 / 100 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1250)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w9_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40581 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((40581 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w5_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9273 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (9273 / 20 : ℚ))
    (R_lo_num := 11821) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w5_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9273 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((9273 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52447 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (52447 / 100 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52447 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((52447 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29417 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (29417 / 50 : ℚ))
    (R_lo_num := 5) (R_lo_den := 4)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29417 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((29417 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((65537 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (65537 / 100 : ℚ))
    (R_lo_num := 12853) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((65537 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((65537 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((72577 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (72577 / 100 : ℚ))
    (R_lo_num := 13217) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((72577 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((72577 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15991 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (15991 / 20 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15991 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((15991 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((43851 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (43851 / 50 : ℚ))
    (R_lo_num := 559) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((43851 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((43851 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((95817 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (95817 / 100 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((95817 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((95817 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4173 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (4173 / 4 : ℚ))
    (R_lo_num := 14777) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4173 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((4173 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22647 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (22647 / 20 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22647 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((22647 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12257 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (12257 / 10 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12257 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((12257 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13233 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (13233 / 10 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13233 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((13233 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7128 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (7128 / 5 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14256 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((7128 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3065 / 2 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3065 / 2 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3065 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((3065 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((8222 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (8222 / 5 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((16444 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((8222 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((37673 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (37673 / 20 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((37673 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((37673 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((42899 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (42899 / 20 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((42899 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((42899 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48599 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (48599 / 20 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48599 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((48599 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((27407 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (27407 / 10 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((27407 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((27407 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34473 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (34473 / 10 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34473 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w9_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((34473 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r1_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((85647 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (85647 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r0_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((85647 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ i : Fin 11, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_11_r1_w5_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 11) (by omega) ((85647 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_11_r2_w9_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5227 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (5227 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w5_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11669 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (11669 / 50 : ℚ))
    (R_lo_num := 11821) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w11_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((264 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (264 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5923 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (5923 / 20 : ℚ))
    (R_lo_num := 5) (R_lo_den := 4)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32989 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (32989 / 100 : ℚ))
    (R_lo_num := 12853) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9133 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (9133 / 25 : ℚ))
    (R_lo_num := 13217) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20123 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (20123 / 50 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((22073 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (22073 / 50 : ℚ))
    (R_lo_num := 559) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48231 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (48231 / 100 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26257 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (26257 / 50 : ℚ))
    (R_lo_num := 14777) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((570 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (570 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30849 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (30849 / 50 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((66611 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (66611 / 100 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((71759 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (71759 / 100 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38571 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (38571 / 50 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3311 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3311 / 4 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23704 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (23704 / 25 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10797 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (10797 / 10 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24463 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (24463 / 20 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((27591 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (27591 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6941 / 4 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (6941 / 4 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r2_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((43111 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (43111 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w3_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((156 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (156 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w13_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((169 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (169 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w7_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18389 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (18389 / 100 : ℚ))
    (R_lo_num := 13217) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w15_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10129 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (10129 / 50 : ℚ))
    (R_lo_num := 1359) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((22221 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (22221 / 100 : ℚ))
    (R_lo_num := 559) (R_lo_den := 400)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24277 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (24277 / 100 : ℚ))
    (R_lo_num := 1437) (R_lo_den := 1000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26433 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (26433 / 100 : ℚ))
    (R_lo_num := 14777) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28691 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (28691 / 100 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7764 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7764 / 25 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33529 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (33529 / 100 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36121 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (36121 / 100 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3883 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3883 / 10 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((20833 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (20833 / 50 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((47727 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (47727 / 100 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13587 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (13587 / 25 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((61569 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (61569 / 100 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((34721 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (34721 / 50 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43673 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (43673 / 50 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r3_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1085 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1085 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w2_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((5937 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (5937 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 36463) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w17_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2543 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (2543 / 20 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 9761) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_11_r4_w9_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3391 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        (∑ i : Fin 11, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (3391 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 41651) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w19_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7221 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (7221 / 50 : ℚ))
    (R_lo_num := 3039) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3908 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3908 / 25 : ℚ))
    (R_lo_num := 25) (R_lo_den := 16)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16877 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (16877 / 100 : ℚ))
    (R_lo_num := 8033) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9091 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (9091 / 50 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3909 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3909 / 20 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((20973 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (20973 / 100 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6006 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6006 / 25 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6839 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6839 / 25 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30991 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (30991 / 100 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((17477 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (17477 / 50 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43967 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (43967 / 100 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r4_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((54617 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (54617 / 100 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8141 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (8141 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2137 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2137 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2288 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2288 / 25 : ℚ))
    (R_lo_num := 16521) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4919 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (4919 / 50 : ℚ))
    (R_lo_num := 4247) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10557 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (10557 / 100 : ℚ))
    (R_lo_num := 17469) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3023 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3023 / 25 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1377 / 10 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1377 / 10 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((156 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (156 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((3519 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (3519 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22131 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (22131 / 100 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r5_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((6873 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (6873 / 25 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1139 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1139 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4783 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4783 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5011 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5011 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5239 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5239 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5467 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5467 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6087 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6087 / 100 : ℚ))
    (R_lo_num := 18471) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6931 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6931 / 100 : ℚ))
    (R_lo_num := 19531) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1963 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1963 / 25 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2214 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2214 / 25 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((557 / 5 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (557 / 5 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r6_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((6919 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (6919 / 50 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w5_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2549 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2549 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w21_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((669 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (669 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w11_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((701 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (701 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w23_8 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2931 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2931 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w3_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3059 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3059 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w13_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1657 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1657 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w7_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3569 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3569 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_11_c1 (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w15_4 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((988 / 25 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (988 / 25 : ℚ))
    (R_lo_num := 20651) (R_lo_den := 10000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w4_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2229 / 50 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2229 / 50 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2500)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w9_2 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5607 / 100 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5607 / 100 : ℚ))
    (R_lo_num := 12207) (R_lo_den := 5000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_11_r7_w5_1 :
    ∀ (u : Fin 11 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1393 / 20 : ℚ) : ℝ) * (∏ i : Fin 11, u i) ^ ((2 : ℝ) / 11) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 11) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1393 / 20 : ℚ))
    (R_lo_num := 5459) (R_lo_den := 2000)
    botGridOk_11_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r1_w7_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9577 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (9577 / 25 : ℚ))
    (R_lo_num := 11191) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w7_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19154 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w7_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((9577 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w1_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((11363 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (11363 / 25 : ℚ))
    (R_lo_num := 5809) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w1_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((22726 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w1_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((11363 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w9_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13273 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (13273 / 25 : ℚ))
    (R_lo_num := 12063) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w9_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26546 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w9_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((13273 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w5_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12249 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (12249 / 20 : ℚ))
    (R_lo_num := 3131) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w5_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12249 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w5_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((12249 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((69941 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (69941 / 100 : ℚ))
    (R_lo_num := 6501) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((69941 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w11_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((69941 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39611 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (39611 / 50 : ℚ))
    (R_lo_num := 27) (R_lo_den := 20)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39611 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w3_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((39611 / 50 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22276 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (22276 / 25 : ℚ))
    (R_lo_num := 876) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44552 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w13_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((22276 / 25 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((99621 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (99621 / 100 : ℚ))
    (R_lo_num := 14551) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((99621 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w7_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((99621 / 100 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5541 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (5541 / 5 : ℚ))
    (R_lo_num := 3777) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11082 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w15_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((5541 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((4909 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (4909 / 4 : ℚ))
    (R_lo_num := 3137) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((4909 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w2_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((4909 / 4 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6769 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (6769 / 5 : ℚ))
    (R_lo_num := 3257) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13538 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w17_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((6769 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7441 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (7441 / 5 : ℚ))
    (R_lo_num := 16907) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14882 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w9_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((7441 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16309 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (16309 / 10 : ℚ))
    (R_lo_num := 17553) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16309 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w19_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((16309 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3565 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3565 / 2 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3565 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w5_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((3565 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19431 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (19431 / 10 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19431 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w21_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((19431 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10567 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (10567 / 5 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21134 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w11_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((10567 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45879 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (45879 / 20 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((45879 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w23_8 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((45879 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((12426 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (12426 / 5 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((24852 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w3_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((12426 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29021 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (29021 / 10 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29021 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w13_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((29021 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16844 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (16844 / 5 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33688 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w7_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((16844 / 5 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38907 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (38907 / 10 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38907 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w15_4 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((38907 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((89467 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (89467 / 20 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((89467 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w4_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((89467 / 20 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11695 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (11695 / 2 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11695 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w9_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((11695 / 2 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((7549 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (7549 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15098 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w5_1 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((7549 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r1_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((96483 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 1) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (96483 / 10 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r0_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((96483 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ i : Fin 12, shapeQ (u i) := by
  intro u hu0 hu hW
  have h1 := directW_12_r1_w11_2 u hu0 hu hW
  have h2 := direct_W_r0_of_r1 (n := 12) (by omega) ((96483 / 10 : ℚ) : ℝ) u hu0 h1
  push_cast at h2 ⊢; linarith

theorem directW_12_r2_w1_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((24337 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (24337 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w9_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1369 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (1369 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w5_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7659 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (7659 / 25 : ℚ))
    (R_lo_num := 3131) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17493 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (17493 / 50 : ℚ))
    (R_lo_num := 6501) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9907 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (9907 / 25 : ℚ))
    (R_lo_num := 27) (R_lo_den := 20)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44571 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (44571 / 100 : ℚ))
    (R_lo_num := 876) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12458 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (12458 / 25 : ℚ))
    (R_lo_num := 14551) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11087 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (11087 / 20 : ℚ))
    (R_lo_num := 3777) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((61389 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (61389 / 100 : ℚ))
    (R_lo_num := 3137) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((67721 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (67721 / 100 : ℚ))
    (R_lo_num := 3257) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18611 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (18611 / 25 : ℚ))
    (R_lo_num := 16907) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40791 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (40791 / 50 : ℚ))
    (R_lo_num := 17553) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((89163 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (89163 / 100 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((97197 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (97197 / 100 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21143 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (21143 / 20 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22949 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (22949 / 20 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((24863 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (24863 / 20 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((29033 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (29033 / 20 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16851 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (16851 / 10 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((38923 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (38923 / 20 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((44753 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (44753 / 20 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2925 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (2925 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((37761 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (37761 / 10 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r2_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19305 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨2 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 2) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (19305 / 4 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w11_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19349 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (19349 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 11929) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w3_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21249 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (21249 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 26201) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w13_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11597 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (11597 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 28599) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r3_w7_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6294 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (6294 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 31043) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27729 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (27729 / 100 : ℚ))
    (R_lo_num := 3777) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((7677 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (7677 / 25 : ℚ))
    (R_lo_num := 3137) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1355 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1355 / 4 : ℚ))
    (R_lo_num := 3257) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18619 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (18619 / 50 : ℚ))
    (R_lo_num := 16907) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10202 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (10202 / 25 : ℚ))
    (R_lo_num := 17553) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((44601 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (44601 / 100 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48619 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (48619 / 100 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((52881 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (52881 / 100 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28699 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (28699 / 50 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15546 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15546 / 25 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18154 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (18154 / 25 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((84293 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (84293 / 100 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((97351 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (97351 / 100 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((11193 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (11193 / 10 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14631 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (14631 / 10 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((37777 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (37777 / 20 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r3_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((48283 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (48283 / 20 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w15_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3139 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (3139 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 16763) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w2_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((675 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (675 / 4 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 18023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w17_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4517 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (4517 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 7719) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w9_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((771 / 4 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (771 / 4 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 10293) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r4_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20491 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (20491 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 4377) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2231 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2231 / 10 : ℚ))
    (R_lo_num := 729) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1216 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1216 / 5 : ℚ))
    (R_lo_num := 18921) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6613 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6613 / 25 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28711 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (28711 / 100 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6221 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6221 / 20 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36323 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (36323 / 100 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8433 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (8433 / 20 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48697 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (48697 / 100 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((5599 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (5599 / 10 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18297 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (18297 / 25 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((18897 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (18897 / 20 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r4_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6038 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (6038 / 5 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_12_r5_w19_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2957 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        (∑ i : Fin 12, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (2957 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 4377) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2926 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2926 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12289 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12289 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13231 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (13231 / 100 : ℚ))
    (R_lo_num := 4911) (R_lo_den := 2500)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7181 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (7181 / 50 : ℚ))
    (R_lo_num := 4079) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((15559 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (15559 / 100 : ℚ))
    (R_lo_num := 847) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18169 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (18169 / 100 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21091 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21091 / 100 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24359 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (24359 / 100 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((28007 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (28007 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3661 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (3661 / 10 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((47263 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (47263 / 100 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r5_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30203 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (30203 / 50 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1689 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1689 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3547 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3547 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7431 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (7431 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7769 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (7769 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((8107 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (8107 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2272 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2272 / 25 : ℚ))
    (R_lo_num := 913) (R_lo_den := 400)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((211 / 2 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (211 / 2 : ℚ))
    (R_lo_num := 24603) (R_lo_den := 10000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3046 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3046 / 25 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((14009 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (14009 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18313 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (18313 / 100 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((23641 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (23641 / 100 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r6_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7554 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (7554 / 25 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (39 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((819 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (819 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((429 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (429 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((897 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (897 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((234 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (234 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((507 / 10 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (507 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((273 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (273 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1219 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1219 / 20 : ℚ))
    (R_lo_num := 663) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((7007 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (7007 / 100 : ℚ))
    (R_lo_num := 14293) (R_lo_den := 5000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((458 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (458 / 5 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((5913 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (5913 / 50 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r7_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7557 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (7557 / 50 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w5_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2251 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2251 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w21_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2363 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2363 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w11_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((619 / 25 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (619 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w23_8 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2589 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2589 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w3_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((2701 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (2701 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w13_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1463 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1463 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w7_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3151 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3151 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w15_4 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3377 / 100 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3377 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w4_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1801 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1801 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_12_c1 (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w9_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2291 / 50 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (2291 / 50 : ℚ))
    (R_lo_num := 6643) (R_lo_den := 2000)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w5_1 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1183 / 20 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1183 / 20 : ℚ))
    (R_lo_num := 2412) (R_lo_den := 625)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem directW_12_r8_w11_2 :
    ∀ (u : Fin 12 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((378 / 5 : ℚ) : ℝ) * (∏ i : Fin 12, u i) ^ ((2 : ℝ) / 12) ≤
        totalW u * ∏ j : Fin 4, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 12) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (378 / 5 : ℚ))
    (R_lo_num := 1121) (R_lo_den := 250)
    botGridOk_12_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w11_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12933 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (12933 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 2957) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w3_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28389 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (28389 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 25963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w13_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3097 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (3097 / 10 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7081) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r3_w7_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33601 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (33601 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 3073) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w15_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18581 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (18581 / 50 : ℚ))
    (R_lo_num := 7941) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w2_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((10336 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (10336 / 25 : ℚ))
    (R_lo_num := 3313) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w17_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22907 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (22907 / 50 : ℚ))
    (R_lo_num := 4319) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w9_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12648 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (12648 / 25 : ℚ))
    (R_lo_num := 9009) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w19_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((55697 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (55697 / 100 : ℚ))
    (R_lo_num := 2349) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30573 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (30573 / 50 : ℚ))
    (R_lo_num := 19599) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33481 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (33481 / 50 : ℚ))
    (R_lo_num := 20441) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((73167 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (73167 / 100 : ℚ))
    (R_lo_num := 533) (R_lo_den := 250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19944 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (19944 / 25 : ℚ))
    (R_lo_num := 4447) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((86823 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (86823 / 100 : ℚ))
    (R_lo_num := 23191) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10231 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (10231 / 10 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23969 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (23969 / 20 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6984 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6984 / 5 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((32413 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (32413 / 20 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21573 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (21573 / 10 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((14181 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (14181 / 5 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((73829 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (73829 / 20 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r3_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((95297 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (95297 / 20 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w7_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4986 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (4986 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 3073) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w15_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10767 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (10767 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1659) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w2_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((11573 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (11573 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 2229) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w17_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24781 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (24781 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 38183) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w9_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13217 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (13217 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 40729) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r4_w19_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14051 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (14051 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 433) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30837 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (30837 / 100 : ℚ))
    (R_lo_num := 19599) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3377 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3377 / 10 : ℚ))
    (R_lo_num := 20441) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36899 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (36899 / 100 : ℚ))
    (R_lo_num := 533) (R_lo_den := 250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10058 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (10058 / 25 : ℚ))
    (R_lo_num := 4447) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((21893 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (21893 / 50 : ℚ))
    (R_lo_num := 23191) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((51597 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (51597 / 100 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((60441 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (60441 / 100 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17611 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (17611 / 25 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((40867 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (40867 / 50 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21759 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (21759 / 20 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((28607 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (28607 / 20 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((37233 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (37233 / 20 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r4_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((2403 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (2403 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w17_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14709 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (14709 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 38183) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w9_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1569 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (1569 / 10 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 40729) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_13_r5_w19_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((834 / 5 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        (∑ i : Fin 13, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (834 / 5 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 433) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((649 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (649 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4259 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4259 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18609 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (18609 / 100 : ℚ))
    (R_lo_num := 533) (R_lo_den := 250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20289 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (20289 / 100 : ℚ))
    (R_lo_num := 4447) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11041 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11041 / 50 : ℚ))
    (R_lo_num := 23191) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26021 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (26021 / 100 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((30481 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (30481 / 100 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17763 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (17763 / 50 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((41219 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (41219 / 100 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((54867 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (54867 / 100 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((14427 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (14427 / 20 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46943 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (46943 / 50 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r5_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((24237 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (24237 / 20 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((963 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (963 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2528 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2528 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5297 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5297 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((443 / 4 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (443 / 4 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11557 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11557 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13123 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13123 / 100 : ℚ))
    (R_lo_num := 12613) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3843 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3843 / 25 : ℚ))
    (R_lo_num := 27439) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4479 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (4479 / 25 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((20787 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (20787 / 100 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2767 / 10 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (2767 / 10 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((18189 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (18189 / 50 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11837 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (11837 / 25 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r6_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((15279 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (15279 / 25 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1429 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1429 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3001 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3001 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1572 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1572 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3287 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3287 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6859 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6859 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7431 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (7431 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8003 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (8003 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1807 / 20 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1807 / 20 : ℚ))
    (R_lo_num := 3731) (R_lo_den := 1250)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10483 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10483 / 100 : ℚ))
    (R_lo_num := 32467) (R_lo_den := 10000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6977 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (6977 / 50 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((9173 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (9173 / 50 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11939 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (11939 / 50 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r7_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((15411 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (15411 / 50 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w5_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3393 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3393 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w21_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1781 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1781 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w11_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((933 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (933 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w23_8 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1951 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1951 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w3_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((4071 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (4071 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w13_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4411 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (4411 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w7_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((95 / 2 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (95 / 2 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w15_4 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5089 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5089 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w4_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((5429 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (5429 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_13_c1 (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w9_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7037 / 100 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7037 / 100 : ℚ))
    (R_lo_num := 7683) (R_lo_den := 2000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w5_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((2313 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (2313 / 25 : ℚ))
    (R_lo_num := 22727) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w11_2 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6021 / 50 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (6021 / 50 : ℚ))
    (R_lo_num := 26891) (R_lo_den := 5000)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem directW_13_r8_w6_1 :
    ∀ (u : Fin 13 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((3886 / 25 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / 13) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 13) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (3886 / 25 : ℚ))
    (R_lo_num := 15909) (R_lo_den := 2500)
    botGridOk_13_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w11_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3369 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (3369 / 10 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 939) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w3_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18477 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (18477 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 25749) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w13_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10073 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (10073 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1123) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r3_w7_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10924 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨3 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (10924 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 30447) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r3_w15_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((47869 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨3 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 3) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (47869 / 100 : ℚ))
    (R_lo_num := 17463) (R_lo_den := 10000)
    botGridOk_14_copt (by decide +kernel) u hu0 hu hW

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

theorem schurWJensen_14_r4_w7_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6648 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (6648 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 30447) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w15_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28703 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (28703 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 2054) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w2_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((6169 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (6169 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 35317) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w17_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33017 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (33017 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 37803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w9_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8804 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (8804 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 40321) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r4_w19_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37437 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (37437 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 2679) (s2_lo_den := 625)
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

theorem schurWJensen_14_r5_w9_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21431 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (21431 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 40321) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_14_r5_w19_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22783 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (22783 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 2679) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w5_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4367 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4367 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11463 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (11463 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r5_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12523 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (12523 / 50 : ℚ))
    (R_lo_num := 249) (R_lo_den := 100)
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
      ((3322 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3322 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3488 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3488 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3654 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3654 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15281 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (15281 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r6_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3189 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3189 / 20 : ℚ))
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
      ((4043 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4043 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8491 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (8491 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1779 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1779 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9299 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (9299 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((2426 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (2426 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2628 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2628 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r7_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11321 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (11321 / 100 : ℚ))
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
      ((4921 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4921 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5167 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (5167 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5413 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (5413 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5659 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (5659 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((1181 / 20 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (1181 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6397 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6397 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6889 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6889 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7381 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7381 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r8_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((3937 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (3937 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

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
      ((1497 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1497 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w21_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((786 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (786 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w11_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1647 / 50 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1647 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w23_8 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((861 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (861 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w3_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3593 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3593 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w13_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3893 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3893 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w7_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1048 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1048 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w15_4 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1123 / 25 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (1123 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w4_1 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((4791 / 100 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (4791 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_14_c1 (by decide +kernel) u hu0 hu hW

theorem directW_14_r9_w9_2 :
    ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((539 / 10 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
        totalW u * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 14) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (539 / 10 : ℚ))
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

theorem schurWJensen_15_r4_w7_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34571 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (34571 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 3019) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w15_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18651 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (18651 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 16287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w2_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((40077 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (40077 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 17499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w17_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4289 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (4289 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18727) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r4_w9_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((45739 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (45739 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 19971) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9757 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (9757 / 20 : ℚ))
    (R_lo_num := 2843) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10849 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (10849 / 20 : ℚ))
    (R_lo_num := 961) (R_lo_den := 400)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30081 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (30081 / 50 : ℚ))
    (R_lo_num := 25377) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((66577 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (66577 / 100 : ℚ))
    (R_lo_num := 13403) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18381 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (18381 / 25 : ℚ))
    (R_lo_num := 7079) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((81039 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (81039 / 100 : ℚ))
    (R_lo_num := 2991) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4898 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (4898 / 5 : ℚ))
    (R_lo_num := 16687) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11771 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (11771 / 10 : ℚ))
    (R_lo_num := 18619) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7036 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7036 / 5 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8374 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8374 / 5 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11729 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (11729 / 5 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((3245 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (3245 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((88881 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (88881 / 20 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((24143 / 4 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (24143 / 4 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((81407 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (81407 / 10 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r4_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((109147 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (109147 / 10 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w17_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26697 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (26697 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18727) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w9_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28471 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (28471 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 19971) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r5_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6053 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (6053 / 20 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 42459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7157 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7157 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7557 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (7557 / 25 : ℚ))
    (R_lo_num := 25377) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((669 / 2 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (669 / 2 : ℚ))
    (R_lo_num := 13403) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((36941 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (36941 / 100 : ℚ))
    (R_lo_num := 7079) (R_lo_den := 2500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((40717 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (40717 / 100 : ℚ))
    (R_lo_num := 2991) (R_lo_den := 1000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((49219 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (49219 / 100 : ℚ))
    (R_lo_num := 16687) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29571 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (29571 / 50 : ℚ))
    (R_lo_num := 18619) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17676 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (17676 / 25 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1683 / 2 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1683 / 2 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5893 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5893 / 5 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((8152 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (8152 / 5 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((44657 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (44657 / 20 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((15163 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (15163 / 5 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20451 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (20451 / 5 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r5_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((109679 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (109679 / 20 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((891 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (891 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18711 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (18711 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9801 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (9801 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20493 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (20493 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5346 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5346 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24729 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (24729 / 100 : ℚ))
    (R_lo_num := 16687) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5943 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5943 / 20 : ℚ))
    (R_lo_num := 18619) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8881 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (8881 / 25 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2114 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2114 / 5 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((59219 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (59219 / 100 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((40959 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (40959 / 50 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22437 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (22437 / 20 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((15237 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (15237 / 10 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((41101 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (41101 / 20 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r6_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((55107 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (55107 / 20 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2773 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2773 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11647 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (11647 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12201 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (12201 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3189 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (3189 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((1331 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (1331 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((721 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (721 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15529 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (15529 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4462 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (4462 / 25 : ℚ))
    (R_lo_num := 831) (R_lo_den := 200)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((21243 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (21243 / 100 : ℚ))
    (R_lo_num := 46361) (R_lo_den := 10000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14877 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (14877 / 50 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((41159 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (41159 / 100 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((56367 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (56367 / 100 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((19139 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (19139 / 25 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20651 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (20651 / 20 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r7_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((6922 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (6922 / 5 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1726 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1726 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7249 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (7249 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1519 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1519 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((397 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (397 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((1657 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (1657 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2244 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (2244 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4833 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (4833 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10357 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (10357 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((11047 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (11047 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14949 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (14949 / 100 : ℚ))
    (R_lo_num := 1443) (R_lo_den := 250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1034 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1034 / 5 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28321 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (28321 / 100 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((7693 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (7693 / 20 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((51879 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (51879 / 100 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r8_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((69557 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (69557 / 100 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w5_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1229 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1229 / 100 : ℚ))
    (u0Num := 7) (u0Den := 64)
    (s2_lo_num := 11493) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w3_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((353 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (353 / 25 : ℚ))
    (u0Num := 5) (u0Den := 32)
    (s2_lo_num := 13197) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w7_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1609 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (1609 / 100 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 15037) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w1_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((1817 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (1817 / 100 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 16983) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w9_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((407 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (407 / 20 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 19019) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w5_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2261 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (2261 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 21133) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w11_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1247 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1247 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 23313) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w3_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1367 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (1367 / 50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 12777) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w13_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((149 / 5 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (149 / 5 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 27849) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w7_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((323 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (323 / 10 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 3019) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w15_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((697 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (697 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 16287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w2_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((749 / 20 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (749 / 20 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 17499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w17_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1002 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1002 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 18727) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w9_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2137 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (2137 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 19971) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_15_r9_w19_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4543 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (4543 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 42459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w5_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4297 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (4297 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w21_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1128 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1128 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w11_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4727 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4727 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w23_8 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2471 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2471 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w3_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5157 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5157 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w13_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5587 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5587 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w7_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6017 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6017 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w15_4 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3223 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3223 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w4_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((1719 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (1719 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w9_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1934 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1934 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_15_c1 (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w5_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1039 / 10 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1039 / 10 : ℚ))
    (R_lo_num := 3593) (R_lo_den := 500)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w11_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14229 / 100 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (14229 / 100 : ℚ))
    (R_lo_num := 44733) (R_lo_den := 5000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w6_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((9663 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (9663 / 50 : ℚ))
    (R_lo_num := 13923) (R_lo_den := 1250)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w13_2 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13033 / 50 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (13033 / 50 : ℚ))
    (R_lo_num := 8667) (R_lo_den := 625)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem directW_15_r9_w7_1 :
    ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((8737 / 25 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 15) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (8737 / 25 : ℚ))
    (R_lo_num := 34529) (R_lo_den := 2000)
    botGridOk_15_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w13_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10151 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (10151 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 27643) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w7_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((43999 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (43999 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 14977) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w15_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23729 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (23729 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 32309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w2_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((12744 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (12744 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 2169) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w17_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((54543 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (54543 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 9283) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r4_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11631 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (11631 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12401 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (12401 / 20 : ℚ))
    (R_lo_num := 24139) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((69219 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (69219 / 100 : ℚ))
    (R_lo_num := 64) (R_lo_den := 25)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38539 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (38539 / 50 : ℚ))
    (R_lo_num := 27149) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21408 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (21408 / 25 : ℚ))
    (R_lo_num := 28791) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23736 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (23736 / 25 : ℚ))
    (R_lo_num := 15267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((21013 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (21013 / 20 : ℚ))
    (R_lo_num := 32381) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12801 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (12801 / 10 : ℚ))
    (R_lo_num := 36419) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3101 / 2 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3101 / 2 : ℚ))
    (R_lo_num := 512) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9342 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (9342 / 5 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((11207 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (11207 / 5 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15948 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (15948 / 5 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((89657 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (89657 / 20 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((124749 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (124749 / 20 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((86071 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (86071 / 10 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((235891 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (235891 / 20 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((321333 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (321333 / 20 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r4_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((435491 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (435491 / 20 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w2_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((32387 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (32387 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 2169) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w17_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8663 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (8663 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 9283) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36947 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (36947 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r5_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3927 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (3927 / 10 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 526) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18361 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (18361 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38891 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (38891 / 100 : ℚ))
    (R_lo_num := 27149) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((43207 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (43207 / 100 : ℚ))
    (R_lo_num := 28791) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23953 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (23953 / 50 : ℚ))
    (R_lo_num := 15267) (R_lo_den := 5000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((13253 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (13253 / 25 : ℚ))
    (R_lo_num := 32381) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16148 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (16148 / 25 : ℚ))
    (R_lo_num := 36419) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39117 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (39117 / 50 : ℚ))
    (R_lo_num := 512) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((94273 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (94273 / 100 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((22619 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (22619 / 20 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32187 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (32187 / 20 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((22619 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (22619 / 10 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15736 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (15736 / 5 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((86857 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (86857 / 20 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((119023 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (119023 / 20 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((81067 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (81067 / 10 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r5_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43947 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (43947 / 4 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r6_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24949 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (24949 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 526) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2333 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2333 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24497 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (24497 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6416 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6416 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2683 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2683 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((27997 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (27997 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32591 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (32591 / 100 : ℚ))
    (R_lo_num := 36419) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((19737 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (19737 / 50 : ℚ))
    (R_lo_num := 512) (R_lo_den := 125)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((47567 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (47567 / 100 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((14266 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (14266 / 25 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16241 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (16241 / 20 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((11413 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (11413 / 10 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1588 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1588 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((8765 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (8765 / 4 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((12011 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (12011 / 4 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((20452 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (20452 / 5 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r6_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((110871 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (110871 / 20 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7411 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7411 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3891 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3891 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3261 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3261 / 20 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8523 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (8523 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((17787 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (17787 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19269 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (19269 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5188 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5188 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24001 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (24001 / 100 : ℚ))
    (R_lo_num := 46067) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((7198 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (7198 / 25 : ℚ))
    (R_lo_num := 5181) (R_lo_den := 1000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((40973 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (40973 / 100 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((28793 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (28793 / 50 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3205 / 4 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (3205 / 4 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((22113 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (22113 / 20 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15151 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (15151 / 10 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((41277 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (41277 / 20 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r7_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27971 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (27971 / 10 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9417 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (9417 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2472 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2472 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10359 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (10359 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1083 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1083 / 10 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((113 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (113 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6121 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6121 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3296 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (3296 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7063 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (7063 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((15067 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (15067 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10337 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (10337 / 50 : ℚ))
    (R_lo_num := 4096) (R_lo_den := 625)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((7264 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (7264 / 25 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((40429 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (40429 / 100 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((13947 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (13947 / 25 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((76447 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (76447 / 100 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((20827 / 20 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (20827 / 20 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r8_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14113 / 10 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (14113 / 10 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w5_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((873 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (873 / 50 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 2297) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w3_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1001 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (1001 / 50 : ℚ))
    (u0Num := 9) (u0Den := 64)
    (s2_lo_num := 13173) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w7_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2279 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (2279 / 100 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 937) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w1_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((643 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (643 / 25 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 4229) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w9_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2877 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (2877 / 100 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 757) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w5_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1597 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (1597 / 50 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 5253) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w11_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1761 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1761 / 50 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 11583) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w3_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1929 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (1929 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 203) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w13_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4203 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (4203 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 27643) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w7_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2277 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (2277 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 14977) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w15_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1228 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1228 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 32309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w2_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((1319 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (1319 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 2169) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w17_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2823 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (2823 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 9283) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w9_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6019 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (6019 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 39591) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_16_r9_w19_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3199 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (3199 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 526) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w5_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5983 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (5983 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w21_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3141 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3141 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w11_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6581 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6581 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w23_8 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((344 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (344 / 5 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w3_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7179 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7179 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w13_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3889 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3889 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w7_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2094 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2094 / 25 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w15_4 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4487 / 50 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (4487 / 50 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w4_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((9573 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (9573 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w9_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10769 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (10769 / 100 : ℚ))
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_16_c1 (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w5_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((733 / 5 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (733 / 5 : ℚ))
    (R_lo_num := 82897) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w11_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((20399 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (20399 / 100 : ℚ))
    (R_lo_num := 104857) (R_lo_den := 10000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w6_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((28149 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (28149 / 100 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w13_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((38573 / 100 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (38573 / 100 : ℚ))
    (R_lo_num := 41943) (R_lo_den := 2500)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w7_1 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((13136 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (13136 / 25 : ℚ))
    (R_lo_num := 26527) (R_lo_den := 1250)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

theorem directW_16_r9_w15_2 :
    ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17803 / 25 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 16) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (17803 / 25 : ℚ))
    (R_lo_num := 53687) (R_lo_den := 2000)
    botGridOk_16_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

inductive SchurWKind
  | directW
  | schurWJensen
  deriving DecidableEq, Repr

structure SchurWEntry where
  n : ℕ
  r : ℕ
  W_lo : ℚ
  H_val : ℚ
  kind : SchurWKind
  deriving DecidableEq, Repr

def schurWTable : List SchurWEntry := [
    ⟨6, 0, (13 / 8 : ℚ), (5197 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (7 / 4 : ℚ), (5597 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (15 / 8 : ℚ), (5997 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (2 : ℚ), (6397 / 50 : ℚ), .directW⟩,
    ⟨6, 0, (17 / 8 : ℚ), (3398 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (9 / 4 : ℚ), (3598 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (19 / 8 : ℚ), (3798 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (5 / 2 : ℚ), (3998 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (21 / 8 : ℚ), (4198 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (11 / 4 : ℚ), (4398 / 25 : ℚ), .directW⟩,
    ⟨6, 0, (23 / 8 : ℚ), (1839 / 10 : ℚ), .directW⟩,
    ⟨7, 0, (5 / 4 : ℚ), (799 / 5 : ℚ), .directW⟩,
    ⟨7, 0, (11 / 8 : ℚ), (8789 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (3 / 2 : ℚ), (9589 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (13 / 8 : ℚ), (5194 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (7 / 4 : ℚ), (11187 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (15 / 8 : ℚ), (5993 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (2 : ℚ), (2557 / 10 : ℚ), .directW⟩,
    ⟨7, 0, (17 / 8 : ℚ), (6792 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (9 / 4 : ℚ), (14383 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (19 / 8 : ℚ), (7591 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (5 / 2 : ℚ), (15981 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (21 / 8 : ℚ), (1678 / 5 : ℚ), .directW⟩,
    ⟨7, 0, (11 / 4 : ℚ), (17579 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (23 / 8 : ℚ), (18379 / 50 : ℚ), .directW⟩,
    ⟨7, 0, (3 : ℚ), (9589 / 25 : ℚ), .directW⟩,
    ⟨7, 0, (13 / 4 : ℚ), (10388 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (1 : ℚ), (2553 / 10 : ℚ), .directW⟩,
    ⟨8, 0, (9 / 8 : ℚ), (14361 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (5 / 4 : ℚ), (15957 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (11 / 8 : ℚ), (17553 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (3 / 2 : ℚ), (9574 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (13 / 8 : ℚ), (10372 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (7 / 4 : ℚ), (2234 / 5 : ℚ), .directW⟩,
    ⟨8, 0, (15 / 8 : ℚ), (11968 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (2 : ℚ), (25531 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (17 / 8 : ℚ), (27127 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (9 / 4 : ℚ), (28723 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (19 / 8 : ℚ), (30319 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (5 / 2 : ℚ), (15957 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (21 / 8 : ℚ), (3351 / 5 : ℚ), .directW⟩,
    ⟨8, 0, (11 / 4 : ℚ), (17553 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (23 / 8 : ℚ), (18351 / 25 : ℚ), .directW⟩,
    ⟨8, 0, (3 : ℚ), (38297 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (13 / 4 : ℚ), (41489 / 50 : ℚ), .directW⟩,
    ⟨8, 0, (7 / 2 : ℚ), (4468 / 5 : ℚ), .directW⟩,
    ⟨8, 0, (15 / 4 : ℚ), (23936 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (7 / 8 : ℚ), (8146 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (1 : ℚ), (1862 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (9 / 8 : ℚ), (10474 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (5 / 4 : ℚ), (931 / 2 : ℚ), .directW⟩,
    ⟨9, 0, (11 / 8 : ℚ), (25603 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (3 / 2 : ℚ), (2793 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (13 / 8 : ℚ), (15129 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (7 / 4 : ℚ), (6517 / 10 : ℚ), .directW⟩,
    ⟨9, 0, (15 / 8 : ℚ), (34913 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (2 : ℚ), (3724 / 5 : ℚ), .directW⟩,
    ⟨9, 0, (17 / 8 : ℚ), (19784 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (9 / 4 : ℚ), (41981 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (19 / 8 : ℚ), (22547 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (5 / 2 : ℚ), (24152 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (21 / 8 : ℚ), (51617 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (11 / 4 : ℚ), (55027 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (23 / 8 : ℚ), (58541 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (3 : ℚ), (31082 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (13 / 4 : ℚ), (34869 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (7 / 2 : ℚ), (38886 / 25 : ℚ), .directW⟩,
    ⟨9, 0, (15 / 4 : ℚ), (86291 / 50 : ℚ), .directW⟩,
    ⟨9, 0, (4 : ℚ), (95317 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (7 / 8 : ℚ), (449 : ℚ), .directW⟩,
    ⟨10, 0, (1 : ℚ), (13054 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (9 / 8 : ℚ), (29889 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (5 / 4 : ℚ), (33797 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (11 / 8 : ℚ), (3783 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (3 / 2 : ℚ), (840 : ℚ), .directW⟩,
    ⟨10, 0, (13 / 8 : ℚ), (46299 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (7 / 4 : ℚ), (25369 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (15 / 8 : ℚ), (55321 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (2 : ℚ), (60051 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (17 / 8 : ℚ), (64927 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (9 / 4 : ℚ), (69957 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (19 / 8 : ℚ), (15029 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (5 / 2 : ℚ), (80493 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (21 / 8 : ℚ), (43007 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (11 / 4 : ℚ), (91697 / 50 : ℚ), .directW⟩,
    ⟨10, 0, (23 / 8 : ℚ), (48776 / 25 : ℚ), .directW⟩,
    ⟨10, 0, (3 : ℚ), (10359 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (13 / 4 : ℚ), (11621 / 5 : ℚ), .directW⟩,
    ⟨10, 0, (7 / 2 : ℚ), (25919 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (15 / 4 : ℚ), (28759 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (4 : ℚ), (31767 / 10 : ℚ), .directW⟩,
    ⟨10, 0, (9 / 2 : ℚ), (7665 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (7 / 8 : ℚ), (597 : ℚ), .directW⟩,
    ⟨11, 0, (1 : ℚ), (3508 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (9 / 8 : ℚ), (40581 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (5 / 4 : ℚ), (9273 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (11 / 8 : ℚ), (52447 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (3 / 2 : ℚ), (29417 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (13 / 8 : ℚ), (65537 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (7 / 4 : ℚ), (72577 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (15 / 8 : ℚ), (15991 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (2 : ℚ), (43851 / 25 : ℚ), .directW⟩,
    ⟨11, 0, (17 / 8 : ℚ), (95817 / 50 : ℚ), .directW⟩,
    ⟨11, 0, (9 / 4 : ℚ), (4173 / 2 : ℚ), .directW⟩,
    ⟨11, 0, (19 / 8 : ℚ), (22647 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (5 / 2 : ℚ), (12257 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (21 / 8 : ℚ), (13233 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (11 / 4 : ℚ), (14256 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (23 / 8 : ℚ), (3065 : ℚ), .directW⟩,
    ⟨11, 0, (3 : ℚ), (16444 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (13 / 4 : ℚ), (37673 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (7 / 2 : ℚ), (42899 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (15 / 4 : ℚ), (48599 / 10 : ℚ), .directW⟩,
    ⟨11, 0, (4 : ℚ), (27407 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (9 / 2 : ℚ), (34473 / 5 : ℚ), .directW⟩,
    ⟨11, 0, (5 : ℚ), (85647 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (9 / 8 : ℚ), (5227 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (5 / 4 : ℚ), (11669 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (11 / 8 : ℚ), (264 : ℚ), .directW⟩,
    ⟨11, 2, (3 / 2 : ℚ), (5923 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (13 / 8 : ℚ), (32989 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (7 / 4 : ℚ), (9133 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (15 / 8 : ℚ), (20123 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (2 : ℚ), (22073 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (17 / 8 : ℚ), (48231 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (9 / 4 : ℚ), (26257 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (19 / 8 : ℚ), (570 : ℚ), .directW⟩,
    ⟨11, 2, (5 / 2 : ℚ), (30849 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (21 / 8 : ℚ), (66611 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (11 / 4 : ℚ), (71759 / 100 : ℚ), .directW⟩,
    ⟨11, 2, (23 / 8 : ℚ), (38571 / 50 : ℚ), .directW⟩,
    ⟨11, 2, (3 : ℚ), (3311 / 4 : ℚ), .directW⟩,
    ⟨11, 2, (13 / 4 : ℚ), (23704 / 25 : ℚ), .directW⟩,
    ⟨11, 2, (7 / 2 : ℚ), (10797 / 10 : ℚ), .directW⟩,
    ⟨11, 2, (15 / 4 : ℚ), (24463 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (4 : ℚ), (27591 / 20 : ℚ), .directW⟩,
    ⟨11, 2, (9 / 2 : ℚ), (6941 / 4 : ℚ), .directW⟩,
    ⟨11, 2, (5 : ℚ), (43111 / 20 : ℚ), .directW⟩,
    ⟨11, 3, (3 / 2 : ℚ), (156 : ℚ), .directW⟩,
    ⟨11, 3, (13 / 8 : ℚ), (169 : ℚ), .directW⟩,
    ⟨11, 3, (7 / 4 : ℚ), (18389 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (15 / 8 : ℚ), (10129 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (2 : ℚ), (22221 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (17 / 8 : ℚ), (24277 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (9 / 4 : ℚ), (26433 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (19 / 8 : ℚ), (28691 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (5 / 2 : ℚ), (7764 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (21 / 8 : ℚ), (33529 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (11 / 4 : ℚ), (36121 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (23 / 8 : ℚ), (3883 / 10 : ℚ), .directW⟩,
    ⟨11, 3, (3 : ℚ), (20833 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (13 / 4 : ℚ), (47727 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (7 / 2 : ℚ), (13587 / 25 : ℚ), .directW⟩,
    ⟨11, 3, (15 / 4 : ℚ), (61569 / 100 : ℚ), .directW⟩,
    ⟨11, 3, (4 : ℚ), (34721 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (9 / 2 : ℚ), (43673 / 50 : ℚ), .directW⟩,
    ⟨11, 3, (5 : ℚ), (1085 : ℚ), .directW⟩,
    ⟨11, 4, (2 : ℚ), (5937 / 50 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (17 / 8 : ℚ), (2543 / 20 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (9 / 4 : ℚ), (3391 / 25 : ℚ), .schurWJensen⟩,
    ⟨11, 4, (19 / 8 : ℚ), (7221 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (5 / 2 : ℚ), (3908 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (21 / 8 : ℚ), (16877 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (11 / 4 : ℚ), (9091 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (23 / 8 : ℚ), (3909 / 20 : ℚ), .directW⟩,
    ⟨11, 4, (3 : ℚ), (20973 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (13 / 4 : ℚ), (6006 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (7 / 2 : ℚ), (6839 / 25 : ℚ), .directW⟩,
    ⟨11, 4, (15 / 4 : ℚ), (30991 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (4 : ℚ), (17477 / 50 : ℚ), .directW⟩,
    ⟨11, 4, (9 / 2 : ℚ), (43967 / 100 : ℚ), .directW⟩,
    ⟨11, 4, (5 : ℚ), (54617 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (5 / 2 : ℚ), (8141 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (21 / 8 : ℚ), (2137 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (11 / 4 : ℚ), (2288 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (23 / 8 : ℚ), (4919 / 50 : ℚ), .directW⟩,
    ⟨11, 5, (3 : ℚ), (10557 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (13 / 4 : ℚ), (3023 / 25 : ℚ), .directW⟩,
    ⟨11, 5, (7 / 2 : ℚ), (1377 / 10 : ℚ), .directW⟩,
    ⟨11, 5, (15 / 4 : ℚ), (156 : ℚ), .directW⟩,
    ⟨11, 5, (4 : ℚ), (3519 / 20 : ℚ), .directW⟩,
    ⟨11, 5, (9 / 2 : ℚ), (22131 / 100 : ℚ), .directW⟩,
    ⟨11, 5, (5 : ℚ), (6873 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (5 / 2 : ℚ), (1139 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (21 / 8 : ℚ), (4783 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (11 / 4 : ℚ), (5011 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (23 / 8 : ℚ), (5239 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (3 : ℚ), (5467 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (13 / 4 : ℚ), (6087 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (7 / 2 : ℚ), (6931 / 100 : ℚ), .directW⟩,
    ⟨11, 6, (15 / 4 : ℚ), (1963 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (4 : ℚ), (2214 / 25 : ℚ), .directW⟩,
    ⟨11, 6, (9 / 2 : ℚ), (557 / 5 : ℚ), .directW⟩,
    ⟨11, 6, (5 : ℚ), (6919 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (5 / 2 : ℚ), (2549 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (21 / 8 : ℚ), (669 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (11 / 4 : ℚ), (701 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (23 / 8 : ℚ), (2931 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (3 : ℚ), (3059 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (13 / 4 : ℚ), (1657 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (7 / 2 : ℚ), (3569 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (15 / 4 : ℚ), (988 / 25 : ℚ), .directW⟩,
    ⟨11, 7, (4 : ℚ), (2229 / 50 : ℚ), .directW⟩,
    ⟨11, 7, (9 / 2 : ℚ), (5607 / 100 : ℚ), .directW⟩,
    ⟨11, 7, (5 : ℚ), (1393 / 20 : ℚ), .directW⟩,
    ⟨12, 0, (7 / 8 : ℚ), (19154 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (1 : ℚ), (22726 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (9 / 8 : ℚ), (26546 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (5 / 4 : ℚ), (12249 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (11 / 8 : ℚ), (69941 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (3 / 2 : ℚ), (39611 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (13 / 8 : ℚ), (44552 / 25 : ℚ), .directW⟩,
    ⟨12, 0, (7 / 4 : ℚ), (99621 / 50 : ℚ), .directW⟩,
    ⟨12, 0, (15 / 8 : ℚ), (11082 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (2 : ℚ), (4909 / 2 : ℚ), .directW⟩,
    ⟨12, 0, (17 / 8 : ℚ), (13538 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (9 / 4 : ℚ), (14882 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (19 / 8 : ℚ), (16309 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (5 / 2 : ℚ), (3565 : ℚ), .directW⟩,
    ⟨12, 0, (21 / 8 : ℚ), (19431 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (11 / 4 : ℚ), (21134 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (23 / 8 : ℚ), (45879 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (3 : ℚ), (24852 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (13 / 4 : ℚ), (29021 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (7 / 2 : ℚ), (33688 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (15 / 4 : ℚ), (38907 / 5 : ℚ), .directW⟩,
    ⟨12, 0, (4 : ℚ), (89467 / 10 : ℚ), .directW⟩,
    ⟨12, 0, (9 / 2 : ℚ), (11695 : ℚ), .directW⟩,
    ⟨12, 0, (5 : ℚ), (15098 : ℚ), .directW⟩,
    ⟨12, 0, (11 / 2 : ℚ), (96483 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (1 : ℚ), (24337 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (9 / 8 : ℚ), (1369 / 5 : ℚ), .directW⟩,
    ⟨12, 2, (5 / 4 : ℚ), (7659 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (11 / 8 : ℚ), (17493 / 50 : ℚ), .directW⟩,
    ⟨12, 2, (3 / 2 : ℚ), (9907 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (13 / 8 : ℚ), (44571 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (7 / 4 : ℚ), (12458 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (15 / 8 : ℚ), (11087 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (2 : ℚ), (61389 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (17 / 8 : ℚ), (67721 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (9 / 4 : ℚ), (18611 / 25 : ℚ), .directW⟩,
    ⟨12, 2, (19 / 8 : ℚ), (40791 / 50 : ℚ), .directW⟩,
    ⟨12, 2, (5 / 2 : ℚ), (89163 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (21 / 8 : ℚ), (97197 / 100 : ℚ), .directW⟩,
    ⟨12, 2, (11 / 4 : ℚ), (21143 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (23 / 8 : ℚ), (22949 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (3 : ℚ), (24863 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (13 / 4 : ℚ), (29033 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (7 / 2 : ℚ), (16851 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (15 / 4 : ℚ), (38923 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (4 : ℚ), (44753 / 20 : ℚ), .directW⟩,
    ⟨12, 2, (9 / 2 : ℚ), (2925 : ℚ), .directW⟩,
    ⟨12, 2, (5 : ℚ), (37761 / 10 : ℚ), .directW⟩,
    ⟨12, 2, (11 / 2 : ℚ), (19305 / 4 : ℚ), .directW⟩,
    ⟨12, 3, (11 / 8 : ℚ), (19349 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (3 / 2 : ℚ), (21249 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (13 / 8 : ℚ), (11597 / 50 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (7 / 4 : ℚ), (6294 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 3, (15 / 8 : ℚ), (27729 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (2 : ℚ), (7677 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (17 / 8 : ℚ), (1355 / 4 : ℚ), .directW⟩,
    ⟨12, 3, (9 / 4 : ℚ), (18619 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (19 / 8 : ℚ), (10202 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (5 / 2 : ℚ), (44601 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (21 / 8 : ℚ), (48619 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (11 / 4 : ℚ), (52881 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (23 / 8 : ℚ), (28699 / 50 : ℚ), .directW⟩,
    ⟨12, 3, (3 : ℚ), (15546 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (13 / 4 : ℚ), (18154 / 25 : ℚ), .directW⟩,
    ⟨12, 3, (7 / 2 : ℚ), (84293 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (15 / 4 : ℚ), (97351 / 100 : ℚ), .directW⟩,
    ⟨12, 3, (4 : ℚ), (11193 / 10 : ℚ), .directW⟩,
    ⟨12, 3, (9 / 2 : ℚ), (14631 / 10 : ℚ), .directW⟩,
    ⟨12, 3, (5 : ℚ), (37777 / 20 : ℚ), .directW⟩,
    ⟨12, 3, (11 / 2 : ℚ), (48283 / 20 : ℚ), .directW⟩,
    ⟨12, 4, (15 / 8 : ℚ), (3139 / 20 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (2 : ℚ), (675 / 4 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (17 / 8 : ℚ), (4517 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (9 / 4 : ℚ), (771 / 4 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (19 / 8 : ℚ), (20491 / 100 : ℚ), .schurWJensen⟩,
    ⟨12, 4, (5 / 2 : ℚ), (2231 / 10 : ℚ), .directW⟩,
    ⟨12, 4, (21 / 8 : ℚ), (1216 / 5 : ℚ), .directW⟩,
    ⟨12, 4, (11 / 4 : ℚ), (6613 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (23 / 8 : ℚ), (28711 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (3 : ℚ), (6221 / 20 : ℚ), .directW⟩,
    ⟨12, 4, (13 / 4 : ℚ), (36323 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (7 / 2 : ℚ), (8433 / 20 : ℚ), .directW⟩,
    ⟨12, 4, (15 / 4 : ℚ), (48697 / 100 : ℚ), .directW⟩,
    ⟨12, 4, (4 : ℚ), (5599 / 10 : ℚ), .directW⟩,
    ⟨12, 4, (9 / 2 : ℚ), (18297 / 25 : ℚ), .directW⟩,
    ⟨12, 4, (5 : ℚ), (18897 / 20 : ℚ), .directW⟩,
    ⟨12, 4, (11 / 2 : ℚ), (6038 / 5 : ℚ), .directW⟩,
    ⟨12, 5, (19 / 8 : ℚ), (2957 / 25 : ℚ), .schurWJensen⟩,
    ⟨12, 5, (5 / 2 : ℚ), (2926 / 25 : ℚ), .directW⟩,
    ⟨12, 5, (21 / 8 : ℚ), (12289 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (11 / 4 : ℚ), (13231 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (23 / 8 : ℚ), (7181 / 50 : ℚ), .directW⟩,
    ⟨12, 5, (3 : ℚ), (15559 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (13 / 4 : ℚ), (18169 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (7 / 2 : ℚ), (21091 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (15 / 4 : ℚ), (24359 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (4 : ℚ), (28007 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (9 / 2 : ℚ), (3661 / 10 : ℚ), .directW⟩,
    ⟨12, 5, (5 : ℚ), (47263 / 100 : ℚ), .directW⟩,
    ⟨12, 5, (11 / 2 : ℚ), (30203 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (5 / 2 : ℚ), (1689 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (21 / 8 : ℚ), (3547 / 50 : ℚ), .directW⟩,
    ⟨12, 6, (11 / 4 : ℚ), (7431 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (23 / 8 : ℚ), (7769 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (3 : ℚ), (8107 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (13 / 4 : ℚ), (2272 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (7 / 2 : ℚ), (211 / 2 : ℚ), .directW⟩,
    ⟨12, 6, (15 / 4 : ℚ), (3046 / 25 : ℚ), .directW⟩,
    ⟨12, 6, (4 : ℚ), (14009 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (9 / 2 : ℚ), (18313 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (5 : ℚ), (23641 / 100 : ℚ), .directW⟩,
    ⟨12, 6, (11 / 2 : ℚ), (7554 / 25 : ℚ), .directW⟩,
    ⟨12, 7, (5 / 2 : ℚ), (39 : ℚ), .directW⟩,
    ⟨12, 7, (21 / 8 : ℚ), (819 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (11 / 4 : ℚ), (429 / 10 : ℚ), .directW⟩,
    ⟨12, 7, (23 / 8 : ℚ), (897 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (3 : ℚ), (234 / 5 : ℚ), .directW⟩,
    ⟨12, 7, (13 / 4 : ℚ), (507 / 10 : ℚ), .directW⟩,
    ⟨12, 7, (7 / 2 : ℚ), (273 / 5 : ℚ), .directW⟩,
    ⟨12, 7, (15 / 4 : ℚ), (1219 / 20 : ℚ), .directW⟩,
    ⟨12, 7, (4 : ℚ), (7007 / 100 : ℚ), .directW⟩,
    ⟨12, 7, (9 / 2 : ℚ), (458 / 5 : ℚ), .directW⟩,
    ⟨12, 7, (5 : ℚ), (5913 / 50 : ℚ), .directW⟩,
    ⟨12, 7, (11 / 2 : ℚ), (7557 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (5 / 2 : ℚ), (2251 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (21 / 8 : ℚ), (2363 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (11 / 4 : ℚ), (619 / 25 : ℚ), .directW⟩,
    ⟨12, 8, (23 / 8 : ℚ), (2589 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (3 : ℚ), (2701 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (13 / 4 : ℚ), (1463 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (7 / 2 : ℚ), (3151 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (15 / 4 : ℚ), (3377 / 100 : ℚ), .directW⟩,
    ⟨12, 8, (4 : ℚ), (1801 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (9 / 2 : ℚ), (2291 / 50 : ℚ), .directW⟩,
    ⟨12, 8, (5 : ℚ), (1183 / 20 : ℚ), .directW⟩,
    ⟨12, 8, (11 / 2 : ℚ), (378 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (11 / 8 : ℚ), (12933 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (3 / 2 : ℚ), (28389 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (13 / 8 : ℚ), (3097 / 10 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (7 / 4 : ℚ), (33601 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 3, (15 / 8 : ℚ), (18581 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (2 : ℚ), (10336 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (17 / 8 : ℚ), (22907 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (9 / 4 : ℚ), (12648 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (19 / 8 : ℚ), (55697 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (5 / 2 : ℚ), (30573 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (21 / 8 : ℚ), (33481 / 50 : ℚ), .directW⟩,
    ⟨13, 3, (11 / 4 : ℚ), (73167 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (23 / 8 : ℚ), (19944 / 25 : ℚ), .directW⟩,
    ⟨13, 3, (3 : ℚ), (86823 / 100 : ℚ), .directW⟩,
    ⟨13, 3, (13 / 4 : ℚ), (10231 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (7 / 2 : ℚ), (23969 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (15 / 4 : ℚ), (6984 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (4 : ℚ), (32413 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (9 / 2 : ℚ), (21573 / 10 : ℚ), .directW⟩,
    ⟨13, 3, (5 : ℚ), (14181 / 5 : ℚ), .directW⟩,
    ⟨13, 3, (11 / 2 : ℚ), (73829 / 20 : ℚ), .directW⟩,
    ⟨13, 3, (6 : ℚ), (95297 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (7 / 4 : ℚ), (4986 / 25 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (15 / 8 : ℚ), (10767 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (2 : ℚ), (11573 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (17 / 8 : ℚ), (24781 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (9 / 4 : ℚ), (13217 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (19 / 8 : ℚ), (14051 / 50 : ℚ), .schurWJensen⟩,
    ⟨13, 4, (5 / 2 : ℚ), (30837 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (21 / 8 : ℚ), (3377 / 10 : ℚ), .directW⟩,
    ⟨13, 4, (11 / 4 : ℚ), (36899 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (23 / 8 : ℚ), (10058 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (3 : ℚ), (21893 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (13 / 4 : ℚ), (51597 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (7 / 2 : ℚ), (60441 / 100 : ℚ), .directW⟩,
    ⟨13, 4, (15 / 4 : ℚ), (17611 / 25 : ℚ), .directW⟩,
    ⟨13, 4, (4 : ℚ), (40867 / 50 : ℚ), .directW⟩,
    ⟨13, 4, (9 / 2 : ℚ), (21759 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (5 : ℚ), (28607 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (11 / 2 : ℚ), (37233 / 20 : ℚ), .directW⟩,
    ⟨13, 4, (6 : ℚ), (2403 : ℚ), .directW⟩,
    ⟨13, 5, (17 / 8 : ℚ), (14709 / 100 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (9 / 4 : ℚ), (1569 / 10 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (19 / 8 : ℚ), (834 / 5 : ℚ), .schurWJensen⟩,
    ⟨13, 5, (5 / 2 : ℚ), (649 / 4 : ℚ), .directW⟩,
    ⟨13, 5, (21 / 8 : ℚ), (4259 / 25 : ℚ), .directW⟩,
    ⟨13, 5, (11 / 4 : ℚ), (18609 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (23 / 8 : ℚ), (20289 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (3 : ℚ), (11041 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (13 / 4 : ℚ), (26021 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (7 / 2 : ℚ), (30481 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (15 / 4 : ℚ), (17763 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (4 : ℚ), (41219 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (9 / 2 : ℚ), (54867 / 100 : ℚ), .directW⟩,
    ⟨13, 5, (5 : ℚ), (14427 / 20 : ℚ), .directW⟩,
    ⟨13, 5, (11 / 2 : ℚ), (46943 / 50 : ℚ), .directW⟩,
    ⟨13, 5, (6 : ℚ), (24237 / 20 : ℚ), .directW⟩,
    ⟨13, 6, (5 / 2 : ℚ), (963 / 10 : ℚ), .directW⟩,
    ⟨13, 6, (21 / 8 : ℚ), (2528 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (11 / 4 : ℚ), (5297 / 50 : ℚ), .directW⟩,
    ⟨13, 6, (23 / 8 : ℚ), (443 / 4 : ℚ), .directW⟩,
    ⟨13, 6, (3 : ℚ), (11557 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (13 / 4 : ℚ), (13123 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (7 / 2 : ℚ), (3843 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (15 / 4 : ℚ), (4479 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (4 : ℚ), (20787 / 100 : ℚ), .directW⟩,
    ⟨13, 6, (9 / 2 : ℚ), (2767 / 10 : ℚ), .directW⟩,
    ⟨13, 6, (5 : ℚ), (18189 / 50 : ℚ), .directW⟩,
    ⟨13, 6, (11 / 2 : ℚ), (11837 / 25 : ℚ), .directW⟩,
    ⟨13, 6, (6 : ℚ), (15279 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (5 / 2 : ℚ), (1429 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (21 / 8 : ℚ), (3001 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (11 / 4 : ℚ), (1572 / 25 : ℚ), .directW⟩,
    ⟨13, 7, (23 / 8 : ℚ), (3287 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (3 : ℚ), (6859 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (13 / 4 : ℚ), (7431 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (7 / 2 : ℚ), (8003 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (15 / 4 : ℚ), (1807 / 20 : ℚ), .directW⟩,
    ⟨13, 7, (4 : ℚ), (10483 / 100 : ℚ), .directW⟩,
    ⟨13, 7, (9 / 2 : ℚ), (6977 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (5 : ℚ), (9173 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (11 / 2 : ℚ), (11939 / 50 : ℚ), .directW⟩,
    ⟨13, 7, (6 : ℚ), (15411 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (5 / 2 : ℚ), (3393 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (21 / 8 : ℚ), (1781 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (11 / 4 : ℚ), (933 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (23 / 8 : ℚ), (1951 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (3 : ℚ), (4071 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (13 / 4 : ℚ), (4411 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (7 / 2 : ℚ), (95 / 2 : ℚ), .directW⟩,
    ⟨13, 8, (15 / 4 : ℚ), (5089 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (4 : ℚ), (5429 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (9 / 2 : ℚ), (7037 / 100 : ℚ), .directW⟩,
    ⟨13, 8, (5 : ℚ), (2313 / 25 : ℚ), .directW⟩,
    ⟨13, 8, (11 / 2 : ℚ), (6021 / 50 : ℚ), .directW⟩,
    ⟨13, 8, (6 : ℚ), (3886 / 25 : ℚ), .directW⟩,
    ⟨14, 3, (11 / 8 : ℚ), (3369 / 10 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (3 / 2 : ℚ), (18477 / 50 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (13 / 8 : ℚ), (10073 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (7 / 4 : ℚ), (10924 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 3, (15 / 8 : ℚ), (47869 / 100 : ℚ), .directW⟩,
    ⟨14, 3, (2 : ℚ), (13429 / 25 : ℚ), .directW⟩,
    ⟨14, 3, (17 / 8 : ℚ), (3002 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (9 / 4 : ℚ), (33439 / 50 : ℚ), .directW⟩,
    ⟨14, 3, (19 / 8 : ℚ), (74263 / 100 : ℚ), .directW⟩,
    ⟨14, 3, (5 / 2 : ℚ), (20559 / 25 : ℚ), .directW⟩,
    ⟨14, 3, (21 / 8 : ℚ), (45417 / 50 : ℚ), .directW⟩,
    ⟨14, 3, (11 / 4 : ℚ), (20021 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (23 / 8 : ℚ), (22019 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (3 : ℚ), (24171 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (13 / 4 : ℚ), (1449 : ℚ), .directW⟩,
    ⟨14, 3, (7 / 2 : ℚ), (34539 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (15 / 4 : ℚ), (40953 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (4 : ℚ), (12086 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (9 / 2 : ℚ), (66611 / 20 : ℚ), .directW⟩,
    ⟨14, 3, (5 : ℚ), (18129 / 4 : ℚ), .directW⟩,
    ⟨14, 3, (11 / 2 : ℚ), (6106 : ℚ), .directW⟩,
    ⟨14, 3, (6 : ℚ), (40791 / 5 : ℚ), .directW⟩,
    ⟨14, 3, (13 / 2 : ℚ), (216487 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (7 / 4 : ℚ), (6648 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (15 / 8 : ℚ), (28703 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (2 : ℚ), (6169 / 20 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (17 / 8 : ℚ), (33017 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (9 / 4 : ℚ), (8804 / 25 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (19 / 8 : ℚ), (37437 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 4, (5 / 2 : ℚ), (41133 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (21 / 8 : ℚ), (22717 / 50 : ℚ), .directW⟩,
    ⟨14, 4, (11 / 4 : ℚ), (50073 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (23 / 8 : ℚ), (5507 / 10 : ℚ), .directW⟩,
    ⟨14, 4, (3 : ℚ), (15113 / 25 : ℚ), .directW⟩,
    ⟨14, 4, (13 / 4 : ℚ), (72477 / 100 : ℚ), .directW⟩,
    ⟨14, 4, (7 / 2 : ℚ), (4319 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (15 / 4 : ℚ), (5121 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (4 : ℚ), (24181 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (9 / 2 : ℚ), (16659 / 10 : ℚ), .directW⟩,
    ⟨14, 4, (5 : ℚ), (45339 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (11 / 2 : ℚ), (61083 / 20 : ℚ), .directW⟩,
    ⟨14, 4, (6 : ℚ), (20403 / 5 : ℚ), .directW⟩,
    ⟨14, 4, (13 / 2 : ℚ), (27071 / 5 : ℚ), .directW⟩,
    ⟨14, 5, (9 / 4 : ℚ), (21431 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (19 / 8 : ℚ), (22783 / 100 : ℚ), .schurWJensen⟩,
    ⟨14, 5, (5 / 2 : ℚ), (4367 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (21 / 8 : ℚ), (11463 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (11 / 4 : ℚ), (12523 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (23 / 8 : ℚ), (5509 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (3 : ℚ), (30237 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (13 / 4 : ℚ), (9063 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (7 / 2 : ℚ), (21603 / 50 : ℚ), .directW⟩,
    ⟨14, 5, (15 / 4 : ℚ), (5123 / 10 : ℚ), .directW⟩,
    ⟨14, 5, (4 : ℚ), (15119 / 25 : ℚ), .directW⟩,
    ⟨14, 5, (9 / 2 : ℚ), (83327 / 100 : ℚ), .directW⟩,
    ⟨14, 5, (5 : ℚ), (11339 / 10 : ℚ), .directW⟩,
    ⟨14, 5, (11 / 2 : ℚ), (30553 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (6 : ℚ), (40821 / 20 : ℚ), .directW⟩,
    ⟨14, 5, (13 / 2 : ℚ), (27081 / 10 : ℚ), .directW⟩,
    ⟨14, 6, (5 / 2 : ℚ), (3322 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (21 / 8 : ℚ), (3488 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (11 / 4 : ℚ), (3654 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (23 / 8 : ℚ), (15281 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (3 : ℚ), (3189 / 20 : ℚ), .directW⟩,
    ⟨14, 6, (13 / 4 : ℚ), (4533 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (7 / 2 : ℚ), (21611 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (15 / 4 : ℚ), (6406 / 25 : ℚ), .directW⟩,
    ⟨14, 6, (4 : ℚ), (30249 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (9 / 2 : ℚ), (41679 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (5 : ℚ), (56717 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (11 / 2 : ℚ), (76411 / 100 : ℚ), .directW⟩,
    ⟨14, 6, (6 : ℚ), (10209 / 10 : ℚ), .directW⟩,
    ⟨14, 6, (13 / 2 : ℚ), (27091 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (5 / 2 : ℚ), (4043 / 50 : ℚ), .directW⟩,
    ⟨14, 7, (21 / 8 : ℚ), (8491 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (11 / 4 : ℚ), (1779 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (23 / 8 : ℚ), (9299 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (3 : ℚ), (2426 / 25 : ℚ), .directW⟩,
    ⟨14, 7, (13 / 4 : ℚ), (2628 / 25 : ℚ), .directW⟩,
    ⟨14, 7, (7 / 2 : ℚ), (11321 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (15 / 4 : ℚ), (12817 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (4 : ℚ), (1513 / 10 : ℚ), .directW⟩,
    ⟨14, 7, (9 / 2 : ℚ), (20847 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (5 : ℚ), (28369 / 100 : ℚ), .directW⟩,
    ⟨14, 7, (11 / 2 : ℚ), (1911 / 5 : ℚ), .directW⟩,
    ⟨14, 7, (6 : ℚ), (10213 / 20 : ℚ), .directW⟩,
    ⟨14, 7, (13 / 2 : ℚ), (33877 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (5 / 2 : ℚ), (4921 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (21 / 8 : ℚ), (5167 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (11 / 4 : ℚ), (5413 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (23 / 8 : ℚ), (5659 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (3 : ℚ), (1181 / 20 : ℚ), .directW⟩,
    ⟨14, 8, (13 / 4 : ℚ), (6397 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (7 / 2 : ℚ), (6889 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (15 / 4 : ℚ), (7381 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (4 : ℚ), (3937 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (9 / 2 : ℚ), (10427 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (5 : ℚ), (1419 / 10 : ℚ), .directW⟩,
    ⟨14, 8, (11 / 2 : ℚ), (19117 / 100 : ℚ), .directW⟩,
    ⟨14, 8, (6 : ℚ), (12771 / 50 : ℚ), .directW⟩,
    ⟨14, 8, (13 / 2 : ℚ), (33889 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (5 / 2 : ℚ), (1497 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (21 / 8 : ℚ), (786 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (11 / 4 : ℚ), (1647 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (23 / 8 : ℚ), (861 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (3 : ℚ), (3593 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (13 / 4 : ℚ), (3893 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (7 / 2 : ℚ), (1048 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (15 / 4 : ℚ), (1123 / 25 : ℚ), .directW⟩,
    ⟨14, 9, (4 : ℚ), (4791 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (9 / 2 : ℚ), (539 / 10 : ℚ), .directW⟩,
    ⟨14, 9, (5 : ℚ), (7097 / 100 : ℚ), .directW⟩,
    ⟨14, 9, (11 / 2 : ℚ), (4781 / 50 : ℚ), .directW⟩,
    ⟨14, 9, (6 : ℚ), (511 / 4 : ℚ), .directW⟩,
    ⟨14, 9, (13 / 2 : ℚ), (16951 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (7 / 4 : ℚ), (34571 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (15 / 8 : ℚ), (18651 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (2 : ℚ), (40077 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (17 / 8 : ℚ), (4289 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (9 / 4 : ℚ), (45739 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 4, (19 / 8 : ℚ), (9757 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (5 / 2 : ℚ), (10849 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (21 / 8 : ℚ), (30081 / 50 : ℚ), .directW⟩,
    ⟨15, 4, (11 / 4 : ℚ), (66577 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (23 / 8 : ℚ), (18381 / 25 : ℚ), .directW⟩,
    ⟨15, 4, (3 : ℚ), (81039 / 100 : ℚ), .directW⟩,
    ⟨15, 4, (13 / 4 : ℚ), (4898 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (7 / 2 : ℚ), (11771 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (15 / 4 : ℚ), (7036 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (4 : ℚ), (8374 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (9 / 2 : ℚ), (11729 / 5 : ℚ), .directW⟩,
    ⟨15, 4, (5 : ℚ), (3245 : ℚ), .directW⟩,
    ⟨15, 4, (11 / 2 : ℚ), (88881 / 20 : ℚ), .directW⟩,
    ⟨15, 4, (6 : ℚ), (24143 / 4 : ℚ), .directW⟩,
    ⟨15, 4, (13 / 2 : ℚ), (81407 / 10 : ℚ), .directW⟩,
    ⟨15, 4, (7 : ℚ), (109147 / 10 : ℚ), .directW⟩,
    ⟨15, 5, (17 / 8 : ℚ), (26697 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (9 / 4 : ℚ), (28471 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (19 / 8 : ℚ), (6053 / 20 : ℚ), .schurWJensen⟩,
    ⟨15, 5, (5 / 2 : ℚ), (7157 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (21 / 8 : ℚ), (7557 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (11 / 4 : ℚ), (669 / 2 : ℚ), .directW⟩,
    ⟨15, 5, (23 / 8 : ℚ), (36941 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (3 : ℚ), (40717 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (13 / 4 : ℚ), (49219 / 100 : ℚ), .directW⟩,
    ⟨15, 5, (7 / 2 : ℚ), (29571 / 50 : ℚ), .directW⟩,
    ⟨15, 5, (15 / 4 : ℚ), (17676 / 25 : ℚ), .directW⟩,
    ⟨15, 5, (4 : ℚ), (1683 / 2 : ℚ), .directW⟩,
    ⟨15, 5, (9 / 2 : ℚ), (5893 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (5 : ℚ), (8152 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (11 / 2 : ℚ), (44657 / 20 : ℚ), .directW⟩,
    ⟨15, 5, (6 : ℚ), (15163 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (13 / 2 : ℚ), (20451 / 5 : ℚ), .directW⟩,
    ⟨15, 5, (7 : ℚ), (109679 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (5 / 2 : ℚ), (891 / 5 : ℚ), .directW⟩,
    ⟨15, 6, (21 / 8 : ℚ), (18711 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (11 / 4 : ℚ), (9801 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (23 / 8 : ℚ), (20493 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (3 : ℚ), (5346 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (13 / 4 : ℚ), (24729 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (7 / 2 : ℚ), (5943 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (15 / 4 : ℚ), (8881 / 25 : ℚ), .directW⟩,
    ⟨15, 6, (4 : ℚ), (2114 / 5 : ℚ), .directW⟩,
    ⟨15, 6, (9 / 2 : ℚ), (59219 / 100 : ℚ), .directW⟩,
    ⟨15, 6, (5 : ℚ), (40959 / 50 : ℚ), .directW⟩,
    ⟨15, 6, (11 / 2 : ℚ), (22437 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (6 : ℚ), (15237 / 10 : ℚ), .directW⟩,
    ⟨15, 6, (13 / 2 : ℚ), (41101 / 20 : ℚ), .directW⟩,
    ⟨15, 6, (7 : ℚ), (55107 / 20 : ℚ), .directW⟩,
    ⟨15, 7, (5 / 2 : ℚ), (2773 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (21 / 8 : ℚ), (11647 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (11 / 4 : ℚ), (12201 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (23 / 8 : ℚ), (3189 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (3 : ℚ), (1331 / 10 : ℚ), .directW⟩,
    ⟨15, 7, (13 / 4 : ℚ), (721 / 5 : ℚ), .directW⟩,
    ⟨15, 7, (7 / 2 : ℚ), (15529 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (15 / 4 : ℚ), (4462 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (4 : ℚ), (21243 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (9 / 2 : ℚ), (14877 / 50 : ℚ), .directW⟩,
    ⟨15, 7, (5 : ℚ), (41159 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (11 / 2 : ℚ), (56367 / 100 : ℚ), .directW⟩,
    ⟨15, 7, (6 : ℚ), (19139 / 25 : ℚ), .directW⟩,
    ⟨15, 7, (13 / 2 : ℚ), (20651 / 20 : ℚ), .directW⟩,
    ⟨15, 7, (7 : ℚ), (6922 / 5 : ℚ), .directW⟩,
    ⟨15, 8, (5 / 2 : ℚ), (1726 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (21 / 8 : ℚ), (7249 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (11 / 4 : ℚ), (1519 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (23 / 8 : ℚ), (397 / 5 : ℚ), .directW⟩,
    ⟨15, 8, (3 : ℚ), (1657 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (13 / 4 : ℚ), (2244 / 25 : ℚ), .directW⟩,
    ⟨15, 8, (7 / 2 : ℚ), (4833 / 50 : ℚ), .directW⟩,
    ⟨15, 8, (15 / 4 : ℚ), (10357 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (4 : ℚ), (11047 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (9 / 2 : ℚ), (14949 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (5 : ℚ), (1034 / 5 : ℚ), .directW⟩,
    ⟨15, 8, (11 / 2 : ℚ), (28321 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (6 : ℚ), (7693 / 20 : ℚ), .directW⟩,
    ⟨15, 8, (13 / 2 : ℚ), (51879 / 100 : ℚ), .directW⟩,
    ⟨15, 8, (7 : ℚ), (69557 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (5 / 8 : ℚ), (1229 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (3 / 4 : ℚ), (353 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (7 / 8 : ℚ), (1609 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (1 : ℚ), (1817 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (9 / 8 : ℚ), (407 / 20 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (5 / 4 : ℚ), (2261 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (11 / 8 : ℚ), (1247 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (3 / 2 : ℚ), (1367 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (13 / 8 : ℚ), (149 / 5 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (7 / 4 : ℚ), (323 / 10 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (15 / 8 : ℚ), (697 / 20 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (2 : ℚ), (749 / 20 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (17 / 8 : ℚ), (1002 / 25 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (9 / 4 : ℚ), (2137 / 50 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (19 / 8 : ℚ), (4543 / 100 : ℚ), .schurWJensen⟩,
    ⟨15, 9, (5 / 2 : ℚ), (4297 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (21 / 8 : ℚ), (1128 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (11 / 4 : ℚ), (4727 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (23 / 8 : ℚ), (2471 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (3 : ℚ), (5157 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (13 / 4 : ℚ), (5587 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (7 / 2 : ℚ), (6017 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (15 / 4 : ℚ), (3223 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (4 : ℚ), (1719 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (9 / 2 : ℚ), (1934 / 25 : ℚ), .directW⟩,
    ⟨15, 9, (5 : ℚ), (1039 / 10 : ℚ), .directW⟩,
    ⟨15, 9, (11 / 2 : ℚ), (14229 / 100 : ℚ), .directW⟩,
    ⟨15, 9, (6 : ℚ), (9663 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (13 / 2 : ℚ), (13033 / 50 : ℚ), .directW⟩,
    ⟨15, 9, (7 : ℚ), (8737 / 25 : ℚ), .directW⟩,
    ⟨16, 4, (13 / 8 : ℚ), (10151 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (7 / 4 : ℚ), (43999 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (15 / 8 : ℚ), (23729 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (2 : ℚ), (12744 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (17 / 8 : ℚ), (54543 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (9 / 4 : ℚ), (11631 / 20 : ℚ), .schurWJensen⟩,
    ⟨16, 4, (19 / 8 : ℚ), (12401 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (5 / 2 : ℚ), (69219 / 100 : ℚ), .directW⟩,
    ⟨16, 4, (21 / 8 : ℚ), (38539 / 50 : ℚ), .directW⟩,
    ⟨16, 4, (11 / 4 : ℚ), (21408 / 25 : ℚ), .directW⟩,
    ⟨16, 4, (23 / 8 : ℚ), (23736 / 25 : ℚ), .directW⟩,
    ⟨16, 4, (3 : ℚ), (21013 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (13 / 4 : ℚ), (12801 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (7 / 2 : ℚ), (3101 / 2 : ℚ), .directW⟩,
    ⟨16, 4, (15 / 4 : ℚ), (9342 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (4 : ℚ), (11207 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (9 / 2 : ℚ), (15948 / 5 : ℚ), .directW⟩,
    ⟨16, 4, (5 : ℚ), (89657 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (11 / 2 : ℚ), (124749 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (6 : ℚ), (86071 / 10 : ℚ), .directW⟩,
    ⟨16, 4, (13 / 2 : ℚ), (235891 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (7 : ℚ), (321333 / 20 : ℚ), .directW⟩,
    ⟨16, 4, (15 / 2 : ℚ), (435491 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (2 : ℚ), (32387 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (17 / 8 : ℚ), (8663 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (9 / 4 : ℚ), (36947 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (19 / 8 : ℚ), (3927 / 10 : ℚ), .schurWJensen⟩,
    ⟨16, 5, (5 / 2 : ℚ), (18361 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (21 / 8 : ℚ), (38891 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (11 / 4 : ℚ), (43207 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (23 / 8 : ℚ), (23953 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (3 : ℚ), (13253 / 25 : ℚ), .directW⟩,
    ⟨16, 5, (13 / 4 : ℚ), (16148 / 25 : ℚ), .directW⟩,
    ⟨16, 5, (7 / 2 : ℚ), (39117 / 50 : ℚ), .directW⟩,
    ⟨16, 5, (15 / 4 : ℚ), (94273 / 100 : ℚ), .directW⟩,
    ⟨16, 5, (4 : ℚ), (22619 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (9 / 2 : ℚ), (32187 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (5 : ℚ), (22619 / 10 : ℚ), .directW⟩,
    ⟨16, 5, (11 / 2 : ℚ), (15736 / 5 : ℚ), .directW⟩,
    ⟨16, 5, (6 : ℚ), (86857 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (13 / 2 : ℚ), (119023 / 20 : ℚ), .directW⟩,
    ⟨16, 5, (7 : ℚ), (81067 / 10 : ℚ), .directW⟩,
    ⟨16, 5, (15 / 2 : ℚ), (43947 / 4 : ℚ), .directW⟩,
    ⟨16, 6, (19 / 8 : ℚ), (24949 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 6, (5 / 2 : ℚ), (2333 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (21 / 8 : ℚ), (24497 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (11 / 4 : ℚ), (6416 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (23 / 8 : ℚ), (2683 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (3 : ℚ), (27997 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (13 / 4 : ℚ), (32591 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (7 / 2 : ℚ), (19737 / 50 : ℚ), .directW⟩,
    ⟨16, 6, (15 / 4 : ℚ), (47567 / 100 : ℚ), .directW⟩,
    ⟨16, 6, (4 : ℚ), (14266 / 25 : ℚ), .directW⟩,
    ⟨16, 6, (9 / 2 : ℚ), (16241 / 20 : ℚ), .directW⟩,
    ⟨16, 6, (5 : ℚ), (11413 / 10 : ℚ), .directW⟩,
    ⟨16, 6, (11 / 2 : ℚ), (1588 : ℚ), .directW⟩,
    ⟨16, 6, (6 : ℚ), (8765 / 4 : ℚ), .directW⟩,
    ⟨16, 6, (13 / 2 : ℚ), (12011 / 4 : ℚ), .directW⟩,
    ⟨16, 6, (7 : ℚ), (20452 / 5 : ℚ), .directW⟩,
    ⟨16, 6, (15 / 2 : ℚ), (110871 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (5 / 2 : ℚ), (7411 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (21 / 8 : ℚ), (3891 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (11 / 4 : ℚ), (3261 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (23 / 8 : ℚ), (8523 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (3 : ℚ), (17787 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (13 / 4 : ℚ), (19269 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (7 / 2 : ℚ), (5188 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (15 / 4 : ℚ), (24001 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (4 : ℚ), (7198 / 25 : ℚ), .directW⟩,
    ⟨16, 7, (9 / 2 : ℚ), (40973 / 100 : ℚ), .directW⟩,
    ⟨16, 7, (5 : ℚ), (28793 / 50 : ℚ), .directW⟩,
    ⟨16, 7, (11 / 2 : ℚ), (3205 / 4 : ℚ), .directW⟩,
    ⟨16, 7, (6 : ℚ), (22113 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (13 / 2 : ℚ), (15151 / 10 : ℚ), .directW⟩,
    ⟨16, 7, (7 : ℚ), (41277 / 20 : ℚ), .directW⟩,
    ⟨16, 7, (15 / 2 : ℚ), (27971 / 10 : ℚ), .directW⟩,
    ⟨16, 8, (5 / 2 : ℚ), (9417 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (21 / 8 : ℚ), (2472 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (11 / 4 : ℚ), (10359 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (23 / 8 : ℚ), (1083 / 10 : ℚ), .directW⟩,
    ⟨16, 8, (3 : ℚ), (113 : ℚ), .directW⟩,
    ⟨16, 8, (13 / 4 : ℚ), (6121 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (7 / 2 : ℚ), (3296 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (15 / 4 : ℚ), (7063 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (4 : ℚ), (15067 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (9 / 2 : ℚ), (10337 / 50 : ℚ), .directW⟩,
    ⟨16, 8, (5 : ℚ), (7264 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (11 / 2 : ℚ), (40429 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (6 : ℚ), (13947 / 25 : ℚ), .directW⟩,
    ⟨16, 8, (13 / 2 : ℚ), (76447 / 100 : ℚ), .directW⟩,
    ⟨16, 8, (7 : ℚ), (20827 / 20 : ℚ), .directW⟩,
    ⟨16, 8, (15 / 2 : ℚ), (14113 / 10 : ℚ), .directW⟩,
    ⟨16, 9, (5 / 8 : ℚ), (873 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (3 / 4 : ℚ), (1001 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (7 / 8 : ℚ), (2279 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (1 : ℚ), (643 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (9 / 8 : ℚ), (2877 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (5 / 4 : ℚ), (1597 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (11 / 8 : ℚ), (1761 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (3 / 2 : ℚ), (1929 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (13 / 8 : ℚ), (4203 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (7 / 4 : ℚ), (2277 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (15 / 8 : ℚ), (1228 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (2 : ℚ), (1319 / 25 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (17 / 8 : ℚ), (2823 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (9 / 4 : ℚ), (6019 / 100 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (19 / 8 : ℚ), (3199 / 50 : ℚ), .schurWJensen⟩,
    ⟨16, 9, (5 / 2 : ℚ), (5983 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (21 / 8 : ℚ), (3141 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (11 / 4 : ℚ), (6581 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (23 / 8 : ℚ), (344 / 5 : ℚ), .directW⟩,
    ⟨16, 9, (3 : ℚ), (7179 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (13 / 4 : ℚ), (3889 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (7 / 2 : ℚ), (2094 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (15 / 4 : ℚ), (4487 / 50 : ℚ), .directW⟩,
    ⟨16, 9, (4 : ℚ), (9573 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (9 / 2 : ℚ), (10769 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (5 : ℚ), (733 / 5 : ℚ), .directW⟩,
    ⟨16, 9, (11 / 2 : ℚ), (20399 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (6 : ℚ), (28149 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (13 / 2 : ℚ), (38573 / 100 : ℚ), .directW⟩,
    ⟨16, 9, (7 : ℚ), (13136 / 25 : ℚ), .directW⟩,
    ⟨16, 9, (15 / 2 : ℚ), (17803 / 25 : ℚ), .directW⟩
  ]

def bestSchurWEntry (n r : ℕ) (W_lo : ℚ) : Option SchurWEntry :=
  (schurWTable.filter (fun e => decide (e.n = n ∧ e.r = r ∧ e.W_lo ≤ W_lo))).foldl
    (fun acc e => match acc with | none => some e | some b => if b.H_val ≤ e.H_val then some e else some b)
    none

def bestSchurWH (n r : ℕ) (W_lo : ℚ) : ℚ :=
  match bestSchurWEntry n r W_lo with
  | none => 0
  | some e => e.H_val

end LookupInterface

end LonelyRunner.SchurShapeWCertsLow
