module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 18..18)

Generated deterministically by `tools/wbounds` (`lr-wbounds schur-w`).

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

def botGrid_18_c1 : List GridPt := [
    ⟨23, 1024, 1, 2, 1, 1⟩,
    ⟨17, 512, 1, 2, 1, 1⟩,
    ⟨163, 4096, 1, 2, 1, 1⟩,
    ⟨91, 2048, 1, 2, 1, 1⟩,
    ⟨195, 4096, 1, 2, 1, 1⟩,
    ⟨205, 4096, 1, 2, 1, 1⟩,
    ⟨213, 4096, 1, 2, 1, 1⟩,
    ⟨55, 1024, 1, 2, 1, 1⟩,
    ⟨113, 2048, 1, 2, 1, 1⟩,
    ⟨231, 4096, 1, 2, 1, 1⟩,
    ⟨235, 4096, 1, 2, 1, 1⟩,
    ⟨239, 4096, 1, 2, 1, 1⟩,
    ⟨121, 2048, 1, 2, 1, 1⟩,
    ⟨245, 4096, 1, 2, 1, 1⟩,
    ⟨31, 512, 1, 2, 1, 1⟩,
    ⟨125, 2048, 1, 2, 1, 1⟩,
    ⟨253, 4096, 1, 2, 1, 1⟩,
    ⟨255, 4096, 1, 2, 1, 1⟩,
    ⟨257, 4096, 1, 2, 1, 1⟩,
    ⟨259, 4096, 1, 2, 1, 1⟩,
    ⟨261, 4096, 1, 2, 1, 1⟩,
    ⟨131, 2048, 1, 2, 1, 1⟩,
    ⟨33, 512, 1, 2, 1, 1⟩,
    ⟨133, 2048, 1, 2, 1, 1⟩,
    ⟨67, 1024, 1, 2, 1, 1⟩,
    ⟨269, 4096, 1, 2, 1, 1⟩,
    ⟨271, 4096, 1, 2, 1, 1⟩,
    ⟨17, 256, 1, 2, 1, 1⟩,
    ⟨137, 2048, 1, 2, 1, 1⟩,
    ⟨275, 4096, 1, 2, 1, 1⟩,
    ⟨277, 4096, 1, 2, 1, 1⟩,
    ⟨139, 2048, 1, 2, 1, 1⟩,
    ⟨35, 512, 1, 2, 1, 1⟩,
    ⟨141, 2048, 1, 2, 1, 1⟩,
    ⟨283, 4096, 1, 2, 1, 1⟩,
    ⟨285, 4096, 1, 2, 1, 1⟩,
    ⟨287, 4096, 1, 2, 1, 1⟩,
    ⟨9, 128, 1, 2, 1, 1⟩,
    ⟨145, 2048, 1, 2, 1, 1⟩,
    ⟨73, 1024, 1, 2, 1, 1⟩,
    ⟨147, 2048, 1, 2, 1, 1⟩,
    ⟨297, 4096, 1, 2, 1, 1⟩,
    ⟨299, 4096, 1, 2, 1, 1⟩,
    ⟨301, 4096, 1, 2, 1, 1⟩,
    ⟨19, 256, 1, 2, 1, 1⟩,
    ⟨307, 4096, 1, 2, 1, 1⟩,
    ⟨155, 2048, 1, 2, 1, 1⟩,
    ⟨157, 2048, 1, 2, 1, 1⟩,
    ⟨159, 2048, 1, 2, 1, 1⟩,
    ⟨161, 2048, 1, 2, 1, 1⟩,
    ⟨327, 4096, 1, 2, 1, 1⟩,
    ⟨333, 4096, 1, 2, 1, 1⟩,
    ⟨85, 1024, 1, 2, 1, 1⟩,
    ⟨349, 4096, 1, 2, 1, 1⟩,
    ⟨359, 4096, 1, 2, 1, 1⟩,
    ⟨93, 1024, 1, 2, 1, 1⟩,
    ⟨389, 4096, 1, 2, 1, 1⟩,
    ⟨103, 1024, 1, 2, 1, 1⟩,
    ⟨445, 4096, 1, 2, 1, 1⟩,
    ⟨31, 256, 1, 2, 1, 1⟩,
    ⟨73, 512, 1, 2, 1, 1⟩,
    ⟨191, 1024, 1, 2, 1, 1⟩,
    ⟨1271, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_18_c1 : checkBotGridOk 18 1 1 3809 2500 botGrid_18_c1 = true := by
  decide +kernel

def botGrid_18_copt : List GridPt := [
    ⟨47, 2048, 3, 4000, 50021, 50000⟩,
    ⟨35, 1024, 1, 800, 10007, 10000⟩,
    ⟨21, 512, 7, 4000, 3128, 3125⟩,
    ⟨187, 4096, 1, 500, 10011, 10000⟩,
    ⟨101, 2048, 9, 4000, 25031, 25000⟩,
    ⟨213, 4096, 1, 400, 50069, 50000⟩,
    ⟨111, 2048, 11, 4000, 12519, 12500⟩,
    ⟨229, 4096, 3, 1000, 50083, 50000⟩,
    ⟨235, 4096, 3, 1000, 50083, 50000⟩,
    ⟨241, 4096, 13, 4000, 5009, 5000⟩,
    ⟨245, 4096, 13, 4000, 5009, 5000⟩,
    ⟨249, 4096, 7, 2000, 50097, 50000⟩,
    ⟨253, 4096, 7, 2000, 50097, 50000⟩,
    ⟨257, 4096, 3, 800, 50103, 50000⟩,
    ⟨65, 1024, 3, 800, 50103, 50000⟩,
    ⟨263, 4096, 3, 800, 50103, 50000⟩,
    ⟨133, 2048, 3, 800, 50103, 50000⟩,
    ⟨67, 1024, 1, 250, 5011, 5000⟩,
    ⟨271, 4096, 1, 250, 5011, 5000⟩,
    ⟨273, 4096, 1, 250, 5011, 5000⟩,
    ⟨275, 4096, 1, 250, 5011, 5000⟩,
    ⟨277, 4096, 17, 4000, 50117, 50000⟩,
    ⟨35, 512, 17, 4000, 50117, 50000⟩,
    ⟨141, 2048, 17, 4000, 50117, 50000⟩,
    ⟨71, 1024, 17, 4000, 50117, 50000⟩,
    ⟨143, 2048, 9, 2000, 12531, 12500⟩,
    ⟨9, 128, 9, 2000, 12531, 12500⟩,
    ⟨145, 2048, 9, 2000, 12531, 12500⟩,
    ⟨73, 1024, 9, 2000, 12531, 12500⟩,
    ⟨147, 2048, 19, 4000, 50131, 50000⟩,
    ⟨37, 512, 19, 4000, 50131, 50000⟩,
    ⟨149, 2048, 19, 4000, 50131, 50000⟩,
    ⟨75, 1024, 19, 4000, 50131, 50000⟩,
    ⟨151, 2048, 1, 200, 25069, 25000⟩,
    ⟨305, 4096, 1, 200, 25069, 25000⟩,
    ⟨307, 4096, 1, 200, 25069, 25000⟩,
    ⟨155, 2048, 1, 200, 25069, 25000⟩,
    ⟨39, 512, 21, 4000, 10029, 10000⟩,
    ⟨315, 4096, 21, 4000, 10029, 10000⟩,
    ⟨159, 2048, 21, 4000, 10029, 10000⟩,
    ⟨161, 2048, 11, 2000, 50151, 50000⟩,
    ⟨325, 4096, 11, 2000, 50151, 50000⟩,
    ⟨329, 4096, 23, 4000, 25079, 25000⟩,
    ⟨333, 4096, 23, 4000, 25079, 25000⟩,
    ⟨169, 2048, 3, 500, 10033, 10000⟩,
    ⟨343, 4096, 1, 160, 12543, 12500⟩,
    ⟨349, 4096, 1, 160, 12543, 12500⟩,
    ⟨89, 1024, 13, 2000, 50179, 50000⟩,
    ⟨365, 4096, 7, 1000, 50193, 50000⟩,
    ⟨187, 2048, 29, 4000, 251, 250⟩,
    ⟨193, 2048, 31, 4000, 50213, 50000⟩,
    ⟨401, 4096, 33, 4000, 50227, 50000⟩,
    ⟨105, 1024, 9, 1000, 6281, 6250⟩,
    ⟨445, 4096, 1, 100, 2011, 2000⟩,
    ⟨15, 128, 23, 2000, 50317, 50000⟩,
    ⟨531, 4096, 11, 800, 50379, 50000⟩,
    ⟨611, 4096, 7, 400, 25241, 25000⟩,
    ⟨187, 1024, 101, 4000, 50697, 50000⟩,
    ⟨63, 256, 17, 400, 51179, 50000⟩,
    ⟨1543, 4096, 353, 4000, 52479, 50000⟩,
    ⟨2521, 4096, 819, 4000, 55939, 50000⟩,
    ⟨3589, 4096, 387, 1000, 12363, 10000⟩,
    ⟨253, 256, 977, 2000, 8169, 6250⟩,
    ⟨1, 1, 1, 2, 13153, 10000⟩
  ]

theorem botGridOk_18_copt : checkBotGridOk 18 173 100 7599 5000 botGrid_18_copt = true := by
  decide +kernel

def botGrid_18_c115 : List GridPt := [
    ⟨93, 4096, 1, 2000, 12501, 12500⟩,
    ⟨137, 4096, 1, 800, 50009, 50000⟩,
    ⟨41, 1024, 3, 2000, 50011, 50000⟩,
    ⟨183, 4096, 1, 500, 25007, 25000⟩,
    ⟨49, 1024, 9, 4000, 3126, 3125⟩,
    ⟨207, 4096, 1, 400, 25009, 25000⟩,
    ⟨215, 4096, 1, 400, 25009, 25000⟩,
    ⟨111, 2048, 11, 4000, 2501, 2500⟩,
    ⟨57, 1024, 3, 1000, 50021, 50000⟩,
    ⟨233, 4096, 3, 1000, 50021, 50000⟩,
    ⟨237, 4096, 13, 4000, 50023, 50000⟩,
    ⟨241, 4096, 13, 4000, 50023, 50000⟩,
    ⟨61, 1024, 13, 4000, 50023, 50000⟩,
    ⟨31, 512, 7, 2000, 2001, 2000⟩,
    ⟨125, 2048, 7, 2000, 2001, 2000⟩,
    ⟨253, 4096, 7, 2000, 2001, 2000⟩,
    ⟨255, 4096, 7, 2000, 2001, 2000⟩,
    ⟨129, 2048, 3, 800, 50027, 50000⟩,
    ⟨65, 1024, 3, 800, 50027, 50000⟩,
    ⟨131, 2048, 3, 800, 50027, 50000⟩,
    ⟨33, 512, 3, 800, 50027, 50000⟩,
    ⟨133, 2048, 3, 800, 50027, 50000⟩,
    ⟨67, 1024, 1, 250, 12507, 12500⟩,
    ⟨269, 4096, 1, 250, 12507, 12500⟩,
    ⟨271, 4096, 1, 250, 12507, 12500⟩,
    ⟨273, 4096, 1, 250, 12507, 12500⟩,
    ⟨137, 2048, 1, 250, 12507, 12500⟩,
    ⟨69, 1024, 17, 4000, 5003, 5000⟩,
    ⟨139, 2048, 17, 4000, 5003, 5000⟩,
    ⟨279, 4096, 17, 4000, 5003, 5000⟩,
    ⟨281, 4096, 17, 4000, 5003, 5000⟩,
    ⟨141, 2048, 17, 4000, 5003, 5000⟩,
    ⟨71, 1024, 17, 4000, 5003, 5000⟩,
    ⟨143, 2048, 9, 2000, 3127, 3125⟩,
    ⟨9, 128, 9, 2000, 3127, 3125⟩,
    ⟨289, 4096, 9, 2000, 3127, 3125⟩,
    ⟨291, 4096, 9, 2000, 3127, 3125⟩,
    ⟨293, 4096, 9, 2000, 3127, 3125⟩,
    ⟨295, 4096, 19, 4000, 25017, 25000⟩,
    ⟨297, 4096, 19, 4000, 25017, 25000⟩,
    ⟨299, 4096, 19, 4000, 25017, 25000⟩,
    ⟨151, 2048, 1, 200, 10007, 10000⟩,
    ⟨19, 256, 1, 200, 10007, 10000⟩,
    ⟨307, 4096, 1, 200, 10007, 10000⟩,
    ⟨155, 2048, 1, 200, 10007, 10000⟩,
    ⟨313, 4096, 21, 4000, 50037, 50000⟩,
    ⟨79, 1024, 21, 4000, 50037, 50000⟩,
    ⟨5, 64, 11, 2000, 50039, 50000⟩,
    ⟨325, 4096, 11, 2000, 50039, 50000⟩,
    ⟨165, 2048, 23, 4000, 50041, 50000⟩,
    ⟨335, 4096, 3, 500, 25021, 25000⟩,
    ⟨171, 2048, 1, 160, 12511, 12500⟩,
    ⟨175, 2048, 13, 2000, 25023, 25000⟩,
    ⟨45, 512, 27, 4000, 3128, 3125⟩,
    ⟨93, 1024, 29, 4000, 50051, 50000⟩,
    ⟨387, 4096, 31, 4000, 10011, 10000⟩,
    ⟨407, 4096, 17, 2000, 2503, 2500⟩,
    ⟨217, 2048, 19, 2000, 50067, 50000⟩,
    ⟨475, 4096, 9, 800, 50079, 50000⟩,
    ⟨539, 4096, 7, 500, 25049, 25000⟩,
    ⟨327, 2048, 79, 4000, 50139, 50000⟩,
    ⟨903, 4096, 7, 200, 25123, 25000⟩,
    ⟨1617, 4096, 191, 2000, 3167, 3125⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_18_c115 : checkBotGridOk 18 23 20 38067 25000 botGrid_18_c115 = true := by
  decide +kernel

def botGrid_18_c125 : List GridPt := [
    ⟨93, 4096, 1, 2000, 25003, 25000⟩,
    ⟨69, 2048, 1, 800, 25007, 25000⟩,
    ⟨165, 4096, 7, 4000, 2501, 2500⟩,
    ⟨23, 512, 1, 500, 50023, 50000⟩,
    ⟨197, 4096, 9, 4000, 25013, 25000⟩,
    ⟨13, 256, 1, 400, 12507, 12500⟩,
    ⟨27, 512, 11, 4000, 50031, 50000⟩,
    ⟨223, 4096, 11, 4000, 50031, 50000⟩,
    ⟨229, 4096, 3, 1000, 25017, 25000⟩,
    ⟨117, 2048, 3, 1000, 25017, 25000⟩,
    ⟨239, 4096, 13, 4000, 50037, 50000⟩,
    ⟨243, 4096, 13, 4000, 50037, 50000⟩,
    ⟨123, 2048, 13, 4000, 50037, 50000⟩,
    ⟨249, 4096, 7, 2000, 1251, 1250⟩,
    ⟨63, 1024, 7, 2000, 1251, 1250⟩,
    ⟨255, 4096, 7, 2000, 1251, 1250⟩,
    ⟨257, 4096, 3, 800, 25021, 25000⟩,
    ⟨65, 1024, 3, 800, 25021, 25000⟩,
    ⟨131, 2048, 3, 800, 25021, 25000⟩,
    ⟨33, 512, 3, 800, 25021, 25000⟩,
    ⟨133, 2048, 3, 800, 25021, 25000⟩,
    ⟨67, 1024, 1, 250, 10009, 10000⟩,
    ⟨135, 2048, 1, 250, 10009, 10000⟩,
    ⟨271, 4096, 1, 250, 10009, 10000⟩,
    ⟨273, 4096, 1, 250, 10009, 10000⟩,
    ⟨275, 4096, 1, 250, 10009, 10000⟩,
    ⟨277, 4096, 17, 4000, 3128, 3125⟩,
    ⟨139, 2048, 17, 4000, 3128, 3125⟩,
    ⟨35, 512, 17, 4000, 3128, 3125⟩,
    ⟨141, 2048, 17, 4000, 3128, 3125⟩,
    ⟨283, 4096, 17, 4000, 3128, 3125⟩,
    ⟨285, 4096, 9, 2000, 50051, 50000⟩,
    ⟨287, 4096, 9, 2000, 50051, 50000⟩,
    ⟨9, 128, 9, 2000, 50051, 50000⟩,
    ⟨145, 2048, 9, 2000, 50051, 50000⟩,
    ⟨73, 1024, 9, 2000, 50051, 50000⟩,
    ⟨147, 2048, 19, 4000, 25027, 25000⟩,
    ⟨37, 512, 19, 4000, 25027, 25000⟩,
    ⟨149, 2048, 19, 4000, 25027, 25000⟩,
    ⟨75, 1024, 19, 4000, 25027, 25000⟩,
    ⟨151, 2048, 1, 200, 6257, 6250⟩,
    ⟨305, 4096, 1, 200, 6257, 6250⟩,
    ⟨77, 1024, 1, 200, 6257, 6250⟩,
    ⟨155, 2048, 1, 200, 6257, 6250⟩,
    ⟨313, 4096, 21, 4000, 50059, 50000⟩,
    ⟨317, 4096, 21, 4000, 50059, 50000⟩,
    ⟨321, 4096, 11, 2000, 25031, 25000⟩,
    ⟨325, 4096, 11, 2000, 25031, 25000⟩,
    ⟨329, 4096, 23, 4000, 10013, 10000⟩,
    ⟨335, 4096, 3, 500, 50067, 50000⟩,
    ⟨341, 4096, 3, 500, 50067, 50000⟩,
    ⟨87, 1024, 1, 160, 5007, 5000⟩,
    ⟨357, 4096, 27, 4000, 12519, 12500⟩,
    ⟨367, 4096, 7, 1000, 50079, 50000⟩,
    ⟨95, 1024, 3, 400, 12521, 12500⟩,
    ⟨397, 4096, 1, 125, 5009, 5000⟩,
    ⟨419, 4096, 9, 1000, 50101, 50000⟩,
    ⟨225, 2048, 1, 100, 3132, 3125⟩,
    ⟨31, 256, 3, 250, 10027, 10000⟩,
    ⟨571, 4096, 31, 2000, 25087, 25000⟩,
    ⟨709, 4096, 23, 1000, 25129, 25000⟩,
    ⟨1013, 4096, 171, 4000, 631, 625⟩,
    ⟨931, 2048, 243, 2000, 411, 400⟩,
    ⟨1, 1, 1, 2, 27951, 25000⟩
  ]

theorem botGridOk_18_c125 : checkBotGridOk 18 5 4 38057 25000 botGrid_18_c125 = true := by
  decide +kernel

def botGrid_18_c138 : List GridPt := [
    ⟨93, 4096, 1, 2000, 50009, 50000⟩,
    ⟨69, 2048, 1, 800, 50021, 50000⟩,
    ⟨83, 2048, 7, 4000, 50029, 50000⟩,
    ⟨185, 4096, 1, 500, 50033, 50000⟩,
    ⟨199, 4096, 9, 4000, 50037, 50000⟩,
    ⟨209, 4096, 1, 400, 50041, 50000⟩,
    ⟨109, 2048, 11, 4000, 10009, 10000⟩,
    ⟨225, 4096, 11, 4000, 10009, 10000⟩,
    ⟨231, 4096, 3, 1000, 50049, 50000⟩,
    ⟨59, 1024, 3, 1000, 50049, 50000⟩,
    ⟨15, 256, 13, 4000, 50053, 50000⟩,
    ⟨61, 1024, 13, 4000, 50053, 50000⟩,
    ⟨31, 512, 7, 2000, 50057, 50000⟩,
    ⟨251, 4096, 7, 2000, 50057, 50000⟩,
    ⟨127, 2048, 7, 2000, 50057, 50000⟩,
    ⟨257, 4096, 3, 800, 50061, 50000⟩,
    ⟨259, 4096, 3, 800, 50061, 50000⟩,
    ⟨131, 2048, 3, 800, 50061, 50000⟩,
    ⟨33, 512, 3, 800, 50061, 50000⟩,
    ⟨133, 2048, 3, 800, 50061, 50000⟩,
    ⟨67, 1024, 1, 250, 10013, 10000⟩,
    ⟨135, 2048, 1, 250, 10013, 10000⟩,
    ⟨17, 256, 1, 250, 10013, 10000⟩,
    ⟨137, 2048, 1, 250, 10013, 10000⟩,
    ⟨69, 1024, 17, 4000, 50069, 50000⟩,
    ⟨139, 2048, 17, 4000, 50069, 50000⟩,
    ⟨279, 4096, 17, 4000, 50069, 50000⟩,
    ⟨281, 4096, 17, 4000, 50069, 50000⟩,
    ⟨283, 4096, 17, 4000, 50069, 50000⟩,
    ⟨285, 4096, 9, 2000, 50073, 50000⟩,
    ⟨143, 2048, 9, 2000, 50073, 50000⟩,
    ⟨9, 128, 9, 2000, 50073, 50000⟩,
    ⟨145, 2048, 9, 2000, 50073, 50000⟩,
    ⟨73, 1024, 9, 2000, 50073, 50000⟩,
    ⟨147, 2048, 19, 4000, 50077, 50000⟩,
    ⟨295, 4096, 19, 4000, 50077, 50000⟩,
    ⟨297, 4096, 19, 4000, 50077, 50000⟩,
    ⟨75, 1024, 19, 4000, 50077, 50000⟩,
    ⟨151, 2048, 1, 200, 50081, 50000⟩,
    ⟨19, 256, 1, 200, 50081, 50000⟩,
    ⟨307, 4096, 1, 200, 50081, 50000⟩,
    ⟨309, 4096, 1, 200, 50081, 50000⟩,
    ⟨39, 512, 21, 4000, 10017, 10000⟩,
    ⟨315, 4096, 21, 4000, 10017, 10000⟩,
    ⟨159, 2048, 21, 4000, 10017, 10000⟩,
    ⟨161, 2048, 11, 2000, 50089, 50000⟩,
    ⟨163, 2048, 11, 2000, 50089, 50000⟩,
    ⟨165, 2048, 23, 4000, 50093, 50000⟩,
    ⟨335, 4096, 3, 500, 50097, 50000⟩,
    ⟨341, 4096, 3, 500, 50097, 50000⟩,
    ⟨87, 1024, 1, 160, 50101, 50000⟩,
    ⟨89, 1024, 13, 2000, 10021, 10000⟩,
    ⟨365, 4096, 7, 1000, 50113, 50000⟩,
    ⟨377, 4096, 29, 4000, 50117, 50000⟩,
    ⟨49, 512, 31, 4000, 401, 400⟩,
    ⟨411, 4096, 17, 2000, 25069, 25000⟩,
    ⟨437, 4096, 19, 2000, 25077, 25000⟩,
    ⟨473, 4096, 11, 1000, 25089, 25000⟩,
    ⟨529, 4096, 27, 2000, 25109, 25000⟩,
    ⟨311, 2048, 73, 4000, 10059, 10000⟩,
    ⟨399, 2048, 113, 4000, 25229, 25000⟩,
    ⟨1193, 4096, 227, 4000, 50923, 50000⟩,
    ⟨1105, 2048, 163, 1000, 6587, 6250⟩,
    ⟨1, 1, 1, 2, 58737, 50000⟩
  ]

theorem botGridOk_18_c138 : checkBotGridOk 18 69 50 76077 50000 botGrid_18_c138 = true := by
  decide +kernel

def botGrid_18_c150 : List GridPt := [
    ⟨47, 2048, 3, 4000, 3126, 3125⟩,
    ⟨139, 4096, 1, 800, 25013, 25000⟩,
    ⟨167, 4096, 7, 4000, 12509, 12500⟩,
    ⟨93, 2048, 1, 500, 50041, 50000⟩,
    ⟨25, 512, 9, 4000, 25023, 25000⟩,
    ⟨105, 2048, 1, 400, 50051, 50000⟩,
    ⟨219, 4096, 11, 4000, 6257, 6250⟩,
    ⟨113, 2048, 11, 4000, 6257, 6250⟩,
    ⟨29, 512, 3, 1000, 50061, 50000⟩,
    ⟨237, 4096, 13, 4000, 25033, 25000⟩,
    ⟨121, 2048, 13, 4000, 25033, 25000⟩,
    ⟨123, 2048, 13, 4000, 25033, 25000⟩,
    ⟨125, 2048, 7, 2000, 6259, 6250⟩,
    ⟨253, 4096, 7, 2000, 6259, 6250⟩,
    ⟨1, 16, 7, 2000, 6259, 6250⟩,
    ⟨259, 4096, 3, 800, 50077, 50000⟩,
    ⟨261, 4096, 3, 800, 50077, 50000⟩,
    ⟨33, 512, 3, 800, 50077, 50000⟩,
    ⟨133, 2048, 3, 800, 50077, 50000⟩,
    ⟨67, 1024, 1, 250, 25041, 25000⟩,
    ⟨135, 2048, 1, 250, 25041, 25000⟩,
    ⟨17, 256, 1, 250, 25041, 25000⟩,
    ⟨137, 2048, 1, 250, 25041, 25000⟩,
    ⟨69, 1024, 17, 4000, 50087, 50000⟩,
    ⟨139, 2048, 17, 4000, 50087, 50000⟩,
    ⟨35, 512, 17, 4000, 50087, 50000⟩,
    ⟨141, 2048, 17, 4000, 50087, 50000⟩,
    ⟨71, 1024, 17, 4000, 50087, 50000⟩,
    ⟨285, 4096, 9, 2000, 12523, 12500⟩,
    ⟨287, 4096, 9, 2000, 12523, 12500⟩,
    ⟨289, 4096, 9, 2000, 12523, 12500⟩,
    ⟨291, 4096, 9, 2000, 12523, 12500⟩,
    ⟨293, 4096, 9, 2000, 12523, 12500⟩,
    ⟨295, 4096, 19, 4000, 50097, 50000⟩,
    ⟨297, 4096, 19, 4000, 50097, 50000⟩,
    ⟨299, 4096, 19, 4000, 50097, 50000⟩,
    ⟨301, 4096, 19, 4000, 50097, 50000⟩,
    ⟨303, 4096, 1, 200, 25051, 25000⟩,
    ⟨305, 4096, 1, 200, 25051, 25000⟩,
    ⟨77, 1024, 1, 200, 25051, 25000⟩,
    ⟨155, 2048, 1, 200, 25051, 25000⟩,
    ⟨313, 4096, 21, 4000, 50107, 50000⟩,
    ⟨79, 1024, 21, 4000, 50107, 50000⟩,
    ⟨319, 4096, 11, 2000, 3132, 3125⟩,
    ⟨323, 4096, 11, 2000, 3132, 3125⟩,
    ⟨327, 4096, 23, 4000, 50117, 50000⟩,
    ⟨331, 4096, 23, 4000, 50117, 50000⟩,
    ⟨21, 256, 3, 500, 25061, 25000⟩,
    ⟨341, 4096, 3, 500, 25061, 25000⟩,
    ⟨87, 1024, 1, 160, 50127, 50000⟩,
    ⟨355, 4096, 13, 2000, 12533, 12500⟩,
    ⟨91, 1024, 7, 1000, 50143, 50000⟩,
    ⟨187, 2048, 29, 4000, 12537, 12500⟩,
    ⟨97, 1024, 31, 4000, 25079, 25000⟩,
    ⟨101, 1024, 33, 4000, 6271, 6250⟩,
    ⟨213, 2048, 37, 4000, 12547, 12500⟩,
    ⟨457, 4096, 21, 2000, 25107, 25000⟩,
    ⟨125, 1024, 49, 4000, 50249, 50000⟩,
    ⟨569, 4096, 31, 2000, 12579, 12500⟩,
    ⟨343, 2048, 43, 2000, 25219, 25000⟩,
    ⟨457, 2048, 143, 4000, 50731, 50000⟩,
    ⟨1429, 4096, 309, 4000, 51591, 50000⟩,
    ⟨2583, 4096, 427, 2000, 27261, 25000⟩,
    ⟨1, 1, 1, 2, 30619, 25000⟩
  ]

theorem botGridOk_18_c150 : checkBotGridOk 18 3 2 76027 50000 botGrid_18_c150 = true := by
  decide +kernel

def botGrid_18_c200 : List GridPt := [
    ⟨179, 4096, 1, 500, 5007, 5000⟩,
    ⟨363, 4096, 27, 4000, 10047, 10000⟩,
    ⟨655, 4096, 1, 50, 25349, 25000⟩,
    ⟨1255, 4096, 31, 500, 13049, 12500⟩,
    ⟨601, 1024, 377, 2000, 56979, 50000⟩,
    ⟨903, 1024, 1567, 4000, 164, 125⟩,
    ⟨1015, 1024, 983, 2000, 8787, 6250⟩,
    ⟨2047, 2048, 1999, 4000, 70699, 50000⟩,
    ⟨4095, 4096, 1, 2, 70711, 50000⟩,
    ⟨1, 1, 1, 2, 70711, 50000⟩
  ]

theorem botGridOk_18_c200 : checkBotGridOk 18 2 1 70691 50000 botGrid_18_c200 = true := by
  decide +kernel

def botGrid_18_c225 : List GridPt := [
    ⟨297, 4096, 19, 4000, 50193, 50000⟩,
    ⟨405, 2048, 29, 1000, 5119, 5000⟩,
    ⟨119, 256, 101, 800, 55391, 50000⟩,
    ⟨417, 512, 27, 80, 65741, 50000⟩,
    ⟨2009, 2048, 77, 160, 73869, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 14997, 10000⟩,
    ⟨4095, 4096, 1, 2, 75001, 50000⟩,
    ⟨1, 1, 1, 2, 75001, 50000⟩
  ]

theorem botGridOk_18_c225 : checkBotGridOk 18 9 4 33323 25000 botGrid_18_c225 = true := by
  decide +kernel

def botGrid_18_c260 : List GridPt := [
    ⟨263, 2048, 27, 2000, 1013, 1000⟩,
    ⟨845, 2048, 103, 1000, 13793, 12500⟩,
    ⟨1641, 2048, 131, 400, 17093, 12500⟩,
    ⟨4019, 4096, 963, 2000, 7921, 5000⟩,
    ⟨2047, 2048, 1999, 4000, 20151, 12500⟩,
    ⟨4095, 4096, 1, 2, 80623, 50000⟩,
    ⟨1, 1, 1, 2, 80623, 50000⟩
  ]

theorem botGridOk_18_c260 : checkBotGridOk 18 13 5 62001 50000 botGrid_18_c260 = true := by
  decide +kernel

def botGrid_18_c300 : List GridPt := [
    ⟨13, 64, 121, 4000, 5169, 5000⟩,
    ⟨313, 512, 809, 4000, 62441, 50000⟩,
    ⟨3819, 4096, 1743, 4000, 80701, 50000⟩,
    ⟨511, 512, 1993, 4000, 86437, 50000⟩,
    ⟨4095, 4096, 1, 2, 86603, 50000⟩,
    ⟨1, 1, 1, 2, 86603, 50000⟩
  ]

theorem botGridOk_18_c300 : checkBotGridOk 18 3 1 28861 25000 botGrid_18_c300 = true := by
  decide +kernel

def botGrid_18_c350 : List GridPt := [
    ⟨595, 2048, 113, 2000, 13417, 12500⟩,
    ⟨1545, 2048, 587, 2000, 3611, 2500⟩,
    ⟨4003, 4096, 1911, 4000, 90971, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 93513, 50000⟩,
    ⟨4095, 4096, 1, 2, 46771, 25000⟩,
    ⟨1, 1, 1, 2, 46771, 25000⟩
  ]

theorem botGridOk_18_c350 : checkBotGridOk 18 7 2 668 625 botGrid_18_c350 = true := by
  decide +kernel

def botGrid_18_c400 : List GridPt := [
    ⟨1477, 4096, 327, 4000, 56001, 50000⟩,
    ⟨1701, 2048, 7, 20, 40613, 25000⟩,
    ⟨507, 512, 981, 2000, 24673, 12500⟩,
    ⟨4095, 4096, 1, 2, 2, 1⟩,
    ⟨1, 1, 1, 2, 2, 1⟩
  ]

theorem botGridOk_18_c400 : checkBotGridOk 18 4 1 49989 50000 botGrid_18_c400 = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_18_r4_w3_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((59761 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (59761 / 100 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 25067) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w25_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31191 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (31191 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 13083) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w13_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6503 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (6503 / 10 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27277) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w27_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13543 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (13543 / 20 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 28403) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w7_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((35209 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (35209 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 29537) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w29_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((73151 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (73151 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 30683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((75909 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (75909 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w31_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39341 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (39341 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 33003) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((20372 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (20372 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w33_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21077 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (21077 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 35363) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1743 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1743 / 2 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w35_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22504 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (22504 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 37757) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r4_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((92891 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (92891 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w37_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24066 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (24066 / 25 : ℚ))
    (R_lo_num := 5401) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20463 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (20463 / 20 : ℚ))
    (R_lo_num := 27947) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w39_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21733 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (21733 / 20 : ℚ))
    (R_lo_num := 28921) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23067 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (23067 / 20 : ℚ))
    (R_lo_num := 29929) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w41_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6117 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (6117 / 5 : ℚ))
    (R_lo_num := 7743) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12969 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12969 / 10 : ℚ))
    (R_lo_num := 32051) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w43_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27481 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (27481 / 20 : ℚ))
    (R_lo_num := 2073) (R_lo_den := 625)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1455 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1455 : ℚ))
    (R_lo_num := 8581) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w45_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15399 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (15399 / 10 : ℚ))
    (R_lo_num := 444) (R_lo_den := 125)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1629 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1629 : ℚ))
    (R_lo_num := 18379) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34449 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (34449 / 20 : ℚ))
    (R_lo_num := 38039) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9102 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9102 / 5 : ℚ))
    (R_lo_num := 7873) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19231 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (19231 / 10 : ℚ))
    (R_lo_num := 40737) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8123 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (8123 / 4 : ℚ))
    (R_lo_num := 42157) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42871 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (42871 / 20 : ℚ))
    (R_lo_num := 21813) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22617 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (22617 / 10 : ℚ))
    (R_lo_num := 22573) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11928 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (11928 / 5 : ℚ))
    (R_lo_num := 584) (R_lo_den := 125)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25153 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (25153 / 10 : ℚ))
    (R_lo_num := 12087) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53023 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (53023 / 20 : ℚ))
    (R_lo_num := 50033) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((55869 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (55869 / 20 : ℚ))
    (R_lo_num := 51777) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14712 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (14712 / 5 : ℚ))
    (R_lo_num := 53581) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15492 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (15492 / 5 : ℚ))
    (R_lo_num := 55449) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((65233 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (65233 / 20 : ℚ))
    (R_lo_num := 57381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((68651 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (68651 / 20 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((72227 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (72227 / 20 : ℚ))
    (R_lo_num := 1229) (R_lo_den := 200)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7597 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (7597 / 2 : ℚ))
    (R_lo_num := 7949) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15977 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (15977 / 4 : ℚ))
    (R_lo_num := 4113) (R_lo_den := 625)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((41991 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (41991 / 10 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((88267 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (88267 / 20 : ℚ))
    (R_lo_num := 2819) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23187 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (23187 / 5 : ℚ))
    (R_lo_num := 72931) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19487 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (19487 / 4 : ℚ))
    (R_lo_num := 75473) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20467 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (20467 / 4 : ℚ))
    (R_lo_num := 78103) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((107459 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (107459 / 20 : ℚ))
    (R_lo_num := 3233) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((28204 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (28204 / 5 : ℚ))
    (R_lo_num := 41821) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29604 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (29604 / 5 : ℚ))
    (R_lo_num := 86557) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((124269 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (124269 / 20 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((130387 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (130387 / 20 : ℚ))
    (R_lo_num := 11587) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((68389 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (68389 / 10 : ℚ))
    (R_lo_num := 47963) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((143459 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (143459 / 20 : ℚ))
    (R_lo_num := 9927) (R_lo_den := 1000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((75219 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (75219 / 10 : ℚ))
    (R_lo_num := 102729) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((157729 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (157729 / 20 : ℚ))
    (R_lo_num := 106309) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33069 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (33069 / 4 : ℚ))
    (R_lo_num := 55007) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((173303 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (173303 / 20 : ℚ))
    (R_lo_num := 113849) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((45403 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (45403 / 5 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19029 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (19029 / 2 : ℚ))
    (R_lo_num := 60961) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39871 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (39871 / 4 : ℚ))
    (R_lo_num := 31543) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((104409 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (104409 / 10 : ℚ))
    (R_lo_num := 130569) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((109349 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (109349 / 10 : ℚ))
    (R_lo_num := 135119) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45803 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (45803 / 4 : ℚ))
    (R_lo_num := 34957) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((119893 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (119893 / 10 : ℚ))
    (R_lo_num := 72351) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((62757 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (62757 / 5 : ℚ))
    (R_lo_num := 29949) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((262761 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (262761 / 20 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((377029 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (377029 / 20 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((537229 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (537229 / 20 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((760971 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (760971 / 20 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((536197 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (536197 / 10 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1504549 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1504549 / 20 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r4_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2102609 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (2102609 / 20 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w29_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48011 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (48011 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 30683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24911 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (24911 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w31_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25821 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (25821 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 33003) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((53483 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (53483 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w33_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11067 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (11067 / 20 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 35363) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((572 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (572 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w35_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59081 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (59081 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 37757) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15242 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (15242 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w37_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31437 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (31437 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 40181) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((64783 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (64783 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w39_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((66711 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (66711 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((68641 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (68641 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w41_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17647 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (17647 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 45111) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((72539 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (72539 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w43_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14901 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (14901 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((76473 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (76473 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r5_w45_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39227 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (39227 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 25069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((81493 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (81493 / 100 : ℚ))
    (R_lo_num := 18379) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43083 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (43083 / 50 : ℚ))
    (R_lo_num := 38039) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((91067 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (91067 / 100 : ℚ))
    (R_lo_num := 7873) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24051 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (24051 / 25 : ℚ))
    (R_lo_num := 40737) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10159 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (10159 / 10 : ℚ))
    (R_lo_num := 42157) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10723 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (10723 / 10 : ℚ))
    (R_lo_num := 21813) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5657 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5657 / 5 : ℚ))
    (R_lo_num := 22573) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5967 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (5967 / 5 : ℚ))
    (R_lo_num := 584) (R_lo_den := 125)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5033 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5033 / 4 : ℚ))
    (R_lo_num := 12087) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5305 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (5305 / 4 : ℚ))
    (R_lo_num := 50033) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27949 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (27949 / 20 : ℚ))
    (R_lo_num := 51777) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29439 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (29439 / 20 : ℚ))
    (R_lo_num := 53581) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1550 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (1550 : ℚ))
    (R_lo_num := 55449) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32633 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (32633 / 20 : ℚ))
    (R_lo_num := 57381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34343 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (34343 / 20 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9033 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (9033 / 5 : ℚ))
    (R_lo_num := 1229) (R_lo_den := 200)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9501 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (9501 / 5 : ℚ))
    (R_lo_num := 7949) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39963 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (39963 / 20 : ℚ))
    (R_lo_num := 4113) (R_lo_den := 625)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10503 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10503 / 5 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11039 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (11039 / 5 : ℚ))
    (R_lo_num := 2819) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((46397 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (46397 / 20 : ℚ))
    (R_lo_num := 72931) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24371 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (24371 / 10 : ℚ))
    (R_lo_num := 75473) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((51193 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (51193 / 20 : ℚ))
    (R_lo_num := 78103) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53757 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (53757 / 20 : ℚ))
    (R_lo_num := 3233) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((56437 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (56437 / 20 : ℚ))
    (R_lo_num := 41821) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29619 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (29619 / 10 : ℚ))
    (R_lo_num := 86557) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31083 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (31083 / 10 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32613 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (32613 / 10 : ℚ))
    (R_lo_num := 11587) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17106 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (17106 / 5 : ℚ))
    (R_lo_num := 47963) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35883 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (35883 / 10 : ℚ))
    (R_lo_num := 9927) (R_lo_den := 1000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((75257 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (75257 / 20 : ℚ))
    (R_lo_num := 102729) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19726 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (19726 / 5 : ℚ))
    (R_lo_num := 106309) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((41357 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (41357 / 10 : ℚ))
    (R_lo_num := 55007) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17339 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (17339 / 4 : ℚ))
    (R_lo_num := 113849) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((22713 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (22713 / 5 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((95193 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (95193 / 20 : ℚ))
    (R_lo_num := 60961) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24932 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (24932 / 5 : ℚ))
    (R_lo_num := 31543) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((52231 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (52231 / 10 : ℚ))
    (R_lo_num := 130569) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((21881 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (21881 / 4 : ℚ))
    (R_lo_num := 135119) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22913 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (22913 / 4 : ℚ))
    (R_lo_num := 34957) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((119953 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (119953 / 20 : ℚ))
    (R_lo_num := 72351) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((125577 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (125577 / 20 : ℚ))
    (R_lo_num := 29949) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((131447 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (131447 / 20 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((18861 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (18861 / 2 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((268751 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (268751 / 20 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((380679 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (380679 / 20 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((536469 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (536469 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((188164 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (188164 / 5 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r5_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((525919 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (525919 / 10 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18771 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (18771 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w35_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38777 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (38777 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 37757) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8003 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (8003 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w37_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20633 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (20633 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 40181) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((42519 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (42519 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w39_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8757 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (8757 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11263 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (11263 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w41_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4633 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (4633 / 10 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 45111) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4761 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (4761 / 10 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w43_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((489 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (489 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12548 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (12548 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w45_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12873 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (12873 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 25069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10559 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (10559 / 20 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25703) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10821 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (10821 / 20 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 26341) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((55417 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (55417 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 53959) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14184 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (14184 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 13811) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14514 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (14514 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 56529) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11877 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (11877 / 20 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 57823) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((60713 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (60713 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 14779) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15512 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (15512 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3776) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r6_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15846 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (15846 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 61717) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33173 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (33173 / 50 : ℚ))
    (R_lo_num := 50033) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17477 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (17477 / 25 : ℚ))
    (R_lo_num := 51777) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14727 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (14727 / 20 : ℚ))
    (R_lo_num := 53581) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((77539 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (77539 / 100 : ℚ))
    (R_lo_num := 55449) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20406 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (20406 / 25 : ℚ))
    (R_lo_num := 57381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((85901 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (85901 / 100 : ℚ))
    (R_lo_num := 59381) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22594 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (22594 / 25 : ℚ))
    (R_lo_num := 1229) (R_lo_den := 200)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((95059 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (95059 / 100 : ℚ))
    (R_lo_num := 7949) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((49979 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (49979 / 50 : ℚ))
    (R_lo_num := 4113) (R_lo_den := 625)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((21017 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (21017 / 20 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22089 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (22089 / 20 : ℚ))
    (R_lo_num := 2819) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2321 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (2321 / 2 : ℚ))
    (R_lo_num := 72931) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24383 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (24383 / 20 : ℚ))
    (R_lo_num := 75473) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25609 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (25609 / 20 : ℚ))
    (R_lo_num := 78103) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6723 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (6723 / 5 : ℚ))
    (R_lo_num := 3233) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7058 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (7058 / 5 : ℚ))
    (R_lo_num := 41821) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14817 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (14817 / 10 : ℚ))
    (R_lo_num := 86557) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31099 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (31099 / 20 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32629 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (32629 / 20 : ℚ))
    (R_lo_num := 11587) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34229 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (34229 / 20 : ℚ))
    (R_lo_num := 47963) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35901 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (35901 / 20 : ℚ))
    (R_lo_num := 9927) (R_lo_den := 1000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((37647 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (37647 / 20 : ℚ))
    (R_lo_num := 102729) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9868 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (9868 / 5 : ℚ))
    (R_lo_num := 106309) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20689 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (20689 / 10 : ℚ))
    (R_lo_num := 55007) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43369 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (43369 / 20 : ℚ))
    (R_lo_num := 113849) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((45449 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (45449 / 20 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47621 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (47621 / 20 : ℚ))
    (R_lo_num := 60961) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((49889 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (49889 / 20 : ℚ))
    (R_lo_num := 31543) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((52257 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (52257 / 20 : ℚ))
    (R_lo_num := 130569) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5473 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (5473 / 2 : ℚ))
    (R_lo_num := 135119) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57311 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (57311 / 20 : ℚ))
    (R_lo_num := 34957) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((60007 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (60007 / 20 : ℚ))
    (R_lo_num := 72351) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3141 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (3141 : ℚ))
    (R_lo_num := 29949) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((65757 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (65757 / 20 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((94353 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (94353 / 20 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((134443 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (134443 / 20 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((47609 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (47609 / 5 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((268371 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (268371 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((376519 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (376519 / 20 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r6_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((263093 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (263093 / 10 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29569 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (29569 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w41_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7602 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (7602 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 45111) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7812 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (7812 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w43_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6419 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (6419 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((32943 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (32943 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w45_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8449 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (8449 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 25069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34651 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (34651 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25703) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35511 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (35511 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 26341) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9093 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9093 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 53959) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18619 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (18619 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 13811) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9526 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (9526 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 56529) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38977 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (38977 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 57823) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9962 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (9962 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 14779) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1629 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (1629 / 4 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3776) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20801 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (20801 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 61717) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21241 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (21241 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63023) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10841 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (10841 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64331) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22123 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (22123 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1641) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11282 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (11282 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 16737) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46009 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (46009 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4266) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11723 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (11723 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13913) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47773 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (47773 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70873) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r7_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12164 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (12164 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36091) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12501 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (12501 / 25 : ℚ))
    (R_lo_num := 4113) (R_lo_den := 625)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((52569 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (52569 / 100 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((55251 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (55251 / 100 : ℚ))
    (R_lo_num := 2819) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14514 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (14514 / 25 : ℚ))
    (R_lo_num := 72931) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6099 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (6099 / 10 : ℚ))
    (R_lo_num := 75473) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((64057 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (64057 / 100 : ℚ))
    (R_lo_num := 78103) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16816 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (16816 / 25 : ℚ))
    (R_lo_num := 3233) (R_lo_den := 400)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((70617 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (70617 / 100 : ℚ))
    (R_lo_num := 41821) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((74123 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (74123 / 100 : ℚ))
    (R_lo_num := 86557) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((38893 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (38893 / 50 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20404 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (20404 / 25 : ℚ))
    (R_lo_num := 11587) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((85617 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (85617 / 100 : ℚ))
    (R_lo_num := 47963) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((89799 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (89799 / 100 : ℚ))
    (R_lo_num := 9927) (R_lo_den := 1000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((94167 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (94167 / 100 : ℚ))
    (R_lo_num := 102729) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9873 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (9873 / 10 : ℚ))
    (R_lo_num := 106309) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20699 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (20699 / 20 : ℚ))
    (R_lo_num := 55007) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4339 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (4339 / 4 : ℚ))
    (R_lo_num := 113849) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((5684 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (5684 / 5 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11911 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (11911 / 10 : ℚ))
    (R_lo_num := 60961) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24957 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (24957 / 20 : ℚ))
    (R_lo_num := 31543) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13071 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (13071 / 10 : ℚ))
    (R_lo_num := 130569) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27379 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (27379 / 20 : ℚ))
    (R_lo_num := 135119) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2867 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (2867 / 2 : ℚ))
    (R_lo_num := 34957) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15009 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (15009 / 10 : ℚ))
    (R_lo_num := 72351) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15713 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (15713 / 10 : ℚ))
    (R_lo_num := 29949) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6579 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (6579 / 4 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((2360 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (2360 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16814 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (16814 / 5 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((47633 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (47633 / 10 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((134253 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (134253 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((37671 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (37671 / 4 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r7_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((131613 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (131613 / 10 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23307 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (23307 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 26341) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((5968 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (5968 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 53959) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24441 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (24441 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 13811) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25009 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (25009 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 56529) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12791 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (12791 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 57823) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13077 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13077 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 14779) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26729 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (26729 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3776) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5461 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5461 / 20 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 61717) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13941 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (13941 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63023) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28461 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (28461 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64331) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1452 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (1452 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1641) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29619 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (29619 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 16737) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15099 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (15099 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4266) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30777 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (30777 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13913) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6271 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (6271 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70873) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6387 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (6387 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36091) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32513 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (32513 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7349) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8273 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8273 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 37399) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33671 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (33671 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76107) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((685 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (685 / 2 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15483) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34829 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (34829 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19681) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8852 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (8852 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5002) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17993 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (17993 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4067) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7313 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (7313 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82649) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r8_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9286 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (9286 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83957) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((38913 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (38913 / 100 : ℚ))
    (R_lo_num := 44787) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10207 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (10207 / 25 : ℚ))
    (R_lo_num := 11587) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4283 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (4283 / 10 : ℚ))
    (R_lo_num := 47963) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22461 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (22461 / 50 : ℚ))
    (R_lo_num := 9927) (R_lo_den := 1000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((47107 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (47107 / 100 : ℚ))
    (R_lo_num := 102729) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4939 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (4939 / 10 : ℚ))
    (R_lo_num := 106309) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2071 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (2071 / 4 : ℚ))
    (R_lo_num := 55007) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((54267 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (54267 / 100 : ℚ))
    (R_lo_num := 113849) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((56869 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (56869 / 100 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29793 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (29793 / 50 : ℚ))
    (R_lo_num := 60961) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2497 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (2497 / 4 : ℚ))
    (R_lo_num := 31543) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16347 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (16347 / 25 : ℚ))
    (R_lo_num := 130569) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((34241 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (34241 / 50 : ℚ))
    (R_lo_num := 135119) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17928 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (17928 / 25 : ℚ))
    (R_lo_num := 34957) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15017 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (15017 / 20 : ℚ))
    (R_lo_num := 72351) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15721 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (15721 / 20 : ℚ))
    (R_lo_num := 29949) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((82279 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (82279 / 100 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((5903 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (5903 / 5 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6729 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (6729 / 4 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((47657 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (47657 / 20 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3358 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (3358 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((18845 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (18845 / 4 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r8_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6584 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (6584 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17921 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (17921 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 61717) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((183 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (183 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63023) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((934 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (934 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64331) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((953 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (953 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1641) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((972 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (972 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 16737) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((991 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (991 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4266) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((202 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (202 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13913) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1029 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1029 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70873) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1048 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1048 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36091) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1067 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (1067 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7349) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((21719 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (21719 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 37399) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((221 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (221 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76107) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22479 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (22479 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15483) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22859 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (22859 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19681) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23239 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (23239 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5002) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23619 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (23619 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4067) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23999 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (23999 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82649) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24379 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (24379 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83957) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24759 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (24759 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25139 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (25139 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25519 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (25519 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43941) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25899 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (25899 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89191) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26279 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (26279 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90499) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26659 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (26659 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5738) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27039 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (27039 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 23279) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r9_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13709 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (13709 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 11803) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((28449 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (28449 / 100 : ℚ))
    (R_lo_num := 14727) (R_lo_den := 1250)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7452 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (7452 / 25 : ℚ))
    (R_lo_num := 60961) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7807 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (7807 / 25 : ℚ))
    (R_lo_num := 31543) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3271 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (3271 / 10 : ℚ))
    (R_lo_num := 130569) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17129 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (17129 / 50 : ℚ))
    (R_lo_num := 135119) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17937 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (17937 / 50 : ℚ))
    (R_lo_num := 34957) (R_lo_den := 2500)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37561 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (37561 / 100 : ℚ))
    (R_lo_num := 72351) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19661 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (19661 / 50 : ℚ))
    (R_lo_num := 29949) (R_lo_den := 2000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2058 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (2058 / 5 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((2953 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (2953 / 5 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16831 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (16831 / 20 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((1192 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (1192 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33597 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (33597 / 20 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((11784 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (11784 / 5 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r9_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((65873 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (65873 / 20 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w5_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1093 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1093 / 50 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 11471) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w3_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1251 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (1251 / 50 : ℚ))
    (u0Num := 9) (u0Den := 64)
    (s2_lo_num := 13131) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w7_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1421 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (1421 / 50 : ℚ))
    (u0Num := 11) (u0Den := 64)
    (s2_lo_num := 3729) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w1_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((3201 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (3201 / 100 : ℚ))
    (u0Num := 13) (u0Den := 64)
    (s2_lo_num := 16799) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w9_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((894 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (894 / 25 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 18763) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w5_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((793 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (793 / 20 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 5201) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w11_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((873 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (873 / 20 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 4581) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w3_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4777 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (4777 / 100 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 25067) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w25_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2493 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (2493 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 13083) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w13_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2599 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2599 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27277) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w27_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5413 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (5413 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 28403) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w7_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5629 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (5629 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 29537) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w29_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5847 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (5847 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 30683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1517 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1517 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w31_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6289 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (6289 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 33003) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((3257 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (3257 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w33_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6739 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (6739 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 35363) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3483 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (3483 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w35_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1799 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (1799 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 37757) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((297 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (297 / 4 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w37_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3829 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (3829 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 40181) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((789 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (789 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w39_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((325 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (325 / 4 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((418 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (418 / 5 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w41_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8597 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (8597 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 45111) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1767 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1767 / 20 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w43_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4537 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (4537 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4657 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4657 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w45_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1911 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (1911 / 20 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 25069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9797 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (9797 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25703) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((502 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (502 / 5 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 26341) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((10283 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (10283 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 53959) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2632 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2632 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 13811) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10773 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (10773 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 56529) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((551 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (551 / 5 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 57823) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5633 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5633 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 14779) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5757 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (5757 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3776) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5881 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5881 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 61717) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12011 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (12011 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63023) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((613 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (613 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64331) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1251 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (1251 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1641) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12759 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (12759 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 16737) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3252 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (3252 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4266) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6629 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6629 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13913) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13507 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (13507 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70873) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13757 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (13757 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36091) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7003 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (7003 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7349) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2851 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2851 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 37399) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2901 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (2901 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76107) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7377 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (7377 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15483) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15003 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (15003 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19681) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15253 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (15253 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5002) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7751 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (7751 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4067) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15751 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (15751 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82649) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16001 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (16001 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83957) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((325 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (325 / 2 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((165 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (165 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16749 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (16749 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43941) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8499 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (8499 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89191) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4312 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (4312 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90499) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17497 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (17497 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5738) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8873 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (8873 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 23279) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4499 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (4499 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 11803) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((3649 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (3649 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 95733) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9247 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (9247 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 97041) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4686 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (4686 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1967) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18993 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (18993 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 49829) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9621 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (9621 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 50483) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4873 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (4873 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19741 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (19741 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 103583) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r10_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19991 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (19991 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 26223) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2059 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (2059 / 10 : ℚ))
    (R_lo_num := 154963) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((5909 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (5909 / 20 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((42099 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (42099 / 100 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((14908 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (14908 / 25 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21009 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (21009 / 25 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1179 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1179 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r10_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32953 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (32953 / 20 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w5_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((717 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (717 / 50 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 11471) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w3_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((821 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (821 / 50 : ℚ))
    (u0Num := 9) (u0Den := 64)
    (s2_lo_num := 13131) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w7_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((373 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (373 / 20 : ℚ))
    (u0Num := 11) (u0Den := 64)
    (s2_lo_num := 3729) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w1_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((2101 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (2101 / 100 : ℚ))
    (u0Num := 13) (u0Den := 64)
    (s2_lo_num := 16799) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w9_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2347 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (2347 / 100 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 18763) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w5_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1301 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (1301 / 50 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 5201) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w11_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((573 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (573 / 20 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 4581) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w3_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((627 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (627 / 20 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 25067) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w25_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3273 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (3273 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 13083) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w13_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((853 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (853 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27277) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w27_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((888 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (888 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 28403) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w7_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1847 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (1847 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 29537) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w29_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1919 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (1919 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 30683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w15_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1991 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1991 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 398) (s2_lo_den := 125)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w31_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1032 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (1032 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 33003) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w2_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((171 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (171 / 4 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 1709) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w33_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4423 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (4423 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 35363) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w17_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1143 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1143 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 7311) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w35_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4723 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (4723 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 37757) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w9_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4873 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (4873 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 38963) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w37_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2513 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (2513 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 40181) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w19_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2589 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (2589 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 41401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w39_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5333 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (5333 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w5_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5487 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (5487 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 43867) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w41_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2821 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (2821 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 45111) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w21_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2899 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2899 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23179) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w43_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1489 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (1489 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 23807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w11_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6113 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (6113 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 6109) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w45_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6271 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (6271 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 25069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w23_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((643 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (643 / 10 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25703) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w47_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((659 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (659 / 10 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 26341) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w3_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6749 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6749 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 53959) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w49_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((691 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (691 / 10 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 13811) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w25_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7071 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (7071 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 56529) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w51_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7233 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (7233 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 57823) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w13_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3697 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3697 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 14779) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w53_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7557 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (7557 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3776) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w27_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((386 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (386 / 5 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 61717) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w55_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7883 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (7883 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63023) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w7_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8047 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (8047 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64331) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w57_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((821 / 10 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (821 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1641) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w29_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4187 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (4187 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 16737) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w59_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4269 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (4269 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4266) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w15_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8701 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (8701 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13913) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w61_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1773 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1773 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70873) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w31_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9029 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (9029 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36091) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w63_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2298 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2298 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7349) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w4_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((2339 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (2339 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 37399) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w65_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((476 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (476 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76107) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w33_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9683 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (9683 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15483) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w67_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9847 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (9847 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19681) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w17_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10011 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (10011 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5002) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w69_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5087 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (5087 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4067) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w35_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5169 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (5169 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82649) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w71_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5251 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (5251 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83957) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w9_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5333 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5333 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 42633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w73_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10829 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (10829 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43287) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w37_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10993 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (10993 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43941) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w75_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2789 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (2789 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89191) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w19_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((566 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (566 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90499) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w77_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2871 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (2871 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5738) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w39_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11647 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (11647 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 23279) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w79_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11811 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (11811 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 11803) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w5_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((479 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (479 / 4 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 95733) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w81_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6069 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (6069 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 97041) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w41_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6151 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (6151 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1967) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w83_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6233 / 50 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (6233 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 49829) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w21_4 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12629 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (12629 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 50483) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w85_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12793 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (12793 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w43_8 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12957 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (12957 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 103583) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w87_16 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13121 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (13121 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 26223) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_18_r11_w11_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3321 / 25 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (3321 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 531) (s2_lo_den := 50)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w6_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((739 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (739 / 5 : ℚ))
    (R_lo_num := 203823) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w13_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1053 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (1053 / 5 : ℚ))
    (R_lo_num := 268087) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w7_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((29831 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (29831 / 100 : ℚ))
    (R_lo_num := 176307) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w15_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((42039 / 100 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (42039 / 100 : ℚ))
    (R_lo_num := 463791) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w8_1 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((2949 / 5 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (2949 / 5 : ℚ))
    (R_lo_num := 305011) (R_lo_den := 5000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

theorem directW_18_r11_w17_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3297 / 4 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (3297 / 4 : ℚ))
    (R_lo_num := 802359) (R_lo_den := 10000)
    botGridOk_18_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_18 : List SchurWEntry := [
    ⟨18, 4, (3 / 2 : ℚ), (59761 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (25 / 16 : ℚ), (31191 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (13 / 8 : ℚ), (6503 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (27 / 16 : ℚ), (13543 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (7 / 4 : ℚ), (35209 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (29 / 16 : ℚ), (73151 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (15 / 8 : ℚ), (75909 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (31 / 16 : ℚ), (39341 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (2 : ℚ), (20372 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (33 / 16 : ℚ), (21077 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (17 / 8 : ℚ), (1743 / 2 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (35 / 16 : ℚ), (22504 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (9 / 4 : ℚ), (92891 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 4, (37 / 16 : ℚ), (24066 / 25 : ℚ), .directW⟩,
    ⟨18, 4, (19 / 8 : ℚ), (20463 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (39 / 16 : ℚ), (21733 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (5 / 2 : ℚ), (23067 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (41 / 16 : ℚ), (6117 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (21 / 8 : ℚ), (12969 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (43 / 16 : ℚ), (27481 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (11 / 4 : ℚ), (1455 : ℚ), .directW⟩,
    ⟨18, 4, (45 / 16 : ℚ), (15399 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (23 / 8 : ℚ), (1629 : ℚ), .directW⟩,
    ⟨18, 4, (47 / 16 : ℚ), (34449 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (3 : ℚ), (9102 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (49 / 16 : ℚ), (19231 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (25 / 8 : ℚ), (8123 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (51 / 16 : ℚ), (42871 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (13 / 4 : ℚ), (22617 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (53 / 16 : ℚ), (11928 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (27 / 8 : ℚ), (25153 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (55 / 16 : ℚ), (53023 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (7 / 2 : ℚ), (55869 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (57 / 16 : ℚ), (14712 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (29 / 8 : ℚ), (15492 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (59 / 16 : ℚ), (65233 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (15 / 4 : ℚ), (68651 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (61 / 16 : ℚ), (72227 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (31 / 8 : ℚ), (7597 / 2 : ℚ), .directW⟩,
    ⟨18, 4, (63 / 16 : ℚ), (15977 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (4 : ℚ), (41991 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (65 / 16 : ℚ), (88267 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (33 / 8 : ℚ), (23187 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (67 / 16 : ℚ), (19487 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (17 / 4 : ℚ), (20467 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (69 / 16 : ℚ), (107459 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (35 / 8 : ℚ), (28204 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (71 / 16 : ℚ), (29604 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (9 / 2 : ℚ), (124269 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (73 / 16 : ℚ), (130387 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (37 / 8 : ℚ), (68389 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (75 / 16 : ℚ), (143459 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (19 / 4 : ℚ), (75219 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (77 / 16 : ℚ), (157729 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (39 / 8 : ℚ), (33069 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (79 / 16 : ℚ), (173303 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (5 : ℚ), (45403 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (81 / 16 : ℚ), (19029 / 2 : ℚ), .directW⟩,
    ⟨18, 4, (41 / 8 : ℚ), (39871 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (83 / 16 : ℚ), (104409 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (21 / 4 : ℚ), (109349 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (85 / 16 : ℚ), (45803 / 4 : ℚ), .directW⟩,
    ⟨18, 4, (43 / 8 : ℚ), (119893 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (87 / 16 : ℚ), (62757 / 5 : ℚ), .directW⟩,
    ⟨18, 4, (11 / 2 : ℚ), (262761 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (6 : ℚ), (377029 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (13 / 2 : ℚ), (537229 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (7 : ℚ), (760971 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (15 / 2 : ℚ), (536197 / 10 : ℚ), .directW⟩,
    ⟨18, 4, (8 : ℚ), (1504549 / 20 : ℚ), .directW⟩,
    ⟨18, 4, (17 / 2 : ℚ), (2102609 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (29 / 16 : ℚ), (48011 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (15 / 8 : ℚ), (24911 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (31 / 16 : ℚ), (25821 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (2 : ℚ), (53483 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (33 / 16 : ℚ), (11067 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (17 / 8 : ℚ), (572 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (35 / 16 : ℚ), (59081 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (9 / 4 : ℚ), (15242 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (37 / 16 : ℚ), (31437 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (19 / 8 : ℚ), (64783 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (39 / 16 : ℚ), (66711 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (5 / 2 : ℚ), (68641 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (41 / 16 : ℚ), (17647 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (21 / 8 : ℚ), (72539 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (43 / 16 : ℚ), (14901 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (11 / 4 : ℚ), (76473 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (45 / 16 : ℚ), (39227 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 5, (23 / 8 : ℚ), (81493 / 100 : ℚ), .directW⟩,
    ⟨18, 5, (47 / 16 : ℚ), (43083 / 50 : ℚ), .directW⟩,
    ⟨18, 5, (3 : ℚ), (91067 / 100 : ℚ), .directW⟩,
    ⟨18, 5, (49 / 16 : ℚ), (24051 / 25 : ℚ), .directW⟩,
    ⟨18, 5, (25 / 8 : ℚ), (10159 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (51 / 16 : ℚ), (10723 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (13 / 4 : ℚ), (5657 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (53 / 16 : ℚ), (5967 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (27 / 8 : ℚ), (5033 / 4 : ℚ), .directW⟩,
    ⟨18, 5, (55 / 16 : ℚ), (5305 / 4 : ℚ), .directW⟩,
    ⟨18, 5, (7 / 2 : ℚ), (27949 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (57 / 16 : ℚ), (29439 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (29 / 8 : ℚ), (1550 : ℚ), .directW⟩,
    ⟨18, 5, (59 / 16 : ℚ), (32633 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (15 / 4 : ℚ), (34343 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (61 / 16 : ℚ), (9033 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (31 / 8 : ℚ), (9501 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (63 / 16 : ℚ), (39963 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (4 : ℚ), (10503 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (65 / 16 : ℚ), (11039 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (33 / 8 : ℚ), (46397 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (67 / 16 : ℚ), (24371 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (17 / 4 : ℚ), (51193 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (69 / 16 : ℚ), (53757 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (35 / 8 : ℚ), (56437 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (71 / 16 : ℚ), (29619 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (9 / 2 : ℚ), (31083 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (73 / 16 : ℚ), (32613 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (37 / 8 : ℚ), (17106 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (75 / 16 : ℚ), (35883 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (19 / 4 : ℚ), (75257 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (77 / 16 : ℚ), (19726 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (39 / 8 : ℚ), (41357 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (79 / 16 : ℚ), (17339 / 4 : ℚ), .directW⟩,
    ⟨18, 5, (5 : ℚ), (22713 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (81 / 16 : ℚ), (95193 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (41 / 8 : ℚ), (24932 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (83 / 16 : ℚ), (52231 / 10 : ℚ), .directW⟩,
    ⟨18, 5, (21 / 4 : ℚ), (21881 / 4 : ℚ), .directW⟩,
    ⟨18, 5, (85 / 16 : ℚ), (22913 / 4 : ℚ), .directW⟩,
    ⟨18, 5, (43 / 8 : ℚ), (119953 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (87 / 16 : ℚ), (125577 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (11 / 2 : ℚ), (131447 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (6 : ℚ), (18861 / 2 : ℚ), .directW⟩,
    ⟨18, 5, (13 / 2 : ℚ), (268751 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (7 : ℚ), (380679 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (15 / 2 : ℚ), (536469 / 20 : ℚ), .directW⟩,
    ⟨18, 5, (8 : ℚ), (188164 / 5 : ℚ), .directW⟩,
    ⟨18, 5, (17 / 2 : ℚ), (525919 / 10 : ℚ), .directW⟩,
    ⟨18, 6, (17 / 8 : ℚ), (18771 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (35 / 16 : ℚ), (38777 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (9 / 4 : ℚ), (8003 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (37 / 16 : ℚ), (20633 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (19 / 8 : ℚ), (42519 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (39 / 16 : ℚ), (8757 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (5 / 2 : ℚ), (11263 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (41 / 16 : ℚ), (4633 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (21 / 8 : ℚ), (4761 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (43 / 16 : ℚ), (489 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (11 / 4 : ℚ), (12548 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (45 / 16 : ℚ), (12873 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (23 / 8 : ℚ), (10559 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (47 / 16 : ℚ), (10821 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (3 : ℚ), (55417 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (49 / 16 : ℚ), (14184 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (25 / 8 : ℚ), (14514 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (51 / 16 : ℚ), (11877 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (13 / 4 : ℚ), (60713 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (53 / 16 : ℚ), (15512 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (27 / 8 : ℚ), (15846 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 6, (55 / 16 : ℚ), (33173 / 50 : ℚ), .directW⟩,
    ⟨18, 6, (7 / 2 : ℚ), (17477 / 25 : ℚ), .directW⟩,
    ⟨18, 6, (57 / 16 : ℚ), (14727 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (29 / 8 : ℚ), (77539 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (59 / 16 : ℚ), (20406 / 25 : ℚ), .directW⟩,
    ⟨18, 6, (15 / 4 : ℚ), (85901 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (61 / 16 : ℚ), (22594 / 25 : ℚ), .directW⟩,
    ⟨18, 6, (31 / 8 : ℚ), (95059 / 100 : ℚ), .directW⟩,
    ⟨18, 6, (63 / 16 : ℚ), (49979 / 50 : ℚ), .directW⟩,
    ⟨18, 6, (4 : ℚ), (21017 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (65 / 16 : ℚ), (22089 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (33 / 8 : ℚ), (2321 / 2 : ℚ), .directW⟩,
    ⟨18, 6, (67 / 16 : ℚ), (24383 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (17 / 4 : ℚ), (25609 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (69 / 16 : ℚ), (6723 / 5 : ℚ), .directW⟩,
    ⟨18, 6, (35 / 8 : ℚ), (7058 / 5 : ℚ), .directW⟩,
    ⟨18, 6, (71 / 16 : ℚ), (14817 / 10 : ℚ), .directW⟩,
    ⟨18, 6, (9 / 2 : ℚ), (31099 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (73 / 16 : ℚ), (32629 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (37 / 8 : ℚ), (34229 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (75 / 16 : ℚ), (35901 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (19 / 4 : ℚ), (37647 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (77 / 16 : ℚ), (9868 / 5 : ℚ), .directW⟩,
    ⟨18, 6, (39 / 8 : ℚ), (20689 / 10 : ℚ), .directW⟩,
    ⟨18, 6, (79 / 16 : ℚ), (43369 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (5 : ℚ), (45449 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (81 / 16 : ℚ), (47621 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (41 / 8 : ℚ), (49889 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (83 / 16 : ℚ), (52257 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (21 / 4 : ℚ), (5473 / 2 : ℚ), .directW⟩,
    ⟨18, 6, (85 / 16 : ℚ), (57311 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (43 / 8 : ℚ), (60007 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (87 / 16 : ℚ), (3141 : ℚ), .directW⟩,
    ⟨18, 6, (11 / 2 : ℚ), (65757 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (6 : ℚ), (94353 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (13 / 2 : ℚ), (134443 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (7 : ℚ), (47609 / 5 : ℚ), .directW⟩,
    ⟨18, 6, (15 / 2 : ℚ), (268371 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (8 : ℚ), (376519 / 20 : ℚ), .directW⟩,
    ⟨18, 6, (17 / 2 : ℚ), (263093 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (5 / 2 : ℚ), (29569 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (41 / 16 : ℚ), (7602 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (21 / 8 : ℚ), (7812 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (43 / 16 : ℚ), (6419 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (11 / 4 : ℚ), (32943 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (45 / 16 : ℚ), (8449 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (23 / 8 : ℚ), (34651 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (47 / 16 : ℚ), (35511 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (3 : ℚ), (9093 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (49 / 16 : ℚ), (18619 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (25 / 8 : ℚ), (9526 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (51 / 16 : ℚ), (38977 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (13 / 4 : ℚ), (9962 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (53 / 16 : ℚ), (1629 / 4 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (27 / 8 : ℚ), (20801 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (55 / 16 : ℚ), (21241 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (7 / 2 : ℚ), (10841 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (57 / 16 : ℚ), (22123 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (29 / 8 : ℚ), (11282 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (59 / 16 : ℚ), (46009 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (15 / 4 : ℚ), (11723 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (61 / 16 : ℚ), (47773 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (31 / 8 : ℚ), (12164 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 7, (63 / 16 : ℚ), (12501 / 25 : ℚ), .directW⟩,
    ⟨18, 7, (4 : ℚ), (52569 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (65 / 16 : ℚ), (55251 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (33 / 8 : ℚ), (14514 / 25 : ℚ), .directW⟩,
    ⟨18, 7, (67 / 16 : ℚ), (6099 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (17 / 4 : ℚ), (64057 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (69 / 16 : ℚ), (16816 / 25 : ℚ), .directW⟩,
    ⟨18, 7, (35 / 8 : ℚ), (70617 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (71 / 16 : ℚ), (74123 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (9 / 2 : ℚ), (38893 / 50 : ℚ), .directW⟩,
    ⟨18, 7, (73 / 16 : ℚ), (20404 / 25 : ℚ), .directW⟩,
    ⟨18, 7, (37 / 8 : ℚ), (85617 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (75 / 16 : ℚ), (89799 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (19 / 4 : ℚ), (94167 / 100 : ℚ), .directW⟩,
    ⟨18, 7, (77 / 16 : ℚ), (9873 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (39 / 8 : ℚ), (20699 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (79 / 16 : ℚ), (4339 / 4 : ℚ), .directW⟩,
    ⟨18, 7, (5 : ℚ), (5684 / 5 : ℚ), .directW⟩,
    ⟨18, 7, (81 / 16 : ℚ), (11911 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (41 / 8 : ℚ), (24957 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (83 / 16 : ℚ), (13071 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (21 / 4 : ℚ), (27379 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (85 / 16 : ℚ), (2867 / 2 : ℚ), .directW⟩,
    ⟨18, 7, (43 / 8 : ℚ), (15009 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (87 / 16 : ℚ), (15713 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (11 / 2 : ℚ), (6579 / 4 : ℚ), .directW⟩,
    ⟨18, 7, (6 : ℚ), (2360 : ℚ), .directW⟩,
    ⟨18, 7, (13 / 2 : ℚ), (16814 / 5 : ℚ), .directW⟩,
    ⟨18, 7, (7 : ℚ), (47633 / 10 : ℚ), .directW⟩,
    ⟨18, 7, (15 / 2 : ℚ), (134253 / 20 : ℚ), .directW⟩,
    ⟨18, 7, (8 : ℚ), (37671 / 4 : ℚ), .directW⟩,
    ⟨18, 7, (17 / 2 : ℚ), (131613 / 10 : ℚ), .directW⟩,
    ⟨18, 8, (47 / 16 : ℚ), (23307 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (3 : ℚ), (5968 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (49 / 16 : ℚ), (24441 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (25 / 8 : ℚ), (25009 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (51 / 16 : ℚ), (12791 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (13 / 4 : ℚ), (13077 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (53 / 16 : ℚ), (26729 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (27 / 8 : ℚ), (5461 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (55 / 16 : ℚ), (13941 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (7 / 2 : ℚ), (28461 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (57 / 16 : ℚ), (1452 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (29 / 8 : ℚ), (29619 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (59 / 16 : ℚ), (15099 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (15 / 4 : ℚ), (30777 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (61 / 16 : ℚ), (6271 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (31 / 8 : ℚ), (6387 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (63 / 16 : ℚ), (32513 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (4 : ℚ), (8273 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (65 / 16 : ℚ), (33671 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (33 / 8 : ℚ), (685 / 2 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (67 / 16 : ℚ), (34829 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (17 / 4 : ℚ), (8852 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (69 / 16 : ℚ), (17993 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (35 / 8 : ℚ), (7313 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (71 / 16 : ℚ), (9286 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 8, (9 / 2 : ℚ), (38913 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (73 / 16 : ℚ), (10207 / 25 : ℚ), .directW⟩,
    ⟨18, 8, (37 / 8 : ℚ), (4283 / 10 : ℚ), .directW⟩,
    ⟨18, 8, (75 / 16 : ℚ), (22461 / 50 : ℚ), .directW⟩,
    ⟨18, 8, (19 / 4 : ℚ), (47107 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (77 / 16 : ℚ), (4939 / 10 : ℚ), .directW⟩,
    ⟨18, 8, (39 / 8 : ℚ), (2071 / 4 : ℚ), .directW⟩,
    ⟨18, 8, (79 / 16 : ℚ), (54267 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (5 : ℚ), (56869 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (81 / 16 : ℚ), (29793 / 50 : ℚ), .directW⟩,
    ⟨18, 8, (41 / 8 : ℚ), (2497 / 4 : ℚ), .directW⟩,
    ⟨18, 8, (83 / 16 : ℚ), (16347 / 25 : ℚ), .directW⟩,
    ⟨18, 8, (21 / 4 : ℚ), (34241 / 50 : ℚ), .directW⟩,
    ⟨18, 8, (85 / 16 : ℚ), (17928 / 25 : ℚ), .directW⟩,
    ⟨18, 8, (43 / 8 : ℚ), (15017 / 20 : ℚ), .directW⟩,
    ⟨18, 8, (87 / 16 : ℚ), (15721 / 20 : ℚ), .directW⟩,
    ⟨18, 8, (11 / 2 : ℚ), (82279 / 100 : ℚ), .directW⟩,
    ⟨18, 8, (6 : ℚ), (5903 / 5 : ℚ), .directW⟩,
    ⟨18, 8, (13 / 2 : ℚ), (6729 / 4 : ℚ), .directW⟩,
    ⟨18, 8, (7 : ℚ), (47657 / 20 : ℚ), .directW⟩,
    ⟨18, 8, (15 / 2 : ℚ), (3358 : ℚ), .directW⟩,
    ⟨18, 8, (8 : ℚ), (18845 / 4 : ℚ), .directW⟩,
    ⟨18, 8, (17 / 2 : ℚ), (6584 : ℚ), .directW⟩,
    ⟨18, 9, (27 / 8 : ℚ), (17921 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (55 / 16 : ℚ), (183 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (7 / 2 : ℚ), (934 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (57 / 16 : ℚ), (953 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (29 / 8 : ℚ), (972 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (59 / 16 : ℚ), (991 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (15 / 4 : ℚ), (202 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (61 / 16 : ℚ), (1029 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (31 / 8 : ℚ), (1048 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (63 / 16 : ℚ), (1067 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (4 : ℚ), (21719 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (65 / 16 : ℚ), (221 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (33 / 8 : ℚ), (22479 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (67 / 16 : ℚ), (22859 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (17 / 4 : ℚ), (23239 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (69 / 16 : ℚ), (23619 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (35 / 8 : ℚ), (23999 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (71 / 16 : ℚ), (24379 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (9 / 2 : ℚ), (24759 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (73 / 16 : ℚ), (25139 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (37 / 8 : ℚ), (25519 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (75 / 16 : ℚ), (25899 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (19 / 4 : ℚ), (26279 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (77 / 16 : ℚ), (26659 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (39 / 8 : ℚ), (27039 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (79 / 16 : ℚ), (13709 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 9, (5 : ℚ), (28449 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (81 / 16 : ℚ), (7452 / 25 : ℚ), .directW⟩,
    ⟨18, 9, (41 / 8 : ℚ), (7807 / 25 : ℚ), .directW⟩,
    ⟨18, 9, (83 / 16 : ℚ), (3271 / 10 : ℚ), .directW⟩,
    ⟨18, 9, (21 / 4 : ℚ), (17129 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (85 / 16 : ℚ), (17937 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (43 / 8 : ℚ), (37561 / 100 : ℚ), .directW⟩,
    ⟨18, 9, (87 / 16 : ℚ), (19661 / 50 : ℚ), .directW⟩,
    ⟨18, 9, (11 / 2 : ℚ), (2058 / 5 : ℚ), .directW⟩,
    ⟨18, 9, (6 : ℚ), (2953 / 5 : ℚ), .directW⟩,
    ⟨18, 9, (13 / 2 : ℚ), (16831 / 20 : ℚ), .directW⟩,
    ⟨18, 9, (7 : ℚ), (1192 : ℚ), .directW⟩,
    ⟨18, 9, (15 / 2 : ℚ), (33597 / 20 : ℚ), .directW⟩,
    ⟨18, 9, (8 : ℚ), (11784 / 5 : ℚ), .directW⟩,
    ⟨18, 9, (17 / 2 : ℚ), (65873 / 20 : ℚ), .directW⟩,
    ⟨18, 10, (5 / 8 : ℚ), (1093 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (3 / 4 : ℚ), (1251 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (7 / 8 : ℚ), (1421 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (1 : ℚ), (3201 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (9 / 8 : ℚ), (894 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (5 / 4 : ℚ), (793 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (11 / 8 : ℚ), (873 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (3 / 2 : ℚ), (4777 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (25 / 16 : ℚ), (2493 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (13 / 8 : ℚ), (2599 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (27 / 16 : ℚ), (5413 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (7 / 4 : ℚ), (5629 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (29 / 16 : ℚ), (5847 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (15 / 8 : ℚ), (1517 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (31 / 16 : ℚ), (6289 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (2 : ℚ), (3257 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (33 / 16 : ℚ), (6739 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (17 / 8 : ℚ), (3483 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (35 / 16 : ℚ), (1799 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (9 / 4 : ℚ), (297 / 4 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (37 / 16 : ℚ), (3829 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (19 / 8 : ℚ), (789 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (39 / 16 : ℚ), (325 / 4 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (5 / 2 : ℚ), (418 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (41 / 16 : ℚ), (8597 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (21 / 8 : ℚ), (1767 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (43 / 16 : ℚ), (4537 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (11 / 4 : ℚ), (4657 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (45 / 16 : ℚ), (1911 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (23 / 8 : ℚ), (9797 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (47 / 16 : ℚ), (502 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (3 : ℚ), (10283 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (49 / 16 : ℚ), (2632 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (25 / 8 : ℚ), (10773 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (51 / 16 : ℚ), (551 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (13 / 4 : ℚ), (5633 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (53 / 16 : ℚ), (5757 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (27 / 8 : ℚ), (5881 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (55 / 16 : ℚ), (12011 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (7 / 2 : ℚ), (613 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (57 / 16 : ℚ), (1251 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (29 / 8 : ℚ), (12759 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (59 / 16 : ℚ), (3252 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (15 / 4 : ℚ), (6629 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (61 / 16 : ℚ), (13507 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (31 / 8 : ℚ), (13757 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (63 / 16 : ℚ), (7003 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (4 : ℚ), (2851 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (65 / 16 : ℚ), (2901 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (33 / 8 : ℚ), (7377 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (67 / 16 : ℚ), (15003 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (17 / 4 : ℚ), (15253 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (69 / 16 : ℚ), (7751 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (35 / 8 : ℚ), (15751 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (71 / 16 : ℚ), (16001 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (9 / 2 : ℚ), (325 / 2 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (73 / 16 : ℚ), (165 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (37 / 8 : ℚ), (16749 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (75 / 16 : ℚ), (8499 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (19 / 4 : ℚ), (4312 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (77 / 16 : ℚ), (17497 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (39 / 8 : ℚ), (8873 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (79 / 16 : ℚ), (4499 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (5 : ℚ), (3649 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (81 / 16 : ℚ), (9247 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (41 / 8 : ℚ), (4686 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (83 / 16 : ℚ), (18993 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (21 / 4 : ℚ), (9621 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (85 / 16 : ℚ), (4873 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (43 / 8 : ℚ), (19741 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (87 / 16 : ℚ), (19991 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 10, (11 / 2 : ℚ), (2059 / 10 : ℚ), .directW⟩,
    ⟨18, 10, (6 : ℚ), (5909 / 20 : ℚ), .directW⟩,
    ⟨18, 10, (13 / 2 : ℚ), (42099 / 100 : ℚ), .directW⟩,
    ⟨18, 10, (7 : ℚ), (14908 / 25 : ℚ), .directW⟩,
    ⟨18, 10, (15 / 2 : ℚ), (21009 / 25 : ℚ), .directW⟩,
    ⟨18, 10, (8 : ℚ), (1179 : ℚ), .directW⟩,
    ⟨18, 10, (17 / 2 : ℚ), (32953 / 20 : ℚ), .directW⟩,
    ⟨18, 11, (5 / 8 : ℚ), (717 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (3 / 4 : ℚ), (821 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (7 / 8 : ℚ), (373 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (1 : ℚ), (2101 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (9 / 8 : ℚ), (2347 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (5 / 4 : ℚ), (1301 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (11 / 8 : ℚ), (573 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (3 / 2 : ℚ), (627 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (25 / 16 : ℚ), (3273 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (13 / 8 : ℚ), (853 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (27 / 16 : ℚ), (888 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (7 / 4 : ℚ), (1847 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (29 / 16 : ℚ), (1919 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (15 / 8 : ℚ), (1991 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (31 / 16 : ℚ), (1032 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (2 : ℚ), (171 / 4 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (33 / 16 : ℚ), (4423 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (17 / 8 : ℚ), (1143 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (35 / 16 : ℚ), (4723 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (9 / 4 : ℚ), (4873 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (37 / 16 : ℚ), (2513 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (19 / 8 : ℚ), (2589 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (39 / 16 : ℚ), (5333 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (5 / 2 : ℚ), (5487 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (41 / 16 : ℚ), (2821 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (21 / 8 : ℚ), (2899 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (43 / 16 : ℚ), (1489 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (11 / 4 : ℚ), (6113 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (45 / 16 : ℚ), (6271 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (23 / 8 : ℚ), (643 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (47 / 16 : ℚ), (659 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (3 : ℚ), (6749 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (49 / 16 : ℚ), (691 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (25 / 8 : ℚ), (7071 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (51 / 16 : ℚ), (7233 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (13 / 4 : ℚ), (3697 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (53 / 16 : ℚ), (7557 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (27 / 8 : ℚ), (386 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (55 / 16 : ℚ), (7883 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (7 / 2 : ℚ), (8047 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (57 / 16 : ℚ), (821 / 10 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (29 / 8 : ℚ), (4187 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (59 / 16 : ℚ), (4269 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (15 / 4 : ℚ), (8701 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (61 / 16 : ℚ), (1773 / 20 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (31 / 8 : ℚ), (9029 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (63 / 16 : ℚ), (2298 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (4 : ℚ), (2339 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (65 / 16 : ℚ), (476 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (33 / 8 : ℚ), (9683 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (67 / 16 : ℚ), (9847 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (17 / 4 : ℚ), (10011 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (69 / 16 : ℚ), (5087 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (35 / 8 : ℚ), (5169 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (71 / 16 : ℚ), (5251 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (9 / 2 : ℚ), (5333 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (73 / 16 : ℚ), (10829 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (37 / 8 : ℚ), (10993 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (75 / 16 : ℚ), (2789 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (19 / 4 : ℚ), (566 / 5 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (77 / 16 : ℚ), (2871 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (39 / 8 : ℚ), (11647 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (79 / 16 : ℚ), (11811 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (5 : ℚ), (479 / 4 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (81 / 16 : ℚ), (6069 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (41 / 8 : ℚ), (6151 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (83 / 16 : ℚ), (6233 / 50 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (21 / 4 : ℚ), (12629 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (85 / 16 : ℚ), (12793 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (43 / 8 : ℚ), (12957 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (87 / 16 : ℚ), (13121 / 100 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (11 / 2 : ℚ), (3321 / 25 : ℚ), .schurWJensen⟩,
    ⟨18, 11, (6 : ℚ), (739 / 5 : ℚ), .directW⟩,
    ⟨18, 11, (13 / 2 : ℚ), (1053 / 5 : ℚ), .directW⟩,
    ⟨18, 11, (7 : ℚ), (29831 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (15 / 2 : ℚ), (42039 / 100 : ℚ), .directW⟩,
    ⟨18, 11, (8 : ℚ), (2949 / 5 : ℚ), .directW⟩,
    ⟨18, 11, (17 / 2 : ℚ), (3297 / 4 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCerts
