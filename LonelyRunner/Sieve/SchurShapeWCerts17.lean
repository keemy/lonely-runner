module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 17..17)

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

def botGrid_17_c1 : List GridPt := [
    ⟨49, 2048, 1, 2, 1, 1⟩,
    ⟨73, 2048, 1, 2, 1, 1⟩,
    ⟨87, 2048, 1, 2, 1, 1⟩,
    ⟨97, 2048, 1, 2, 1, 1⟩,
    ⟨13, 256, 1, 2, 1, 1⟩,
    ⟨219, 4096, 1, 2, 1, 1⟩,
    ⟨57, 1024, 1, 2, 1, 1⟩,
    ⟨59, 1024, 1, 2, 1, 1⟩,
    ⟨121, 2048, 1, 2, 1, 1⟩,
    ⟨247, 4096, 1, 2, 1, 1⟩,
    ⟨63, 1024, 1, 2, 1, 1⟩,
    ⟨1, 16, 1, 2, 1, 1⟩,
    ⟨259, 4096, 1, 2, 1, 1⟩,
    ⟨131, 2048, 1, 2, 1, 1⟩,
    ⟨265, 4096, 1, 2, 1, 1⟩,
    ⟨67, 1024, 1, 2, 1, 1⟩,
    ⟨271, 4096, 1, 2, 1, 1⟩,
    ⟨273, 4096, 1, 2, 1, 1⟩,
    ⟨275, 4096, 1, 2, 1, 1⟩,
    ⟨139, 2048, 1, 2, 1, 1⟩,
    ⟨35, 512, 1, 2, 1, 1⟩,
    ⟨141, 2048, 1, 2, 1, 1⟩,
    ⟨283, 4096, 1, 2, 1, 1⟩,
    ⟨285, 4096, 1, 2, 1, 1⟩,
    ⟨287, 4096, 1, 2, 1, 1⟩,
    ⟨289, 4096, 1, 2, 1, 1⟩,
    ⟨145, 2048, 1, 2, 1, 1⟩,
    ⟨73, 1024, 1, 2, 1, 1⟩,
    ⟨147, 2048, 1, 2, 1, 1⟩,
    ⟨37, 512, 1, 2, 1, 1⟩,
    ⟨297, 4096, 1, 2, 1, 1⟩,
    ⟨299, 4096, 1, 2, 1, 1⟩,
    ⟨301, 4096, 1, 2, 1, 1⟩,
    ⟨151, 2048, 1, 2, 1, 1⟩,
    ⟨19, 256, 1, 2, 1, 1⟩,
    ⟨153, 2048, 1, 2, 1, 1⟩,
    ⟨77, 1024, 1, 2, 1, 1⟩,
    ⟨155, 2048, 1, 2, 1, 1⟩,
    ⟨39, 512, 1, 2, 1, 1⟩,
    ⟨157, 2048, 1, 2, 1, 1⟩,
    ⟨79, 1024, 1, 2, 1, 1⟩,
    ⟨319, 4096, 1, 2, 1, 1⟩,
    ⟨321, 4096, 1, 2, 1, 1⟩,
    ⟨81, 1024, 1, 2, 1, 1⟩,
    ⟨327, 4096, 1, 2, 1, 1⟩,
    ⟨165, 2048, 1, 2, 1, 1⟩,
    ⟨333, 4096, 1, 2, 1, 1⟩,
    ⟨337, 4096, 1, 2, 1, 1⟩,
    ⟨171, 2048, 1, 2, 1, 1⟩,
    ⟨347, 4096, 1, 2, 1, 1⟩,
    ⟨11, 128, 1, 2, 1, 1⟩,
    ⟨359, 4096, 1, 2, 1, 1⟩,
    ⟨183, 2048, 1, 2, 1, 1⟩,
    ⟨47, 512, 1, 2, 1, 1⟩,
    ⟨387, 4096, 1, 2, 1, 1⟩,
    ⟨401, 4096, 1, 2, 1, 1⟩,
    ⟨419, 4096, 1, 2, 1, 1⟩,
    ⟨445, 4096, 1, 2, 1, 1⟩,
    ⟨15, 128, 1, 2, 1, 1⟩,
    ⟨535, 4096, 1, 2, 1, 1⟩,
    ⟨315, 2048, 1, 2, 1, 1⟩,
    ⟨411, 2048, 1, 2, 1, 1⟩,
    ⟨1351, 4096, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_17_c1 : checkBotGridOk 17 1 1 15503 10000 botGrid_17_c1 = true := by
  decide +kernel

def botGrid_17_copt : List GridPt := [
    ⟨25, 1024, 3, 4000, 2501, 2500⟩,
    ⟨149, 4096, 1, 800, 50033, 50000⟩,
    ⟨179, 4096, 1, 500, 12513, 12500⟩,
    ⟨25, 512, 9, 4000, 25029, 25000⟩,
    ⟨27, 512, 11, 4000, 50071, 50000⟩,
    ⟨227, 4096, 3, 1000, 50077, 50000⟩,
    ⟨237, 4096, 13, 4000, 12521, 12500⟩,
    ⟨245, 4096, 13, 4000, 12521, 12500⟩,
    ⟨63, 1024, 7, 2000, 5009, 5000⟩,
    ⟨129, 2048, 3, 800, 50097, 50000⟩,
    ⟨263, 4096, 3, 800, 50097, 50000⟩,
    ⟨267, 4096, 1, 250, 50103, 50000⟩,
    ⟨271, 4096, 1, 250, 50103, 50000⟩,
    ⟨275, 4096, 1, 250, 50103, 50000⟩,
    ⟨279, 4096, 17, 4000, 5011, 5000⟩,
    ⟨141, 2048, 17, 4000, 5011, 5000⟩,
    ⟨285, 4096, 9, 2000, 12529, 12500⟩,
    ⟨9, 128, 9, 2000, 12529, 12500⟩,
    ⟨145, 2048, 9, 2000, 12529, 12500⟩,
    ⟨293, 4096, 9, 2000, 12529, 12500⟩,
    ⟨295, 4096, 19, 4000, 25061, 25000⟩,
    ⟨149, 2048, 19, 4000, 25061, 25000⟩,
    ⟨75, 1024, 19, 4000, 25061, 25000⟩,
    ⟨151, 2048, 1, 200, 50129, 50000⟩,
    ⟨19, 256, 1, 200, 50129, 50000⟩,
    ⟨307, 4096, 1, 200, 50129, 50000⟩,
    ⟨309, 4096, 1, 200, 50129, 50000⟩,
    ⟨311, 4096, 21, 4000, 10027, 10000⟩,
    ⟨313, 4096, 21, 4000, 10027, 10000⟩,
    ⟨315, 4096, 21, 4000, 10027, 10000⟩,
    ⟨159, 2048, 21, 4000, 10027, 10000⟩,
    ⟨5, 64, 11, 2000, 25071, 25000⟩,
    ⟨161, 2048, 11, 2000, 25071, 25000⟩,
    ⟨325, 4096, 11, 2000, 25071, 25000⟩,
    ⟨327, 4096, 23, 4000, 12537, 12500⟩,
    ⟨165, 2048, 23, 4000, 12537, 12500⟩,
    ⟨83, 1024, 23, 4000, 12537, 12500⟩,
    ⟨335, 4096, 3, 500, 10031, 10000⟩,
    ⟨169, 2048, 3, 500, 10031, 10000⟩,
    ⟨341, 4096, 3, 500, 10031, 10000⟩,
    ⟨345, 4096, 1, 160, 50161, 50000⟩,
    ⟨349, 4096, 1, 160, 50161, 50000⟩,
    ⟨353, 4096, 13, 2000, 50167, 50000⟩,
    ⟨357, 4096, 27, 4000, 25087, 25000⟩,
    ⟨181, 2048, 27, 4000, 25087, 25000⟩,
    ⟨23, 256, 7, 1000, 2509, 2500⟩,
    ⟨187, 2048, 29, 4000, 50187, 50000⟩,
    ⟨381, 4096, 3, 400, 50193, 50000⟩,
    ⟨195, 2048, 31, 4000, 251, 250⟩,
    ⟨25, 256, 33, 4000, 12553, 12500⟩,
    ⟨103, 1024, 17, 2000, 50219, 50000⟩,
    ⟨427, 4096, 37, 4000, 25119, 25000⟩,
    ⟨223, 2048, 1, 100, 25129, 25000⟩,
    ⟨235, 2048, 11, 1000, 50283, 50000⟩,
    ⟨503, 4096, 1, 80, 25161, 25000⟩,
    ⟨551, 4096, 29, 2000, 25187, 25000⟩,
    ⟨311, 2048, 73, 4000, 50471, 50000⟩,
    ⟨185, 1024, 99, 4000, 50639, 50000⟩,
    ⟨119, 512, 77, 2000, 50997, 50000⟩,
    ⟨685, 2048, 9, 125, 51881, 50000⟩,
    ⟨2173, 4096, 633, 4000, 54227, 50000⟩,
    ⟨3269, 4096, 1301, 4000, 14769, 12500⟩,
    ⟨991, 1024, 15, 32, 15897, 12500⟩,
    ⟨1, 1, 1, 2, 12923, 10000⟩
  ]

theorem botGridOk_17_copt : checkBotGridOk 17 167 100 38653 25000 botGrid_17_copt = true := by
  decide +kernel

def botGrid_17_c115 : List GridPt := [
    ⟨99, 4096, 3, 4000, 25003, 25000⟩,
    ⟨147, 4096, 1, 800, 50009, 50000⟩,
    ⟨11, 256, 7, 4000, 50013, 50000⟩,
    ⟨49, 1024, 9, 4000, 3126, 3125⟩,
    ⟨105, 2048, 1, 400, 25009, 25000⟩,
    ⟨221, 4096, 11, 4000, 2501, 2500⟩,
    ⟨115, 2048, 3, 1000, 50021, 50000⟩,
    ⟨119, 2048, 13, 4000, 50023, 50000⟩,
    ⟨61, 1024, 13, 4000, 50023, 50000⟩,
    ⟨125, 2048, 7, 2000, 2001, 2000⟩,
    ⟨127, 2048, 7, 2000, 2001, 2000⟩,
    ⟨129, 2048, 3, 800, 50027, 50000⟩,
    ⟨131, 2048, 3, 800, 50027, 50000⟩,
    ⟨133, 2048, 3, 800, 50027, 50000⟩,
    ⟨269, 4096, 1, 250, 12507, 12500⟩,
    ⟨271, 4096, 1, 250, 12507, 12500⟩,
    ⟨137, 2048, 1, 250, 12507, 12500⟩,
    ⟨277, 4096, 17, 4000, 5003, 5000⟩,
    ⟨279, 4096, 17, 4000, 5003, 5000⟩,
    ⟨281, 4096, 17, 4000, 5003, 5000⟩,
    ⟨283, 4096, 17, 4000, 5003, 5000⟩,
    ⟨285, 4096, 9, 2000, 3127, 3125⟩,
    ⟨287, 4096, 9, 2000, 3127, 3125⟩,
    ⟨289, 4096, 9, 2000, 3127, 3125⟩,
    ⟨291, 4096, 9, 2000, 3127, 3125⟩,
    ⟨293, 4096, 9, 2000, 3127, 3125⟩,
    ⟨295, 4096, 19, 4000, 25017, 25000⟩,
    ⟨37, 512, 19, 4000, 25017, 25000⟩,
    ⟨149, 2048, 19, 4000, 25017, 25000⟩,
    ⟨75, 1024, 19, 4000, 25017, 25000⟩,
    ⟨151, 2048, 1, 200, 10007, 10000⟩,
    ⟨19, 256, 1, 200, 10007, 10000⟩,
    ⟨305, 4096, 1, 200, 10007, 10000⟩,
    ⟨307, 4096, 1, 200, 10007, 10000⟩,
    ⟨309, 4096, 1, 200, 10007, 10000⟩,
    ⟨311, 4096, 21, 4000, 50037, 50000⟩,
    ⟨313, 4096, 21, 4000, 50037, 50000⟩,
    ⟨315, 4096, 21, 4000, 50037, 50000⟩,
    ⟨317, 4096, 21, 4000, 50037, 50000⟩,
    ⟨5, 64, 11, 2000, 50039, 50000⟩,
    ⟨161, 2048, 11, 2000, 50039, 50000⟩,
    ⟨325, 4096, 11, 2000, 50039, 50000⟩,
    ⟨327, 4096, 23, 4000, 50041, 50000⟩,
    ⟨165, 2048, 23, 4000, 50041, 50000⟩,
    ⟨333, 4096, 23, 4000, 50041, 50000⟩,
    ⟨337, 4096, 3, 500, 25021, 25000⟩,
    ⟨341, 4096, 3, 500, 25021, 25000⟩,
    ⟨345, 4096, 1, 160, 12511, 12500⟩,
    ⟨175, 2048, 13, 2000, 25023, 25000⟩,
    ⟨355, 4096, 13, 2000, 25023, 25000⟩,
    ⟨181, 2048, 27, 4000, 3128, 3125⟩,
    ⟨369, 4096, 7, 1000, 50049, 50000⟩,
    ⟨189, 2048, 29, 4000, 50051, 50000⟩,
    ⟨97, 1024, 31, 4000, 10011, 10000⟩,
    ⟨401, 4096, 33, 4000, 25029, 25000⟩,
    ⟨209, 2048, 7, 800, 25031, 25000⟩,
    ⟨55, 512, 39, 4000, 50069, 50000⟩,
    ⟨235, 2048, 11, 1000, 50077, 50000⟩,
    ⟨257, 2048, 51, 4000, 5009, 5000⟩,
    ⟨585, 4096, 13, 800, 25057, 25000⟩,
    ⟨355, 2048, 23, 1000, 50161, 50000⟩,
    ⟨61, 256, 1, 25, 50281, 50000⟩,
    ⟨1715, 4096, 211, 2000, 50743, 50000⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_17_c115 : checkBotGridOk 17 23 20 77467 50000 botGrid_17_c115 = true := by
  decide +kernel

def botGrid_17_c125 : List GridPt := [
    ⟨99, 4096, 3, 4000, 50009, 50000⟩,
    ⟨147, 4096, 1, 800, 25007, 25000⟩,
    ⟨11, 256, 7, 4000, 2501, 2500⟩,
    ⟨197, 4096, 9, 4000, 25013, 25000⟩,
    ⟨211, 4096, 1, 400, 12507, 12500⟩,
    ⟨223, 4096, 11, 4000, 50031, 50000⟩,
    ⟨29, 512, 3, 1000, 25017, 25000⟩,
    ⟨239, 4096, 13, 4000, 50037, 50000⟩,
    ⟨123, 2048, 13, 4000, 50037, 50000⟩,
    ⟨251, 4096, 7, 2000, 1251, 1250⟩,
    ⟨1, 16, 7, 2000, 1251, 1250⟩,
    ⟨65, 1024, 3, 800, 25021, 25000⟩,
    ⟨33, 512, 3, 800, 25021, 25000⟩,
    ⟨267, 4096, 1, 250, 10009, 10000⟩,
    ⟨271, 4096, 1, 250, 10009, 10000⟩,
    ⟨273, 4096, 1, 250, 10009, 10000⟩,
    ⟨69, 1024, 17, 4000, 3128, 3125⟩,
    ⟨279, 4096, 17, 4000, 3128, 3125⟩,
    ⟨281, 4096, 17, 4000, 3128, 3125⟩,
    ⟨283, 4096, 17, 4000, 3128, 3125⟩,
    ⟨143, 2048, 9, 2000, 50051, 50000⟩,
    ⟨9, 128, 9, 2000, 50051, 50000⟩,
    ⟨145, 2048, 9, 2000, 50051, 50000⟩,
    ⟨73, 1024, 9, 2000, 50051, 50000⟩,
    ⟨147, 2048, 19, 4000, 25027, 25000⟩,
    ⟨295, 4096, 19, 4000, 25027, 25000⟩,
    ⟨297, 4096, 19, 4000, 25027, 25000⟩,
    ⟨299, 4096, 19, 4000, 25027, 25000⟩,
    ⟨301, 4096, 19, 4000, 25027, 25000⟩,
    ⟨303, 4096, 1, 200, 6257, 6250⟩,
    ⟨305, 4096, 1, 200, 6257, 6250⟩,
    ⟨153, 2048, 1, 200, 6257, 6250⟩,
    ⟨77, 1024, 1, 200, 6257, 6250⟩,
    ⟨155, 2048, 1, 200, 6257, 6250⟩,
    ⟨39, 512, 21, 4000, 50059, 50000⟩,
    ⟨157, 2048, 21, 4000, 50059, 50000⟩,
    ⟨79, 1024, 21, 4000, 50059, 50000⟩,
    ⟨319, 4096, 11, 2000, 25031, 25000⟩,
    ⟨321, 4096, 11, 2000, 25031, 25000⟩,
    ⟨323, 4096, 11, 2000, 25031, 25000⟩,
    ⟨163, 2048, 11, 2000, 25031, 25000⟩,
    ⟨41, 512, 23, 4000, 10013, 10000⟩,
    ⟨331, 4096, 23, 4000, 10013, 10000⟩,
    ⟨167, 2048, 23, 4000, 10013, 10000⟩,
    ⟨169, 2048, 3, 500, 50067, 50000⟩,
    ⟨171, 2048, 1, 160, 5007, 5000⟩,
    ⟨173, 2048, 1, 160, 5007, 5000⟩,
    ⟨175, 2048, 13, 2000, 50073, 50000⟩,
    ⟨355, 4096, 13, 2000, 50073, 50000⟩,
    ⟨361, 4096, 27, 4000, 12519, 12500⟩,
    ⟨23, 256, 7, 1000, 50079, 50000⟩,
    ⟨47, 512, 29, 4000, 50081, 50000⟩,
    ⟨385, 4096, 3, 400, 12521, 12500⟩,
    ⟨397, 4096, 1, 125, 5009, 5000⟩,
    ⟨411, 4096, 17, 2000, 10019, 10000⟩,
    ⟨215, 2048, 37, 4000, 6263, 6250⟩,
    ⟨227, 2048, 41, 4000, 10023, 10000⟩,
    ⟨489, 4096, 47, 4000, 12533, 12500⟩,
    ⟨135, 1024, 7, 500, 50157, 50000⟩,
    ⟨623, 4096, 73, 4000, 10041, 10000⟩,
    ⟨773, 4096, 107, 4000, 503, 500⟩,
    ⟨1101, 4096, 99, 2000, 12639, 12500⟩,
    ⟨247, 512, 269, 2000, 12881, 12500⟩,
    ⟨1, 1, 1, 2, 27951, 25000⟩
  ]

theorem botGridOk_17_c125 : checkBotGridOk 17 5 4 3871 2500 botGrid_17_c125 = true := by
  decide +kernel

def botGrid_17_c138 : List GridPt := [
    ⟨99, 4096, 3, 4000, 50013, 50000⟩,
    ⟨37, 1024, 1, 800, 50021, 50000⟩,
    ⟨177, 4096, 7, 4000, 50029, 50000⟩,
    ⟨99, 2048, 9, 4000, 50037, 50000⟩,
    ⟨213, 4096, 1, 400, 50041, 50000⟩,
    ⟨7, 128, 11, 4000, 10009, 10000⟩,
    ⟨233, 4096, 3, 1000, 50049, 50000⟩,
    ⟨241, 4096, 13, 4000, 50053, 50000⟩,
    ⟨31, 512, 7, 2000, 50057, 50000⟩,
    ⟨253, 4096, 7, 2000, 50057, 50000⟩,
    ⟨129, 2048, 3, 800, 50061, 50000⟩,
    ⟨131, 2048, 3, 800, 50061, 50000⟩,
    ⟨133, 2048, 3, 800, 50061, 50000⟩,
    ⟨135, 2048, 1, 250, 10013, 10000⟩,
    ⟨273, 4096, 1, 250, 10013, 10000⟩,
    ⟨69, 1024, 17, 4000, 50069, 50000⟩,
    ⟨279, 4096, 17, 4000, 50069, 50000⟩,
    ⟨281, 4096, 17, 4000, 50069, 50000⟩,
    ⟨71, 1024, 17, 4000, 50069, 50000⟩,
    ⟨143, 2048, 9, 2000, 50073, 50000⟩,
    ⟨9, 128, 9, 2000, 50073, 50000⟩,
    ⟨291, 4096, 9, 2000, 50073, 50000⟩,
    ⟨293, 4096, 9, 2000, 50073, 50000⟩,
    ⟨295, 4096, 19, 4000, 50077, 50000⟩,
    ⟨297, 4096, 19, 4000, 50077, 50000⟩,
    ⟨299, 4096, 19, 4000, 50077, 50000⟩,
    ⟨301, 4096, 19, 4000, 50077, 50000⟩,
    ⟨303, 4096, 1, 200, 50081, 50000⟩,
    ⟨19, 256, 1, 200, 50081, 50000⟩,
    ⟨153, 2048, 1, 200, 50081, 50000⟩,
    ⟨77, 1024, 1, 200, 50081, 50000⟩,
    ⟨155, 2048, 1, 200, 50081, 50000⟩,
    ⟨39, 512, 21, 4000, 10017, 10000⟩,
    ⟨157, 2048, 21, 4000, 10017, 10000⟩,
    ⟨79, 1024, 21, 4000, 10017, 10000⟩,
    ⟨159, 2048, 21, 4000, 10017, 10000⟩,
    ⟨321, 4096, 11, 2000, 50089, 50000⟩,
    ⟨323, 4096, 11, 2000, 50089, 50000⟩,
    ⟨325, 4096, 11, 2000, 50089, 50000⟩,
    ⟨41, 512, 23, 4000, 50093, 50000⟩,
    ⟨331, 4096, 23, 4000, 50093, 50000⟩,
    ⟨333, 4096, 23, 4000, 50093, 50000⟩,
    ⟨337, 4096, 3, 500, 50097, 50000⟩,
    ⟨85, 1024, 3, 500, 50097, 50000⟩,
    ⟨43, 512, 1, 160, 50101, 50000⟩,
    ⟨87, 1024, 1, 160, 50101, 50000⟩,
    ⟨11, 128, 13, 2000, 10021, 10000⟩,
    ⟨357, 4096, 27, 4000, 50109, 50000⟩,
    ⟨363, 4096, 27, 4000, 50109, 50000⟩,
    ⟨369, 4096, 7, 1000, 50113, 50000⟩,
    ⟨377, 4096, 29, 4000, 50117, 50000⟩,
    ⟨385, 4096, 3, 400, 50121, 50000⟩,
    ⟨99, 1024, 1, 125, 50129, 50000⟩,
    ⟨409, 4096, 17, 2000, 25069, 25000⟩,
    ⟨213, 2048, 37, 4000, 1003, 1000⟩,
    ⟨447, 4096, 1, 100, 25081, 25000⟩,
    ⟨119, 1024, 9, 800, 25091, 25000⟩,
    ⟨517, 4096, 13, 1000, 5021, 5000⟩,
    ⟨145, 1024, 2, 125, 50259, 50000⟩,
    ⟨171, 1024, 43, 2000, 12587, 12500⟩,
    ⟨881, 4096, 67, 2000, 50543, 50000⟩,
    ⟨41, 128, 267, 4000, 51087, 50000⟩,
    ⟨2353, 4096, 363, 2000, 53011, 50000⟩,
    ⟨1, 1, 1, 2, 58737, 50000⟩
  ]

theorem botGridOk_17_c138 : checkBotGridOk 17 69 50 7739 5000 botGrid_17_c138 = true := by
  decide +kernel

def botGrid_17_c150 : List GridPt := [
    ⟨25, 1024, 3, 4000, 3126, 3125⟩,
    ⟨37, 1024, 1, 800, 25013, 25000⟩,
    ⟨89, 2048, 7, 4000, 12509, 12500⟩,
    ⟨199, 4096, 9, 4000, 25023, 25000⟩,
    ⟨107, 2048, 1, 400, 50051, 50000⟩,
    ⟨113, 2048, 11, 4000, 6257, 6250⟩,
    ⟨235, 4096, 3, 1000, 50061, 50000⟩,
    ⟨243, 4096, 13, 4000, 25033, 25000⟩,
    ⟨249, 4096, 7, 2000, 6259, 6250⟩,
    ⟨255, 4096, 7, 2000, 6259, 6250⟩,
    ⟨65, 1024, 3, 800, 50077, 50000⟩,
    ⟨33, 512, 3, 800, 50077, 50000⟩,
    ⟨67, 1024, 1, 250, 25041, 25000⟩,
    ⟨17, 256, 1, 250, 25041, 25000⟩,
    ⟨275, 4096, 1, 250, 25041, 25000⟩,
    ⟨139, 2048, 17, 4000, 50087, 50000⟩,
    ⟨281, 4096, 17, 4000, 50087, 50000⟩,
    ⟨71, 1024, 17, 4000, 50087, 50000⟩,
    ⟨143, 2048, 9, 2000, 12523, 12500⟩,
    ⟨289, 4096, 9, 2000, 12523, 12500⟩,
    ⟨291, 4096, 9, 2000, 12523, 12500⟩,
    ⟨293, 4096, 9, 2000, 12523, 12500⟩,
    ⟨295, 4096, 19, 4000, 50097, 50000⟩,
    ⟨149, 2048, 19, 4000, 50097, 50000⟩,
    ⟨75, 1024, 19, 4000, 50097, 50000⟩,
    ⟨151, 2048, 1, 200, 25051, 25000⟩,
    ⟨19, 256, 1, 200, 25051, 25000⟩,
    ⟨153, 2048, 1, 200, 25051, 25000⟩,
    ⟨77, 1024, 1, 200, 25051, 25000⟩,
    ⟨155, 2048, 1, 200, 25051, 25000⟩,
    ⟨39, 512, 21, 4000, 50107, 50000⟩,
    ⟨157, 2048, 21, 4000, 50107, 50000⟩,
    ⟨79, 1024, 21, 4000, 50107, 50000⟩,
    ⟨159, 2048, 21, 4000, 50107, 50000⟩,
    ⟨5, 64, 11, 2000, 3132, 3125⟩,
    ⟨161, 2048, 11, 2000, 3132, 3125⟩,
    ⟨325, 4096, 11, 2000, 3132, 3125⟩,
    ⟨327, 4096, 23, 4000, 50117, 50000⟩,
    ⟨165, 2048, 23, 4000, 50117, 50000⟩,
    ⟨83, 1024, 23, 4000, 50117, 50000⟩,
    ⟨335, 4096, 3, 500, 25061, 25000⟩,
    ⟨169, 2048, 3, 500, 25061, 25000⟩,
    ⟨171, 2048, 1, 160, 50127, 50000⟩,
    ⟨345, 4096, 1, 160, 50127, 50000⟩,
    ⟨349, 4096, 1, 160, 50127, 50000⟩,
    ⟨353, 4096, 13, 2000, 12533, 12500⟩,
    ⟨179, 2048, 27, 4000, 25069, 25000⟩,
    ⟨91, 1024, 7, 1000, 50143, 50000⟩,
    ⟨185, 2048, 7, 1000, 50143, 50000⟩,
    ⟨377, 4096, 29, 4000, 12537, 12500⟩,
    ⟨193, 2048, 31, 4000, 25079, 25000⟩,
    ⟨395, 4096, 1, 125, 50163, 50000⟩,
    ⟨51, 512, 17, 2000, 50173, 50000⟩,
    ⟨423, 4096, 9, 1000, 50183, 50000⟩,
    ⟨221, 2048, 39, 4000, 50199, 50000⟩,
    ⟨467, 4096, 43, 4000, 50219, 50000⟩,
    ⟨251, 2048, 49, 4000, 50249, 50000⟩,
    ⟨69, 512, 59, 4000, 503, 500⟩,
    ⟨79, 512, 3, 160, 25191, 25000⟩,
    ⟨3, 16, 21, 800, 6317, 6250⟩,
    ⟨129, 512, 177, 4000, 25453, 25000⟩,
    ⟨803, 2048, 189, 2000, 51953, 50000⟩,
    ⟨2773, 4096, 121, 500, 11031, 10000⟩,
    ⟨1, 1, 1, 2, 30619, 25000⟩
  ]

theorem botGridOk_17_c150 : checkBotGridOk 17 3 2 19339 12500 botGrid_17_c150 = true := by
  decide +kernel

def botGrid_17_c200 : List GridPt := [
    ⟨53, 1024, 1, 400, 50087, 50000⟩,
    ⟨459, 4096, 21, 2000, 25183, 25000⟩,
    ⟨897, 4096, 139, 4000, 51219, 50000⟩,
    ⟨225, 512, 459, 4000, 2707, 2500⟩,
    ⟨3125, 4096, 599, 2000, 3846, 3125⟩,
    ⟨3949, 4096, 1861, 4000, 17257, 12500⟩,
    ⟨4093, 4096, 999, 2000, 70687, 50000⟩,
    ⟨4095, 4096, 1, 2, 70711, 50000⟩,
    ⟨1, 1, 1, 2, 70711, 50000⟩
  ]

theorem botGridOk_17_c200 : checkBotGridOk 17 2 1 70689 50000 botGrid_17_c200 = true := by
  decide +kernel

def botGrid_17_c225 : List GridPt := [
    ⟨341, 4096, 3, 500, 12561, 12500⟩,
    ⟨957, 4096, 31, 800, 51597, 50000⟩,
    ⟨275, 512, 647, 4000, 3563, 3125⟩,
    ⟨1779, 2048, 1523, 4000, 68087, 50000⟩,
    ⟨2029, 2048, 491, 1000, 14891, 10000⟩,
    ⟨2047, 2048, 1999, 4000, 14997, 10000⟩,
    ⟨4095, 4096, 1, 2, 75001, 50000⟩,
    ⟨1, 1, 1, 2, 75001, 50000⟩
  ]

theorem botGridOk_17_c225 : checkBotGridOk 17 9 4 8331 6250 botGrid_17_c225 = true := by
  decide +kernel

def botGrid_17_c260 : List GridPt := [
    ⟨289, 2048, 2, 125, 50771, 50000⟩,
    ⟨457, 1024, 471, 4000, 11191, 10000⟩,
    ⟨849, 1024, 349, 1000, 69791, 50000⟩,
    ⟨4039, 4096, 389, 800, 79571, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 20151, 12500⟩,
    ⟨4095, 4096, 1, 2, 80623, 50000⟩,
    ⟨1, 1, 1, 2, 80623, 50000⟩
  ]

theorem botGridOk_17_c260 : checkBotGridOk 17 13 5 61997 50000 botGrid_17_c260 = true := by
  decide +kernel

def botGrid_17_c300 : List GridPt := [
    ⟨441, 2048, 67, 2000, 83, 80⟩,
    ⟨2589, 4096, 429, 2000, 63287, 50000⟩,
    ⟨3851, 4096, 443, 1000, 40673, 25000⟩,
    ⟨2045, 2048, 399, 800, 21621, 12500⟩,
    ⟨4095, 4096, 1, 2, 86603, 50000⟩,
    ⟨1, 1, 1, 2, 86603, 50000⟩
  ]

theorem botGridOk_17_c300 : checkBotGridOk 17 3 1 11543 10000 botGrid_17_c300 = true := by
  decide +kernel

def botGrid_17_c350 : List GridPt := [
    ⟨615, 2048, 239, 4000, 53887, 50000⟩,
    ⟨1567, 2048, 241, 800, 2917, 2000⟩,
    ⟨4011, 4096, 1919, 4000, 91199, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 93513, 50000⟩,
    ⟨4095, 4096, 1, 2, 46771, 25000⟩,
    ⟨1, 1, 1, 2, 46771, 25000⟩
  ]

theorem botGridOk_17_c350 : checkBotGridOk 17 7 2 13359 12500 botGrid_17_c350 = true := by
  decide +kernel

def botGrid_17_c400 : List GridPt := [
    ⟨1509, 4096, 17, 200, 56253, 50000⟩,
    ⟨3427, 4096, 1419, 4000, 40881, 25000⟩,
    ⟨4059, 4096, 393, 800, 19759, 10000⟩,
    ⟨4095, 4096, 1, 2, 2, 1⟩,
    ⟨1, 1, 1, 2, 2, 1⟩
  ]

theorem botGridOk_17_c400 : checkBotGridOk 17 4 1 24991 25000 botGrid_17_c400 = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_17_r4_w25_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25371 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (25371 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 13163) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w13_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26457 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (26457 / 50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 27453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w27_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27553 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (27553 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 2859) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w7_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((57313 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (57313 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 5947) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w29_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59553 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (59553 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 30897) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15451 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (15451 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w31_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64073 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (64073 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 16621) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((33183 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (33183 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w33_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6867 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (6867 / 10 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 35627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35497 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (35497 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w35_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18333 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (18333 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r4_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18921 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (18921 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w37_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((78313 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (78313 / 100 : ℚ))
    (R_lo_num := 6333) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((83049 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (83049 / 100 : ℚ))
    (R_lo_num := 26157) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w39_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((88011 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (88011 / 100 : ℚ))
    (R_lo_num := 27009) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((93209 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (93209 / 100 : ℚ))
    (R_lo_num := 27889) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w41_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1973 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1973 / 2 : ℚ))
    (R_lo_num := 28797) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20869 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (20869 / 20 : ℚ))
    (R_lo_num := 5947) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w43_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11031 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (11031 / 10 : ℚ))
    (R_lo_num := 30703) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2331 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2331 / 2 : ℚ))
    (R_lo_num := 31703) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w45_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6154 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (6154 / 5 : ℚ))
    (R_lo_num := 2046) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25983 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (25983 / 20 : ℚ))
    (R_lo_num := 16901) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w47_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27413 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (27413 / 20 : ℚ))
    (R_lo_num := 34903) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((7227 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (7227 / 5 : ℚ))
    (R_lo_num := 901) (R_lo_den := 250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30471 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (30471 / 20 : ℚ))
    (R_lo_num := 18607) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16053 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (16053 / 10 : ℚ))
    (R_lo_num := 19213) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6763 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (6763 / 4 : ℚ))
    (R_lo_num := 19839) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((35601 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (35601 / 20 : ℚ))
    (R_lo_num := 4097) (R_lo_den := 1000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37467 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (37467 / 20 : ℚ))
    (R_lo_num := 2644) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39417 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (39417 / 20 : ℚ))
    (R_lo_num := 21841) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8291 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (8291 / 4 : ℚ))
    (R_lo_num := 9021) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10896 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (10896 / 5 : ℚ))
    (R_lo_num := 23287) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45807 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (45807 / 20 : ℚ))
    (R_lo_num := 48091) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12032 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (12032 / 5 : ℚ))
    (R_lo_num := 49657) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50553 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (50553 / 20 : ℚ))
    (R_lo_num := 2051) (R_lo_den := 400)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10617 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (10617 / 4 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((55727 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (55727 / 20 : ℚ))
    (R_lo_num := 54669) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29243 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (29243 / 10 : ℚ))
    (R_lo_num := 1129) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12273 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (12273 / 4 : ℚ))
    (R_lo_num := 58289) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((64369 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (64369 / 20 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13501 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (13501 / 4 : ℚ))
    (R_lo_num := 15537) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17694 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (17694 / 5 : ℚ))
    (R_lo_num := 16043) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18547 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (18547 / 5 : ℚ))
    (R_lo_num := 33131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((77747 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (77747 / 20 : ℚ))
    (R_lo_num := 3421) (R_lo_den := 500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((81461 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (81461 / 20 : ℚ))
    (R_lo_num := 70649) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((85333 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (85333 / 20 : ℚ))
    (R_lo_num := 1459) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((89371 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (89371 / 20 : ℚ))
    (R_lo_num := 37663) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((93581 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (93581 / 20 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((97971 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (97971 / 20 : ℚ))
    (R_lo_num := 10039) (R_lo_den := 1250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25637 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (25637 / 5 : ℚ))
    (R_lo_num := 5183) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((107319 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (107319 / 20 : ℚ))
    (R_lo_num := 85629) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((28073 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (28073 / 5 : ℚ))
    (R_lo_num := 44209) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23495 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (23495 / 4 : ℚ))
    (R_lo_num := 45649) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((61439 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (61439 / 10 : ℚ))
    (R_lo_num := 5892) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64253 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (64253 / 10 : ℚ))
    (R_lo_num := 48671) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((33593 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (33593 / 5 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((140483 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (140483 / 20 : ℚ))
    (R_lo_num := 103787) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((146849 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (146849 / 20 : ℚ))
    (R_lo_num := 107167) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((76741 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (76741 / 10 : ℚ))
    (R_lo_num := 55329) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16039 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (16039 / 2 : ℚ))
    (R_lo_num := 57131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33517 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (33517 / 4 : ℚ))
    (R_lo_num := 117983) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((175079 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (175079 / 20 : ℚ))
    (R_lo_num := 60913) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45721 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (45721 / 5 : ℚ))
    (R_lo_num := 62897) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((191011 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (191011 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((134641 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (134641 / 10 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((94247 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (94247 / 5 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((524651 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (524651 / 20 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((726427 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (726427 / 20 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r4_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((200267 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (200267 / 4 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w29_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38413 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (38413 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 30897) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19933 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (19933 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w31_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41329 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (41329 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 16621) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((42809 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (42809 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w33_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22147 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (22147 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 35627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22897 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (22897 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w35_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23651 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (23651 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48819 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (48819 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w37_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12587 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (12587 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 2531) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2594 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (2594 / 5 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w39_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53427 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (53427 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 42973) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((54977 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (54977 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w41_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28269 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (28269 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 1819) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14526 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (14526 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w43_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29839 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (29839 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 24) (s2_lo_den := 5)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((61257 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (61257 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r5_w45_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((62843 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (62843 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25273) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32511 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (32511 / 50 : ℚ))
    (R_lo_num := 16901) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w47_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((686 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (686 : ℚ))
    (R_lo_num := 34903) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((36171 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (36171 / 50 : ℚ))
    (R_lo_num := 901) (R_lo_den := 250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38127 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (38127 / 50 : ℚ))
    (R_lo_num := 18607) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16069 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (16069 / 20 : ℚ))
    (R_lo_num := 19213) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42311 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (42311 / 50 : ℚ))
    (R_lo_num := 19839) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((89091 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (89091 / 100 : ℚ))
    (R_lo_num := 4097) (R_lo_den := 1000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((93761 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (93761 / 100 : ℚ))
    (R_lo_num := 2644) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((98641 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (98641 / 100 : ℚ))
    (R_lo_num := 21841) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5187 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (5187 / 5 : ℚ))
    (R_lo_num := 9021) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21813 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21813 / 20 : ℚ))
    (R_lo_num := 23287) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11463 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (11463 / 10 : ℚ))
    (R_lo_num := 48091) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6022 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (6022 / 5 : ℚ))
    (R_lo_num := 49657) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25301 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (25301 / 20 : ℚ))
    (R_lo_num := 2051) (R_lo_den := 400)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6642 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6642 / 5 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27891 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (27891 / 20 : ℚ))
    (R_lo_num := 54669) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29271 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (29271 / 20 : ℚ))
    (R_lo_num := 1129) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30713 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (30713 / 20 : ℚ))
    (R_lo_num := 58289) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8054 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8054 / 5 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6757 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (6757 / 4 : ℚ))
    (R_lo_num := 15537) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17711 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (17711 / 10 : ℚ))
    (R_lo_num := 16043) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3713 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (3713 / 2 : ℚ))
    (R_lo_num := 33131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9728 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (9728 / 5 : ℚ))
    (R_lo_num := 3421) (R_lo_den := 500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4077 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (4077 / 2 : ℚ))
    (R_lo_num := 70649) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10677 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (10677 / 5 : ℚ))
    (R_lo_num := 1459) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44729 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (44729 / 20 : ℚ))
    (R_lo_num := 37663) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46837 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (46837 / 20 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24517 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (24517 / 10 : ℚ))
    (R_lo_num := 10039) (R_lo_den := 1250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12831 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (12831 / 5 : ℚ))
    (R_lo_num := 5183) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13428 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (13428 / 5 : ℚ))
    (R_lo_num := 85629) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((56201 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (56201 / 20 : ℚ))
    (R_lo_num := 44209) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11759 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (11759 / 4 : ℚ))
    (R_lo_num := 45649) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((61499 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (61499 / 20 : ℚ))
    (R_lo_num := 5892) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16079 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (16079 / 5 : ℚ))
    (R_lo_num := 48671) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((16813 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (16813 / 5 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70311 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (70311 / 20 : ℚ))
    (R_lo_num := 103787) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((73497 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (73497 / 20 : ℚ))
    (R_lo_num := 107167) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19204 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (19204 / 5 : ℚ))
    (R_lo_num := 55329) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((40137 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (40137 / 10 : ℚ))
    (R_lo_num := 57131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16775 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (16775 / 4 : ℚ))
    (R_lo_num := 117983) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43813 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (43813 / 10 : ℚ))
    (R_lo_num := 60913) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22883 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (22883 / 5 : ℚ))
    (R_lo_num := 62897) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((95599 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (95599 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((67387 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (67387 / 10 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9434 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (9434 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((65646 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (65646 / 5 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((90893 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (90893 / 5 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r5_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((250581 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (250581 / 10 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w35_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30511 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (30511 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3149 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (3149 / 10 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w37_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8119 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (8119 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 2531) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8366 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (8366 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w39_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34463 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (34463 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 42973) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((17731 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (17731 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w41_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36469 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (36469 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 1819) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37479 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (37479 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w43_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19247 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (19247 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 24) (s2_lo_den := 5)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((39513 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (39513 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w45_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10134 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (10134 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25273) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((41563 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (41563 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 51827) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w47_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21297 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (21297 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 6639) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((43627 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (43627 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 54401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11166 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (11166 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 27847) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9141 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (9141 / 20 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 56991) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11687 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (11687 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 14573) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23897 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (23897 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14899) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48843 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (48843 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7613) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r6_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12473 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (12473 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 62213) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51921 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (51921 / 100 : ℚ))
    (R_lo_num := 9021) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((54587 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (54587 / 100 : ℚ))
    (R_lo_num := 23287) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14343 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (14343 / 25 : ℚ))
    (R_lo_num := 48091) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((60279 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (60279 / 100 : ℚ))
    (R_lo_num := 49657) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((63317 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (63317 / 100 : ℚ))
    (R_lo_num := 2051) (R_lo_den := 400)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((66487 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (66487 / 100 : ℚ))
    (R_lo_num := 10589) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17449 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (17449 / 25 : ℚ))
    (R_lo_num := 54669) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18313 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (18313 / 25 : ℚ))
    (R_lo_num := 1129) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38429 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (38429 / 50 : ℚ))
    (R_lo_num := 58289) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((4031 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (4031 / 5 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21137 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (21137 / 25 : ℚ))
    (R_lo_num := 15537) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22161 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (22161 / 25 : ℚ))
    (R_lo_num := 16043) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((46459 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (46459 / 50 : ℚ))
    (R_lo_num := 33131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24344 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (24344 / 25 : ℚ))
    (R_lo_num := 3421) (R_lo_den := 500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4081 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (4081 / 4 : ℚ))
    (R_lo_num := 70649) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4275 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (4275 / 4 : ℚ))
    (R_lo_num := 1459) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22387 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (22387 / 20 : ℚ))
    (R_lo_num := 37663) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23441 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (23441 / 20 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24541 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (24541 / 20 : ℚ))
    (R_lo_num := 10039) (R_lo_den := 1250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25687 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (25687 / 20 : ℚ))
    (R_lo_num := 5183) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13441 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (13441 / 10 : ℚ))
    (R_lo_num := 85629) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7032 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (7032 / 5 : ℚ))
    (R_lo_num := 44209) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29427 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (29427 / 20 : ℚ))
    (R_lo_num := 45649) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1539 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (1539 : ℚ))
    (R_lo_num := 5892) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3219 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (3219 / 2 : ℚ))
    (R_lo_num := 48671) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((33659 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (33659 / 20 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3519 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (3519 / 2 : ℚ))
    (R_lo_num := 103787) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9196 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (9196 / 5 : ℚ))
    (R_lo_num := 107167) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19223 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (19223 / 10 : ℚ))
    (R_lo_num := 55329) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10044 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (10044 / 5 : ℚ))
    (R_lo_num := 57131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41979 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (41979 / 20 : ℚ))
    (R_lo_num := 117983) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10964 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (10964 / 5 : ℚ))
    (R_lo_num := 60913) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45811 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (45811 / 20 : ℚ))
    (R_lo_num := 62897) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((47847 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (47847 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((67453 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (67453 / 20 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((94433 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (94433 / 20 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((131421 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (131421 / 20 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((36393 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (36393 / 4 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r6_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((62707 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (62707 / 5 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w41_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5881 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (5881 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 1819) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((967 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (967 / 4 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w43_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2483 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2483 / 10 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 24) (s2_lo_den := 5)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25487 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (25487 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w45_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26147 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (26147 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25273) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2681 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2681 / 10 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 51827) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w47_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13737 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (13737 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 6639) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((28141 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (28141 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 54401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2881 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2881 / 10 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 27847) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29481 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (29481 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 56991) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15077 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (15077 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 14573) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7707 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (7707 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14899) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6301 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (6301 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7613) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16091 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (16091 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 62213) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32859 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (32859 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63521) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6707 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (6707 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64829) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34213 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (34213 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34889 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (34889 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33723) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17783 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (17783 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13751) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36243 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (36243 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70063) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1846 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (1846 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17843) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r7_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37597 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (37597 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1817) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38467 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (38467 / 100 : ℚ))
    (R_lo_num := 58289) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((807 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (807 / 2 : ℚ))
    (R_lo_num := 60187) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8463 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (8463 / 20 : ℚ))
    (R_lo_num := 15537) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22183 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (22183 / 50 : ℚ))
    (R_lo_num := 16043) (R_lo_den := 2500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9301 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (9301 / 20 : ℚ))
    (R_lo_num := 33131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12184 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (12184 / 25 : ℚ))
    (R_lo_num := 3421) (R_lo_den := 500)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12766 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (12766 / 25 : ℚ))
    (R_lo_num := 70649) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((53491 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (53491 / 100 : ℚ))
    (R_lo_num := 1459) (R_lo_den := 200)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28011 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (28011 / 50 : ℚ))
    (R_lo_num := 37663) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29331 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (29331 / 50 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((61413 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (61413 / 100 : ℚ))
    (R_lo_num := 10039) (R_lo_den := 1250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32141 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (32141 / 50 : ℚ))
    (R_lo_num := 5183) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((67273 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (67273 / 100 : ℚ))
    (R_lo_num := 85629) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7039 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (7039 / 10 : ℚ))
    (R_lo_num := 44209) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3682 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (3682 / 5 : ℚ))
    (R_lo_num := 45649) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38513 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (38513 / 50 : ℚ))
    (R_lo_num := 5892) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40277 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (40277 / 50 : ℚ))
    (R_lo_num := 48671) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((84231 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (84231 / 100 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44031 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (44031 / 50 : ℚ))
    (R_lo_num := 103787) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23013 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (23013 / 25 : ℚ))
    (R_lo_num := 107167) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9621 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (9621 / 10 : ℚ))
    (R_lo_num := 55329) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5027 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (5027 / 5 : ℚ))
    (R_lo_num := 57131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2101 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (2101 / 2 : ℚ))
    (R_lo_num := 117983) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21949 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (21949 / 20 : ℚ))
    (R_lo_num := 60913) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5732 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (5732 / 5 : ℚ))
    (R_lo_num := 62897) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23947 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (23947 / 20 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((1688 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (1688 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((47263 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (47263 / 20 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((13155 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (13155 / 4 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22768 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (22768 / 5 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r7_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((62769 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (62769 / 10 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18583 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (18583 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 27847) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4754 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (4754 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 56991) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((389 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (389 / 2 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 14573) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3977 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3977 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14899) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10161 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (10161 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7613) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20759 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (20759 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 62213) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4239 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (4239 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63521) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21631 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21631 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64829) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5517 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (5517 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4501 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (4501 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33723) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22941 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (22941 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13751) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11689 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (11689 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70063) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4763 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (4763 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17843) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24251 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (24251 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1817) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6172 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (6172 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 18497) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6281 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6281 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 75297) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25561 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (25561 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15321) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12999 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (12999 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 38957) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13217 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (13217 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39611) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2687 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (2687 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8053) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27307 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (27307 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 81839) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6936 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (6936 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r8_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28181 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (28181 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10557) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29359 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (29359 / 100 : ℚ))
    (R_lo_num := 77779) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30737 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (30737 / 100 : ℚ))
    (R_lo_num := 10039) (R_lo_den := 1250)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32173 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (32173 / 100 : ℚ))
    (R_lo_num := 5183) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3367 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (3367 / 10 : ℚ))
    (R_lo_num := 85629) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3523 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (3523 / 10 : ℚ))
    (R_lo_num := 44209) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9214 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (9214 / 25 : ℚ))
    (R_lo_num := 45649) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38551 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (38551 / 100 : ℚ))
    (R_lo_num := 5892) (R_lo_den := 625)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((40317 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (40317 / 100 : ℚ))
    (R_lo_num := 48671) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((42157 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (42157 / 100 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22037 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (22037 / 50 : ℚ))
    (R_lo_num := 103787) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((46071 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (46071 / 100 : ℚ))
    (R_lo_num := 107167) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12038 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (12038 / 25 : ℚ))
    (R_lo_num := 55329) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2516 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (2516 / 5 : ℚ))
    (R_lo_num := 57131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((52577 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (52577 / 100 : ℚ))
    (R_lo_num := 117983) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13732 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (13732 / 25 : ℚ))
    (R_lo_num := 60913) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57377 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (57377 / 100 : ℚ))
    (R_lo_num := 62897) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((59927 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (59927 / 100 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((84483 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (84483 / 100 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11827 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (11827 / 10 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((1646 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (1646 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((45581 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (45581 / 20 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r8_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((62831 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (62831 / 20 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2847 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (2847 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3629 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (3629 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33723) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7399 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (7399 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13751) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15079 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (15079 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70063) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15361 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15361 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17843) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15643 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (15643 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1817) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3981 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (3981 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 18497) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((8103 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (8103 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 75297) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16487 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (16487 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15321) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16769 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (16769 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 38957) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17051 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (17051 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39611) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4333 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (4333 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8053) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8807 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (8807 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 81839) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4474 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (4474 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18177 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (18177 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10557) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18459 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (18459 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 21441) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((937 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (937 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5442) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9511 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (9511 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 88381) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4826 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (4826 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89689) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3917 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (3917 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 45499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19867 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (19867 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46153) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5037 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (5037 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r9_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2043 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (2043 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 94923) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((21099 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (21099 / 100 : ℚ))
    (R_lo_num := 100513) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22059 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (22059 / 100 : ℚ))
    (R_lo_num := 103787) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11529 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (11529 / 50 : ℚ))
    (R_lo_num := 107167) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((241 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (241 : ℚ))
    (R_lo_num := 55329) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6296 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (6296 / 25 : ℚ))
    (R_lo_num := 57131) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13157 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (13157 / 50 : ℚ))
    (R_lo_num := 117983) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((27491 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (27491 / 100 : ℚ))
    (R_lo_num := 60913) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7179 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (7179 / 25 : ℚ))
    (R_lo_num := 62897) (R_lo_den := 5000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29993 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (29993 / 100 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((42283 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (42283 / 100 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11839 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (11839 / 20 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((41191 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (41191 / 50 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((22813 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (22813 / 20 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r9_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((15723 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (15723 / 10 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w5_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1593 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1593 / 100 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 5739) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w3_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((73 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (73 / 4 : ℚ))
    (u0Num := 9) (u0Den := 64)
    (s2_lo_num := 822) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w7_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((83 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (83 / 4 : ℚ))
    (u0Num := 11) (u0Den := 64)
    (s2_lo_num := 1869) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w1_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((117 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (117 / 5 : ℚ))
    (u0Num := 13) (u0Den := 64)
    (s2_lo_num := 3371) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w9_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((654 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (654 / 25 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 18843) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w5_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1451 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (1451 / 50 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 20903) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w11_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3197 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (3197 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 2303) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w3_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((35 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (35 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 5043) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w25_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1827 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (1827 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 13163) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w13_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3811 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (3811 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 27453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w27_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3969 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (3969 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 2859) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w7_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1032 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (1032 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 5947) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w29_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4289 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (4289 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 30897) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4451 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (4451 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w31_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((923 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (923 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 16621) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((239 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (239 / 5 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w33_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2473 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (2473 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 35627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5113 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (5113 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w35_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2641 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (2641 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5451 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (5451 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w37_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2811 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (2811 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 2531) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5793 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (5793 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w39_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2983 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (2983 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 42973) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6139 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (6139 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w41_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6313 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (6313 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 1819) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1622 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (1622 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w43_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1666 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (1666 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 24) (s2_lo_den := 5)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((342 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (342 / 5 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w45_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7017 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (7017 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25273) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1439 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1439 / 20 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 51827) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w47_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7373 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (7373 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 6639) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((1888 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (1888 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 54401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1933 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1933 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 27847) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1978 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (1978 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 56991) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2023 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (2023 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 14573) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8273 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (8273 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14899) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1691 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (1691 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7613) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8637 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (8637 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 62213) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4409 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (4409 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63521) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((90 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (90 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64829) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4591 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (4591 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9363 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (9363 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33723) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1909 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (1909 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13751) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9727 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (9727 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70063) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2477 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (2477 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17843) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1009 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1009 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1817) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2568 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2568 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 18497) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10453 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10453 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 75297) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2127 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (2127 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15321) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10817 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (10817 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 38957) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5499 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (5499 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39611) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((559 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (559 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8053) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5681 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (5681 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 81839) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11543 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (11543 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((469 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (469 / 4 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10557) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5953 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (5953 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 21441) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3022 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (3022 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5442) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1227 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (1227 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 88381) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12451 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (12451 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89689) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12633 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (12633 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 45499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2563 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (2563 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46153) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3249 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (3249 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6589 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (6589 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 94923) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((668 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (668 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 96231) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13541 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (13541 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4877) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13723 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (13723 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 6178) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2781 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (2781 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 25039) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7043 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (7043 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20293) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3567 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (3567 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 102773) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((289 / 2 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (289 / 2 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 52041) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r10_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14631 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (14631 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10539) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((15011 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (15011 / 100 : ℚ))
    (R_lo_num := 129891) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10581 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10581 / 50 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((29627 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (29627 / 100 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((41231 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (41231 / 100 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((57089 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (57089 / 100 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r10_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((78693 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 7, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (78693 / 100 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w5_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1027 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1027 / 100 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 5739) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w3_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1177 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (1177 / 100 : ℚ))
    (u0Num := 9) (u0Den := 64)
    (s2_lo_num := 822) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w7_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((669 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (669 / 50 : ℚ))
    (u0Num := 11) (u0Den := 64)
    (s2_lo_num := 1869) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w1_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((1509 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (1509 / 100 : ℚ))
    (u0Num := 13) (u0Den := 64)
    (s2_lo_num := 3371) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w9_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1687 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (1687 / 100 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 18843) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w5_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1871 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (1871 / 100 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 20903) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w11_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1031 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1031 / 50 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 2303) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w3_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1129 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (1129 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 5043) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w25_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2357 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (2357 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 13163) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w13_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1229 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (1229 / 50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 27453) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w27_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((128 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (128 / 5 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 2859) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w7_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1331 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (1331 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 5947) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w29_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1383 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (1383 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 30897) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w15_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2871 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (2871 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 6413) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w31_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((744 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (744 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 16621) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w2_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((3083 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (3083 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 2152) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w33_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((319 / 10 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (319 / 10 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 35627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w17_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1649 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (1649 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 36833) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w35_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3407 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (3407 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19023) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w9_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((879 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (879 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 19633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w37_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1813 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (1813 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 2531) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w19_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((934 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (934 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 2608) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w39_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((962 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (962 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 42973) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w5_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3959 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (3959 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 44219) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w41_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1018 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1018 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 1819) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w21_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((837 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (837 / 20 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 23367) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w43_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2149 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2149 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 24) (s2_lo_den := 5)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w11_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1103 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (1103 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 4927) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w45_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2263 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2263 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 25273) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w23_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4641 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (4641 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 51827) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w47_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1189 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1189 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 6639) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w3_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((4871 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (4871 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 54401) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w49_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4987 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (4987 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 27847) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w25_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5103 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (5103 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 56991) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w51_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((261 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (261 / 5 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 14573) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w13_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1334 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (1334 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14899) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w53_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2727 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2727 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7613) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w27_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5571 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5571 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 62213) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w55_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1422 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (1422 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 63521) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w7_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1161 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1161 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 64829) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w57_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2961 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (2961 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33069) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w29_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6039 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (6039 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33723) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w59_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6157 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (6157 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 13751) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w15_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3137 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3137 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 70063) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w61_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6391 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (6391 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17843) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w31_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1627 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1627 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1817) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w63_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((265 / 4 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (265 / 4 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 18497) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w4_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6743 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6743 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 75297) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w65_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((343 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (343 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15321) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w33_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6977 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (6977 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 38957) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w67_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3547 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (3547 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39611) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w17_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7211 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (7211 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8053) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w69_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1832 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (1832 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 81839) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w35_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3723 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (3723 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w71_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7563 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (7563 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10557) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w9_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((384 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (384 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 21441) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w73_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7797 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (7797 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5442) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w37_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3957 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (3957 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 88381) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w75_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8031 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (8031 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89689) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w19_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8149 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (8149 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 45499) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w77_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4133 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (4133 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46153) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w39_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8383 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (8383 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46807) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w79_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((85 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (85 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 94923) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w5_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((8617 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (8617 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 96231) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w81_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4367 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (4367 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4877) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w41_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2213 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (2213 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 6178) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w83_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8969 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (8969 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 25039) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w21_4 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4543 / 50 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (4543 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20293) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w85_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9203 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (9203 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 102773) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w43_8 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((466 / 5 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (466 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 52041) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w87_16 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9437 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (9437 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10539) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_17_r11_w11_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1911 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (1911 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 53349) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w6_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10591 / 100 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10591 / 100 : ℚ))
    (R_lo_num := 167857) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w13_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3707 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (3707 / 25 : ℚ))
    (R_lo_num := 216919) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w7_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((5159 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (5159 / 25 : ℚ))
    (R_lo_num := 280321) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w15_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7143 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (7143 / 25 : ℚ))
    (R_lo_num := 72451) (R_lo_den := 2000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

theorem directW_17_r11_w8_1 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((7877 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        totalW u * ∏ j : Fin 6, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (7877 / 20 : ℚ))
    (R_lo_num := 468137) (R_lo_den := 10000)
    botGridOk_17_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_17 : List SchurWEntry := [
    ⟨17, 4, (25 / 16 : ℚ), (25371 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (13 / 8 : ℚ), (26457 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (27 / 16 : ℚ), (27553 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (7 / 4 : ℚ), (57313 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (29 / 16 : ℚ), (59553 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (15 / 8 : ℚ), (15451 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (31 / 16 : ℚ), (64073 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (2 : ℚ), (33183 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (33 / 16 : ℚ), (6867 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (17 / 8 : ℚ), (35497 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (35 / 16 : ℚ), (18333 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (9 / 4 : ℚ), (18921 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 4, (37 / 16 : ℚ), (78313 / 100 : ℚ), .directW⟩,
    ⟨17, 4, (19 / 8 : ℚ), (83049 / 100 : ℚ), .directW⟩,
    ⟨17, 4, (39 / 16 : ℚ), (88011 / 100 : ℚ), .directW⟩,
    ⟨17, 4, (5 / 2 : ℚ), (93209 / 100 : ℚ), .directW⟩,
    ⟨17, 4, (41 / 16 : ℚ), (1973 / 2 : ℚ), .directW⟩,
    ⟨17, 4, (21 / 8 : ℚ), (20869 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (43 / 16 : ℚ), (11031 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (11 / 4 : ℚ), (2331 / 2 : ℚ), .directW⟩,
    ⟨17, 4, (45 / 16 : ℚ), (6154 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (23 / 8 : ℚ), (25983 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (47 / 16 : ℚ), (27413 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (3 : ℚ), (7227 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (49 / 16 : ℚ), (30471 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (25 / 8 : ℚ), (16053 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (51 / 16 : ℚ), (6763 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (13 / 4 : ℚ), (35601 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (53 / 16 : ℚ), (37467 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (27 / 8 : ℚ), (39417 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (55 / 16 : ℚ), (8291 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (7 / 2 : ℚ), (10896 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (57 / 16 : ℚ), (45807 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (29 / 8 : ℚ), (12032 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (59 / 16 : ℚ), (50553 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (15 / 4 : ℚ), (10617 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (61 / 16 : ℚ), (55727 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (31 / 8 : ℚ), (29243 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (63 / 16 : ℚ), (12273 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (4 : ℚ), (64369 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (65 / 16 : ℚ), (13501 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (33 / 8 : ℚ), (17694 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (67 / 16 : ℚ), (18547 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (17 / 4 : ℚ), (77747 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (69 / 16 : ℚ), (81461 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (35 / 8 : ℚ), (85333 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (71 / 16 : ℚ), (89371 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (9 / 2 : ℚ), (93581 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (73 / 16 : ℚ), (97971 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (37 / 8 : ℚ), (25637 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (75 / 16 : ℚ), (107319 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (19 / 4 : ℚ), (28073 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (77 / 16 : ℚ), (23495 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (39 / 8 : ℚ), (61439 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (79 / 16 : ℚ), (64253 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (5 : ℚ), (33593 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (81 / 16 : ℚ), (140483 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (41 / 8 : ℚ), (146849 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (83 / 16 : ℚ), (76741 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (21 / 4 : ℚ), (16039 / 2 : ℚ), .directW⟩,
    ⟨17, 4, (85 / 16 : ℚ), (33517 / 4 : ℚ), .directW⟩,
    ⟨17, 4, (43 / 8 : ℚ), (175079 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (87 / 16 : ℚ), (45721 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (11 / 2 : ℚ), (191011 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (6 : ℚ), (134641 / 10 : ℚ), .directW⟩,
    ⟨17, 4, (13 / 2 : ℚ), (94247 / 5 : ℚ), .directW⟩,
    ⟨17, 4, (7 : ℚ), (524651 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (15 / 2 : ℚ), (726427 / 20 : ℚ), .directW⟩,
    ⟨17, 4, (8 : ℚ), (200267 / 4 : ℚ), .directW⟩,
    ⟨17, 5, (29 / 16 : ℚ), (38413 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (15 / 8 : ℚ), (19933 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (31 / 16 : ℚ), (41329 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (2 : ℚ), (42809 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (33 / 16 : ℚ), (22147 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (17 / 8 : ℚ), (22897 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (35 / 16 : ℚ), (23651 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (9 / 4 : ℚ), (48819 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (37 / 16 : ℚ), (12587 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (19 / 8 : ℚ), (2594 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (39 / 16 : ℚ), (53427 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (5 / 2 : ℚ), (54977 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (41 / 16 : ℚ), (28269 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (21 / 8 : ℚ), (14526 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (43 / 16 : ℚ), (29839 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (11 / 4 : ℚ), (61257 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (45 / 16 : ℚ), (62843 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 5, (23 / 8 : ℚ), (32511 / 50 : ℚ), .directW⟩,
    ⟨17, 5, (47 / 16 : ℚ), (686 : ℚ), .directW⟩,
    ⟨17, 5, (3 : ℚ), (36171 / 50 : ℚ), .directW⟩,
    ⟨17, 5, (49 / 16 : ℚ), (38127 / 50 : ℚ), .directW⟩,
    ⟨17, 5, (25 / 8 : ℚ), (16069 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (51 / 16 : ℚ), (42311 / 50 : ℚ), .directW⟩,
    ⟨17, 5, (13 / 4 : ℚ), (89091 / 100 : ℚ), .directW⟩,
    ⟨17, 5, (53 / 16 : ℚ), (93761 / 100 : ℚ), .directW⟩,
    ⟨17, 5, (27 / 8 : ℚ), (98641 / 100 : ℚ), .directW⟩,
    ⟨17, 5, (55 / 16 : ℚ), (5187 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (7 / 2 : ℚ), (21813 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (57 / 16 : ℚ), (11463 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (29 / 8 : ℚ), (6022 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (59 / 16 : ℚ), (25301 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (15 / 4 : ℚ), (6642 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (61 / 16 : ℚ), (27891 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (31 / 8 : ℚ), (29271 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (63 / 16 : ℚ), (30713 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (4 : ℚ), (8054 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (65 / 16 : ℚ), (6757 / 4 : ℚ), .directW⟩,
    ⟨17, 5, (33 / 8 : ℚ), (17711 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (67 / 16 : ℚ), (3713 / 2 : ℚ), .directW⟩,
    ⟨17, 5, (17 / 4 : ℚ), (9728 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (69 / 16 : ℚ), (4077 / 2 : ℚ), .directW⟩,
    ⟨17, 5, (35 / 8 : ℚ), (10677 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (71 / 16 : ℚ), (44729 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (9 / 2 : ℚ), (46837 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (73 / 16 : ℚ), (24517 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (37 / 8 : ℚ), (12831 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (75 / 16 : ℚ), (13428 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (19 / 4 : ℚ), (56201 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (77 / 16 : ℚ), (11759 / 4 : ℚ), .directW⟩,
    ⟨17, 5, (39 / 8 : ℚ), (61499 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (79 / 16 : ℚ), (16079 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (5 : ℚ), (16813 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (81 / 16 : ℚ), (70311 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (41 / 8 : ℚ), (73497 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (83 / 16 : ℚ), (19204 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (21 / 4 : ℚ), (40137 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (85 / 16 : ℚ), (16775 / 4 : ℚ), .directW⟩,
    ⟨17, 5, (43 / 8 : ℚ), (43813 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (87 / 16 : ℚ), (22883 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (11 / 2 : ℚ), (95599 / 20 : ℚ), .directW⟩,
    ⟨17, 5, (6 : ℚ), (67387 / 10 : ℚ), .directW⟩,
    ⟨17, 5, (13 / 2 : ℚ), (9434 : ℚ), .directW⟩,
    ⟨17, 5, (7 : ℚ), (65646 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (15 / 2 : ℚ), (90893 / 5 : ℚ), .directW⟩,
    ⟨17, 5, (8 : ℚ), (250581 / 10 : ℚ), .directW⟩,
    ⟨17, 6, (35 / 16 : ℚ), (30511 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (9 / 4 : ℚ), (3149 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (37 / 16 : ℚ), (8119 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (19 / 8 : ℚ), (8366 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (39 / 16 : ℚ), (34463 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (5 / 2 : ℚ), (17731 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (41 / 16 : ℚ), (36469 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (21 / 8 : ℚ), (37479 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (43 / 16 : ℚ), (19247 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (11 / 4 : ℚ), (39513 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (45 / 16 : ℚ), (10134 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (23 / 8 : ℚ), (41563 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (47 / 16 : ℚ), (21297 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (3 : ℚ), (43627 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (49 / 16 : ℚ), (11166 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (25 / 8 : ℚ), (9141 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (51 / 16 : ℚ), (11687 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (13 / 4 : ℚ), (23897 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (53 / 16 : ℚ), (48843 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (27 / 8 : ℚ), (12473 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 6, (55 / 16 : ℚ), (51921 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (7 / 2 : ℚ), (54587 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (57 / 16 : ℚ), (14343 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (29 / 8 : ℚ), (60279 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (59 / 16 : ℚ), (63317 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (15 / 4 : ℚ), (66487 / 100 : ℚ), .directW⟩,
    ⟨17, 6, (61 / 16 : ℚ), (17449 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (31 / 8 : ℚ), (18313 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (63 / 16 : ℚ), (38429 / 50 : ℚ), .directW⟩,
    ⟨17, 6, (4 : ℚ), (4031 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (65 / 16 : ℚ), (21137 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (33 / 8 : ℚ), (22161 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (67 / 16 : ℚ), (46459 / 50 : ℚ), .directW⟩,
    ⟨17, 6, (17 / 4 : ℚ), (24344 / 25 : ℚ), .directW⟩,
    ⟨17, 6, (69 / 16 : ℚ), (4081 / 4 : ℚ), .directW⟩,
    ⟨17, 6, (35 / 8 : ℚ), (4275 / 4 : ℚ), .directW⟩,
    ⟨17, 6, (71 / 16 : ℚ), (22387 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (9 / 2 : ℚ), (23441 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (73 / 16 : ℚ), (24541 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (37 / 8 : ℚ), (25687 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (75 / 16 : ℚ), (13441 / 10 : ℚ), .directW⟩,
    ⟨17, 6, (19 / 4 : ℚ), (7032 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (77 / 16 : ℚ), (29427 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (39 / 8 : ℚ), (1539 : ℚ), .directW⟩,
    ⟨17, 6, (79 / 16 : ℚ), (3219 / 2 : ℚ), .directW⟩,
    ⟨17, 6, (5 : ℚ), (33659 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (81 / 16 : ℚ), (3519 / 2 : ℚ), .directW⟩,
    ⟨17, 6, (41 / 8 : ℚ), (9196 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (83 / 16 : ℚ), (19223 / 10 : ℚ), .directW⟩,
    ⟨17, 6, (21 / 4 : ℚ), (10044 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (85 / 16 : ℚ), (41979 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (43 / 8 : ℚ), (10964 / 5 : ℚ), .directW⟩,
    ⟨17, 6, (87 / 16 : ℚ), (45811 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (11 / 2 : ℚ), (47847 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (6 : ℚ), (67453 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (13 / 2 : ℚ), (94433 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (7 : ℚ), (131421 / 20 : ℚ), .directW⟩,
    ⟨17, 6, (15 / 2 : ℚ), (36393 / 4 : ℚ), .directW⟩,
    ⟨17, 6, (8 : ℚ), (62707 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (41 / 16 : ℚ), (5881 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (21 / 8 : ℚ), (967 / 4 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (43 / 16 : ℚ), (2483 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (11 / 4 : ℚ), (25487 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (45 / 16 : ℚ), (26147 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (23 / 8 : ℚ), (2681 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (47 / 16 : ℚ), (13737 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (3 : ℚ), (28141 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (49 / 16 : ℚ), (2881 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (25 / 8 : ℚ), (29481 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (51 / 16 : ℚ), (15077 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (13 / 4 : ℚ), (7707 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (53 / 16 : ℚ), (6301 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (27 / 8 : ℚ), (16091 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (55 / 16 : ℚ), (32859 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (7 / 2 : ℚ), (6707 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (57 / 16 : ℚ), (34213 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (29 / 8 : ℚ), (34889 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (59 / 16 : ℚ), (17783 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (15 / 4 : ℚ), (36243 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (61 / 16 : ℚ), (1846 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (31 / 8 : ℚ), (37597 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 7, (63 / 16 : ℚ), (38467 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (4 : ℚ), (807 / 2 : ℚ), .directW⟩,
    ⟨17, 7, (65 / 16 : ℚ), (8463 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (33 / 8 : ℚ), (22183 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (67 / 16 : ℚ), (9301 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (17 / 4 : ℚ), (12184 / 25 : ℚ), .directW⟩,
    ⟨17, 7, (69 / 16 : ℚ), (12766 / 25 : ℚ), .directW⟩,
    ⟨17, 7, (35 / 8 : ℚ), (53491 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (71 / 16 : ℚ), (28011 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (9 / 2 : ℚ), (29331 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (73 / 16 : ℚ), (61413 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (37 / 8 : ℚ), (32141 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (75 / 16 : ℚ), (67273 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (19 / 4 : ℚ), (7039 / 10 : ℚ), .directW⟩,
    ⟨17, 7, (77 / 16 : ℚ), (3682 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (39 / 8 : ℚ), (38513 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (79 / 16 : ℚ), (40277 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (5 : ℚ), (84231 / 100 : ℚ), .directW⟩,
    ⟨17, 7, (81 / 16 : ℚ), (44031 / 50 : ℚ), .directW⟩,
    ⟨17, 7, (41 / 8 : ℚ), (23013 / 25 : ℚ), .directW⟩,
    ⟨17, 7, (83 / 16 : ℚ), (9621 / 10 : ℚ), .directW⟩,
    ⟨17, 7, (21 / 4 : ℚ), (5027 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (85 / 16 : ℚ), (2101 / 2 : ℚ), .directW⟩,
    ⟨17, 7, (43 / 8 : ℚ), (21949 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (87 / 16 : ℚ), (5732 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (11 / 2 : ℚ), (23947 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (6 : ℚ), (1688 : ℚ), .directW⟩,
    ⟨17, 7, (13 / 2 : ℚ), (47263 / 20 : ℚ), .directW⟩,
    ⟨17, 7, (7 : ℚ), (13155 / 4 : ℚ), .directW⟩,
    ⟨17, 7, (15 / 2 : ℚ), (22768 / 5 : ℚ), .directW⟩,
    ⟨17, 7, (8 : ℚ), (62769 / 10 : ℚ), .directW⟩,
    ⟨17, 8, (49 / 16 : ℚ), (18583 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (25 / 8 : ℚ), (4754 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (51 / 16 : ℚ), (389 / 2 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (13 / 4 : ℚ), (3977 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (53 / 16 : ℚ), (10161 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (27 / 8 : ℚ), (20759 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (55 / 16 : ℚ), (4239 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (7 / 2 : ℚ), (21631 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (57 / 16 : ℚ), (5517 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (29 / 8 : ℚ), (4501 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (59 / 16 : ℚ), (22941 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (15 / 4 : ℚ), (11689 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (61 / 16 : ℚ), (4763 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (31 / 8 : ℚ), (24251 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (63 / 16 : ℚ), (6172 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (4 : ℚ), (6281 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (65 / 16 : ℚ), (25561 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (33 / 8 : ℚ), (12999 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (67 / 16 : ℚ), (13217 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (17 / 4 : ℚ), (2687 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (69 / 16 : ℚ), (27307 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (35 / 8 : ℚ), (6936 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (71 / 16 : ℚ), (28181 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 8, (9 / 2 : ℚ), (29359 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (73 / 16 : ℚ), (30737 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (37 / 8 : ℚ), (32173 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (75 / 16 : ℚ), (3367 / 10 : ℚ), .directW⟩,
    ⟨17, 8, (19 / 4 : ℚ), (3523 / 10 : ℚ), .directW⟩,
    ⟨17, 8, (77 / 16 : ℚ), (9214 / 25 : ℚ), .directW⟩,
    ⟨17, 8, (39 / 8 : ℚ), (38551 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (79 / 16 : ℚ), (40317 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (5 : ℚ), (42157 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (81 / 16 : ℚ), (22037 / 50 : ℚ), .directW⟩,
    ⟨17, 8, (41 / 8 : ℚ), (46071 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (83 / 16 : ℚ), (12038 / 25 : ℚ), .directW⟩,
    ⟨17, 8, (21 / 4 : ℚ), (2516 / 5 : ℚ), .directW⟩,
    ⟨17, 8, (85 / 16 : ℚ), (52577 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (43 / 8 : ℚ), (13732 / 25 : ℚ), .directW⟩,
    ⟨17, 8, (87 / 16 : ℚ), (57377 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (11 / 2 : ℚ), (59927 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (6 : ℚ), (84483 / 100 : ℚ), .directW⟩,
    ⟨17, 8, (13 / 2 : ℚ), (11827 / 10 : ℚ), .directW⟩,
    ⟨17, 8, (7 : ℚ), (1646 : ℚ), .directW⟩,
    ⟨17, 8, (15 / 2 : ℚ), (45581 / 20 : ℚ), .directW⟩,
    ⟨17, 8, (8 : ℚ), (62831 / 20 : ℚ), .directW⟩,
    ⟨17, 9, (57 / 16 : ℚ), (2847 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (29 / 8 : ℚ), (3629 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (59 / 16 : ℚ), (7399 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (15 / 4 : ℚ), (15079 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (61 / 16 : ℚ), (15361 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (31 / 8 : ℚ), (15643 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (63 / 16 : ℚ), (3981 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (4 : ℚ), (8103 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (65 / 16 : ℚ), (16487 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (33 / 8 : ℚ), (16769 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (67 / 16 : ℚ), (17051 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (17 / 4 : ℚ), (4333 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (69 / 16 : ℚ), (8807 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (35 / 8 : ℚ), (4474 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (71 / 16 : ℚ), (18177 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (9 / 2 : ℚ), (18459 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (73 / 16 : ℚ), (937 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (37 / 8 : ℚ), (9511 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (75 / 16 : ℚ), (4826 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (19 / 4 : ℚ), (3917 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (77 / 16 : ℚ), (19867 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (39 / 8 : ℚ), (5037 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (79 / 16 : ℚ), (2043 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 9, (5 : ℚ), (21099 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (81 / 16 : ℚ), (22059 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (41 / 8 : ℚ), (11529 / 50 : ℚ), .directW⟩,
    ⟨17, 9, (83 / 16 : ℚ), (241 : ℚ), .directW⟩,
    ⟨17, 9, (21 / 4 : ℚ), (6296 / 25 : ℚ), .directW⟩,
    ⟨17, 9, (85 / 16 : ℚ), (13157 / 50 : ℚ), .directW⟩,
    ⟨17, 9, (43 / 8 : ℚ), (27491 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (87 / 16 : ℚ), (7179 / 25 : ℚ), .directW⟩,
    ⟨17, 9, (11 / 2 : ℚ), (29993 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (6 : ℚ), (42283 / 100 : ℚ), .directW⟩,
    ⟨17, 9, (13 / 2 : ℚ), (11839 / 20 : ℚ), .directW⟩,
    ⟨17, 9, (7 : ℚ), (41191 / 50 : ℚ), .directW⟩,
    ⟨17, 9, (15 / 2 : ℚ), (22813 / 20 : ℚ), .directW⟩,
    ⟨17, 9, (8 : ℚ), (15723 / 10 : ℚ), .directW⟩,
    ⟨17, 10, (5 / 8 : ℚ), (1593 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (3 / 4 : ℚ), (73 / 4 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (7 / 8 : ℚ), (83 / 4 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (1 : ℚ), (117 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (9 / 8 : ℚ), (654 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (5 / 4 : ℚ), (1451 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (11 / 8 : ℚ), (3197 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (3 / 2 : ℚ), (35 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (25 / 16 : ℚ), (1827 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (13 / 8 : ℚ), (3811 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (27 / 16 : ℚ), (3969 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (7 / 4 : ℚ), (1032 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (29 / 16 : ℚ), (4289 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (15 / 8 : ℚ), (4451 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (31 / 16 : ℚ), (923 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (2 : ℚ), (239 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (33 / 16 : ℚ), (2473 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (17 / 8 : ℚ), (5113 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (35 / 16 : ℚ), (2641 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (9 / 4 : ℚ), (5451 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (37 / 16 : ℚ), (2811 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (19 / 8 : ℚ), (5793 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (39 / 16 : ℚ), (2983 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (5 / 2 : ℚ), (6139 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (41 / 16 : ℚ), (6313 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (21 / 8 : ℚ), (1622 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (43 / 16 : ℚ), (1666 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (11 / 4 : ℚ), (342 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (45 / 16 : ℚ), (7017 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (23 / 8 : ℚ), (1439 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (47 / 16 : ℚ), (7373 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (3 : ℚ), (1888 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (49 / 16 : ℚ), (1933 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (25 / 8 : ℚ), (1978 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (51 / 16 : ℚ), (2023 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (13 / 4 : ℚ), (8273 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (53 / 16 : ℚ), (1691 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (27 / 8 : ℚ), (8637 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (55 / 16 : ℚ), (4409 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (7 / 2 : ℚ), (90 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (57 / 16 : ℚ), (4591 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (29 / 8 : ℚ), (9363 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (59 / 16 : ℚ), (1909 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (15 / 4 : ℚ), (9727 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (61 / 16 : ℚ), (2477 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (31 / 8 : ℚ), (1009 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (63 / 16 : ℚ), (2568 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (4 : ℚ), (10453 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (65 / 16 : ℚ), (2127 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (33 / 8 : ℚ), (10817 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (67 / 16 : ℚ), (5499 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (17 / 4 : ℚ), (559 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (69 / 16 : ℚ), (5681 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (35 / 8 : ℚ), (11543 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (71 / 16 : ℚ), (469 / 4 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (9 / 2 : ℚ), (5953 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (73 / 16 : ℚ), (3022 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (37 / 8 : ℚ), (1227 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (75 / 16 : ℚ), (12451 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (19 / 4 : ℚ), (12633 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (77 / 16 : ℚ), (2563 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (39 / 8 : ℚ), (3249 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (79 / 16 : ℚ), (6589 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (5 : ℚ), (668 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (81 / 16 : ℚ), (13541 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (41 / 8 : ℚ), (13723 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (83 / 16 : ℚ), (2781 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (21 / 4 : ℚ), (7043 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (85 / 16 : ℚ), (3567 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (43 / 8 : ℚ), (289 / 2 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (87 / 16 : ℚ), (14631 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 10, (11 / 2 : ℚ), (15011 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (6 : ℚ), (10581 / 50 : ℚ), .directW⟩,
    ⟨17, 10, (13 / 2 : ℚ), (29627 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (7 : ℚ), (41231 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (15 / 2 : ℚ), (57089 / 100 : ℚ), .directW⟩,
    ⟨17, 10, (8 : ℚ), (78693 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (5 / 8 : ℚ), (1027 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (3 / 4 : ℚ), (1177 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (7 / 8 : ℚ), (669 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (1 : ℚ), (1509 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (9 / 8 : ℚ), (1687 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (5 / 4 : ℚ), (1871 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (11 / 8 : ℚ), (1031 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (3 / 2 : ℚ), (1129 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (25 / 16 : ℚ), (2357 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (13 / 8 : ℚ), (1229 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (27 / 16 : ℚ), (128 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (7 / 4 : ℚ), (1331 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (29 / 16 : ℚ), (1383 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (15 / 8 : ℚ), (2871 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (31 / 16 : ℚ), (744 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (2 : ℚ), (3083 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (33 / 16 : ℚ), (319 / 10 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (17 / 8 : ℚ), (1649 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (35 / 16 : ℚ), (3407 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (9 / 4 : ℚ), (879 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (37 / 16 : ℚ), (1813 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (19 / 8 : ℚ), (934 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (39 / 16 : ℚ), (962 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (5 / 2 : ℚ), (3959 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (41 / 16 : ℚ), (1018 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (21 / 8 : ℚ), (837 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (43 / 16 : ℚ), (2149 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (11 / 4 : ℚ), (1103 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (45 / 16 : ℚ), (2263 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (23 / 8 : ℚ), (4641 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (47 / 16 : ℚ), (1189 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (3 : ℚ), (4871 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (49 / 16 : ℚ), (4987 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (25 / 8 : ℚ), (5103 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (51 / 16 : ℚ), (261 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (13 / 4 : ℚ), (1334 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (53 / 16 : ℚ), (2727 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (27 / 8 : ℚ), (5571 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (55 / 16 : ℚ), (1422 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (7 / 2 : ℚ), (1161 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (57 / 16 : ℚ), (2961 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (29 / 8 : ℚ), (6039 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (59 / 16 : ℚ), (6157 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (15 / 4 : ℚ), (3137 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (61 / 16 : ℚ), (6391 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (31 / 8 : ℚ), (1627 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (63 / 16 : ℚ), (265 / 4 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (4 : ℚ), (6743 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (65 / 16 : ℚ), (343 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (33 / 8 : ℚ), (6977 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (67 / 16 : ℚ), (3547 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (17 / 4 : ℚ), (7211 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (69 / 16 : ℚ), (1832 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (35 / 8 : ℚ), (3723 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (71 / 16 : ℚ), (7563 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (9 / 2 : ℚ), (384 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (73 / 16 : ℚ), (7797 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (37 / 8 : ℚ), (3957 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (75 / 16 : ℚ), (8031 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (19 / 4 : ℚ), (8149 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (77 / 16 : ℚ), (4133 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (39 / 8 : ℚ), (8383 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (79 / 16 : ℚ), (85 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (5 : ℚ), (8617 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (81 / 16 : ℚ), (4367 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (41 / 8 : ℚ), (2213 / 25 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (83 / 16 : ℚ), (8969 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (21 / 4 : ℚ), (4543 / 50 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (85 / 16 : ℚ), (9203 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (43 / 8 : ℚ), (466 / 5 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (87 / 16 : ℚ), (9437 / 100 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (11 / 2 : ℚ), (1911 / 20 : ℚ), .schurWJensen⟩,
    ⟨17, 11, (6 : ℚ), (10591 / 100 : ℚ), .directW⟩,
    ⟨17, 11, (13 / 2 : ℚ), (3707 / 25 : ℚ), .directW⟩,
    ⟨17, 11, (7 : ℚ), (5159 / 25 : ℚ), .directW⟩,
    ⟨17, 11, (15 / 2 : ℚ), (7143 / 25 : ℚ), .directW⟩,
    ⟨17, 11, (8 : ℚ), (7877 / 20 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCerts
