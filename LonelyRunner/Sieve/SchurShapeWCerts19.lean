module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 19..19)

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

def botGrid_19_c1 : List GridPt := [
    ⟨87, 4096, 1, 2, 1, 1⟩,
    ⟨1, 32, 1, 2, 1, 1⟩,
    ⟨77, 2048, 1, 2, 1, 1⟩,
    ⟨171, 4096, 1, 2, 1, 1⟩,
    ⟨183, 4096, 1, 2, 1, 1⟩,
    ⟨193, 4096, 1, 2, 1, 1⟩,
    ⟨25, 512, 1, 2, 1, 1⟩,
    ⟨207, 4096, 1, 2, 1, 1⟩,
    ⟨53, 1024, 1, 2, 1, 1⟩,
    ⟨27, 512, 1, 2, 1, 1⟩,
    ⟨55, 1024, 1, 2, 1, 1⟩,
    ⟨7, 128, 1, 2, 1, 1⟩,
    ⟨227, 4096, 1, 2, 1, 1⟩,
    ⟨115, 2048, 1, 2, 1, 1⟩,
    ⟨29, 512, 1, 2, 1, 1⟩,
    ⟨235, 4096, 1, 2, 1, 1⟩,
    ⟨237, 4096, 1, 2, 1, 1⟩,
    ⟨239, 4096, 1, 2, 1, 1⟩,
    ⟨241, 4096, 1, 2, 1, 1⟩,
    ⟨121, 2048, 1, 2, 1, 1⟩,
    ⟨61, 1024, 1, 2, 1, 1⟩,
    ⟨123, 2048, 1, 2, 1, 1⟩,
    ⟨31, 512, 1, 2, 1, 1⟩,
    ⟨249, 4096, 1, 2, 1, 1⟩,
    ⟨251, 4096, 1, 2, 1, 1⟩,
    ⟨63, 1024, 1, 2, 1, 1⟩,
    ⟨127, 2048, 1, 2, 1, 1⟩,
    ⟨255, 4096, 1, 2, 1, 1⟩,
    ⟨1, 16, 1, 2, 1, 1⟩,
    ⟨129, 2048, 1, 2, 1, 1⟩,
    ⟨259, 4096, 1, 2, 1, 1⟩,
    ⟨261, 4096, 1, 2, 1, 1⟩,
    ⟨131, 2048, 1, 2, 1, 1⟩,
    ⟨33, 512, 1, 2, 1, 1⟩,
    ⟨265, 4096, 1, 2, 1, 1⟩,
    ⟨267, 4096, 1, 2, 1, 1⟩,
    ⟨67, 1024, 1, 2, 1, 1⟩,
    ⟨135, 2048, 1, 2, 1, 1⟩,
    ⟨17, 256, 1, 2, 1, 1⟩,
    ⟨273, 4096, 1, 2, 1, 1⟩,
    ⟨275, 4096, 1, 2, 1, 1⟩,
    ⟨277, 4096, 1, 2, 1, 1⟩,
    ⟨35, 512, 1, 2, 1, 1⟩,
    ⟨141, 2048, 1, 2, 1, 1⟩,
    ⟨71, 1024, 1, 2, 1, 1⟩,
    ⟨287, 4096, 1, 2, 1, 1⟩,
    ⟨145, 2048, 1, 2, 1, 1⟩,
    ⟨293, 4096, 1, 2, 1, 1⟩,
    ⟨297, 4096, 1, 2, 1, 1⟩,
    ⟨301, 4096, 1, 2, 1, 1⟩,
    ⟨153, 2048, 1, 2, 1, 1⟩,
    ⟨311, 4096, 1, 2, 1, 1⟩,
    ⟨159, 2048, 1, 2, 1, 1⟩,
    ⟨163, 2048, 1, 2, 1, 1⟩,
    ⟨335, 4096, 1, 2, 1, 1⟩,
    ⟨347, 4096, 1, 2, 1, 1⟩,
    ⟨363, 4096, 1, 2, 1, 1⟩,
    ⟨3, 32, 1, 2, 1, 1⟩,
    ⟨415, 4096, 1, 2, 1, 1⟩,
    ⟨463, 4096, 1, 2, 1, 1⟩,
    ⟨545, 4096, 1, 2, 1, 1⟩,
    ⟨357, 2048, 1, 2, 1, 1⟩,
    ⟨75, 256, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_19_c1 : checkBotGridOk 19 1 1 74969 50000 botGrid_19_c1 = true := by
  decide +kernel

def botGrid_19_copt : List GridPt := [
    ⟨89, 4096, 1, 2000, 10003, 10000⟩,
    ⟨33, 1024, 1, 1000, 50029, 50000⟩,
    ⟨79, 2048, 3, 2000, 12511, 12500⟩,
    ⟨11, 256, 7, 4000, 50051, 50000⟩,
    ⟨189, 4096, 1, 500, 25029, 25000⟩,
    ⟨199, 4096, 9, 4000, 10013, 10000⟩,
    ⟨13, 256, 1, 400, 50073, 50000⟩,
    ⟨107, 2048, 1, 400, 50073, 50000⟩,
    ⟨55, 1024, 11, 4000, 626, 625⟩,
    ⟨225, 4096, 11, 4000, 626, 625⟩,
    ⟨115, 2048, 3, 1000, 50087, 50000⟩,
    ⟨233, 4096, 3, 1000, 50087, 50000⟩,
    ⟨237, 4096, 13, 4000, 25047, 25000⟩,
    ⟨15, 256, 13, 4000, 25047, 25000⟩,
    ⟨243, 4096, 13, 4000, 25047, 25000⟩,
    ⟨123, 2048, 13, 4000, 25047, 25000⟩,
    ⟨31, 512, 7, 2000, 25051, 25000⟩,
    ⟨251, 4096, 7, 2000, 25051, 25000⟩,
    ⟨253, 4096, 7, 2000, 25051, 25000⟩,
    ⟨255, 4096, 7, 2000, 25051, 25000⟩,
    ⟨257, 4096, 3, 800, 50109, 50000⟩,
    ⟨259, 4096, 3, 800, 50109, 50000⟩,
    ⟨261, 4096, 3, 800, 50109, 50000⟩,
    ⟨263, 4096, 3, 800, 50109, 50000⟩,
    ⟨265, 4096, 3, 800, 50109, 50000⟩,
    ⟨267, 4096, 1, 250, 12529, 12500⟩,
    ⟨269, 4096, 1, 250, 12529, 12500⟩,
    ⟨135, 2048, 1, 250, 12529, 12500⟩,
    ⟨17, 256, 1, 250, 12529, 12500⟩,
    ⟨137, 2048, 1, 250, 12529, 12500⟩,
    ⟨69, 1024, 17, 4000, 50123, 50000⟩,
    ⟨139, 2048, 17, 4000, 50123, 50000⟩,
    ⟨35, 512, 17, 4000, 50123, 50000⟩,
    ⟨141, 2048, 17, 4000, 50123, 50000⟩,
    ⟨71, 1024, 17, 4000, 50123, 50000⟩,
    ⟨143, 2048, 9, 2000, 5013, 5000⟩,
    ⟨9, 128, 9, 2000, 5013, 5000⟩,
    ⟨291, 4096, 9, 2000, 5013, 5000⟩,
    ⟨293, 4096, 9, 2000, 5013, 5000⟩,
    ⟨37, 512, 19, 4000, 25069, 25000⟩,
    ⟨299, 4096, 19, 4000, 25069, 25000⟩,
    ⟨151, 2048, 1, 200, 10029, 10000⟩,
    ⟨305, 4096, 1, 200, 10029, 10000⟩,
    ⟨309, 4096, 1, 200, 10029, 10000⟩,
    ⟨313, 4096, 21, 4000, 6269, 6250⟩,
    ⟨317, 4096, 21, 4000, 6269, 6250⟩,
    ⟨161, 2048, 11, 2000, 50159, 50000⟩,
    ⟨41, 512, 23, 4000, 50167, 50000⟩,
    ⟨335, 4096, 3, 500, 25087, 25000⟩,
    ⟨343, 4096, 1, 160, 50181, 50000⟩,
    ⟨353, 4096, 13, 2000, 12547, 12500⟩,
    ⟨365, 4096, 7, 1000, 50203, 50000⟩,
    ⟨95, 1024, 3, 400, 50217, 50000⟩,
    ⟨25, 256, 33, 4000, 50239, 50000⟩,
    ⟨213, 2048, 37, 4000, 12567, 12500⟩,
    ⟨463, 4096, 43, 4000, 50311, 50000⟩,
    ⟨65, 512, 53, 4000, 3149, 3125⟩,
    ⟨153, 1024, 7, 400, 12627, 12500⟩,
    ⟨779, 4096, 27, 1000, 10157, 10000⟩,
    ⟨1119, 4096, 203, 4000, 10297, 10000⟩,
    ⟨915, 2048, 59, 500, 53521, 50000⟩,
    ⟨2971, 4096, 547, 2000, 58541, 50000⟩,
    ⟨3867, 4096, 893, 2000, 32341, 25000⟩,
    ⟨1, 1, 1, 2, 66709, 50000⟩
  ]

theorem botGridOk_19_copt : checkBotGridOk 19 89 50 74797 50000 botGrid_19_copt = true := by
  decide +kernel

def botGrid_19_c115 : List GridPt := [
    ⟨87, 4096, 1, 2000, 12501, 12500⟩,
    ⟨129, 4096, 1, 1000, 50007, 50000⟩,
    ⟨77, 2048, 3, 2000, 50011, 50000⟩,
    ⟨43, 1024, 7, 4000, 50013, 50000⟩,
    ⟨23, 512, 1, 500, 25007, 25000⟩,
    ⟨97, 2048, 9, 4000, 3126, 3125⟩,
    ⟨101, 2048, 9, 4000, 3126, 3125⟩,
    ⟨13, 256, 1, 400, 25009, 25000⟩,
    ⟨107, 2048, 1, 400, 25009, 25000⟩,
    ⟨109, 2048, 11, 4000, 2501, 2500⟩,
    ⟨111, 2048, 11, 4000, 2501, 2500⟩,
    ⟨113, 2048, 11, 4000, 2501, 2500⟩,
    ⟨229, 4096, 3, 1000, 50021, 50000⟩,
    ⟨29, 512, 3, 1000, 50021, 50000⟩,
    ⟨235, 4096, 3, 1000, 50021, 50000⟩,
    ⟨237, 4096, 13, 4000, 50023, 50000⟩,
    ⟨239, 4096, 13, 4000, 50023, 50000⟩,
    ⟨241, 4096, 13, 4000, 50023, 50000⟩,
    ⟨243, 4096, 13, 4000, 50023, 50000⟩,
    ⟨245, 4096, 13, 4000, 50023, 50000⟩,
    ⟨247, 4096, 7, 2000, 2001, 2000⟩,
    ⟨249, 4096, 7, 2000, 2001, 2000⟩,
    ⟨125, 2048, 7, 2000, 2001, 2000⟩,
    ⟨63, 1024, 7, 2000, 2001, 2000⟩,
    ⟨127, 2048, 7, 2000, 2001, 2000⟩,
    ⟨255, 4096, 7, 2000, 2001, 2000⟩,
    ⟨257, 4096, 3, 800, 50027, 50000⟩,
    ⟨129, 2048, 3, 800, 50027, 50000⟩,
    ⟨65, 1024, 3, 800, 50027, 50000⟩,
    ⟨261, 4096, 3, 800, 50027, 50000⟩,
    ⟨263, 4096, 3, 800, 50027, 50000⟩,
    ⟨33, 512, 3, 800, 50027, 50000⟩,
    ⟨133, 2048, 3, 800, 50027, 50000⟩,
    ⟨267, 4096, 1, 250, 12507, 12500⟩,
    ⟨269, 4096, 1, 250, 12507, 12500⟩,
    ⟨135, 2048, 1, 250, 12507, 12500⟩,
    ⟨17, 256, 1, 250, 12507, 12500⟩,
    ⟨137, 2048, 1, 250, 12507, 12500⟩,
    ⟨69, 1024, 17, 4000, 5003, 5000⟩,
    ⟨139, 2048, 17, 4000, 5003, 5000⟩,
    ⟨35, 512, 17, 4000, 5003, 5000⟩,
    ⟨141, 2048, 17, 4000, 5003, 5000⟩,
    ⟨71, 1024, 17, 4000, 5003, 5000⟩,
    ⟨287, 4096, 9, 2000, 3127, 3125⟩,
    ⟨289, 4096, 9, 2000, 3127, 3125⟩,
    ⟨73, 1024, 9, 2000, 3127, 3125⟩,
    ⟨295, 4096, 19, 4000, 25017, 25000⟩,
    ⟨299, 4096, 19, 4000, 25017, 25000⟩,
    ⟨303, 4096, 1, 200, 10007, 10000⟩,
    ⟨77, 1024, 1, 200, 10007, 10000⟩,
    ⟨313, 4096, 21, 4000, 50037, 50000⟩,
    ⟨319, 4096, 11, 2000, 50039, 50000⟩,
    ⟨163, 2048, 11, 2000, 50039, 50000⟩,
    ⟨335, 4096, 3, 500, 25021, 25000⟩,
    ⟨173, 2048, 1, 160, 12511, 12500⟩,
    ⟨45, 512, 27, 4000, 3128, 3125⟩,
    ⟨189, 2048, 29, 4000, 50051, 50000⟩,
    ⟨101, 1024, 33, 4000, 25029, 25000⟩,
    ⟨441, 4096, 39, 4000, 50069, 50000⟩,
    ⟨125, 1024, 49, 4000, 25043, 25000⟩,
    ⟨607, 4096, 69, 4000, 50121, 50000⟩,
    ⟨841, 4096, 31, 1000, 25109, 25000⟩,
    ⟨1531, 4096, 87, 1000, 12653, 12500⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_19_c115 : checkBotGridOk 19 23 20 37469 25000 botGrid_19_c115 = true := by
  decide +kernel

def botGrid_19_c125 : List GridPt := [
    ⟨11, 512, 1, 2000, 25003, 25000⟩,
    ⟨65, 2048, 1, 1000, 12503, 12500⟩,
    ⟨155, 4096, 3, 2000, 50017, 50000⟩,
    ⟨43, 1024, 7, 4000, 2501, 2500⟩,
    ⟨185, 4096, 1, 500, 50023, 50000⟩,
    ⟨195, 4096, 9, 4000, 25013, 25000⟩,
    ⟨203, 4096, 9, 4000, 25013, 25000⟩,
    ⟨209, 4096, 1, 400, 12507, 12500⟩,
    ⟨215, 4096, 1, 400, 12507, 12500⟩,
    ⟨219, 4096, 11, 4000, 50031, 50000⟩,
    ⟨7, 128, 11, 4000, 50031, 50000⟩,
    ⟨227, 4096, 3, 1000, 25017, 25000⟩,
    ⟨115, 2048, 3, 1000, 25017, 25000⟩,
    ⟨233, 4096, 3, 1000, 25017, 25000⟩,
    ⟨59, 1024, 3, 1000, 25017, 25000⟩,
    ⟨119, 2048, 13, 4000, 50037, 50000⟩,
    ⟨241, 4096, 13, 4000, 50037, 50000⟩,
    ⟨243, 4096, 13, 4000, 50037, 50000⟩,
    ⟨245, 4096, 13, 4000, 50037, 50000⟩,
    ⟨247, 4096, 7, 2000, 1251, 1250⟩,
    ⟨249, 4096, 7, 2000, 1251, 1250⟩,
    ⟨125, 2048, 7, 2000, 1251, 1250⟩,
    ⟨63, 1024, 7, 2000, 1251, 1250⟩,
    ⟨127, 2048, 7, 2000, 1251, 1250⟩,
    ⟨255, 4096, 7, 2000, 1251, 1250⟩,
    ⟨257, 4096, 3, 800, 25021, 25000⟩,
    ⟨259, 4096, 3, 800, 25021, 25000⟩,
    ⟨65, 1024, 3, 800, 25021, 25000⟩,
    ⟨131, 2048, 3, 800, 25021, 25000⟩,
    ⟨263, 4096, 3, 800, 25021, 25000⟩,
    ⟨265, 4096, 3, 800, 25021, 25000⟩,
    ⟨133, 2048, 3, 800, 25021, 25000⟩,
    ⟨67, 1024, 1, 250, 10009, 10000⟩,
    ⟨269, 4096, 1, 250, 10009, 10000⟩,
    ⟨271, 4096, 1, 250, 10009, 10000⟩,
    ⟨273, 4096, 1, 250, 10009, 10000⟩,
    ⟨275, 4096, 1, 250, 10009, 10000⟩,
    ⟨69, 1024, 17, 4000, 3128, 3125⟩,
    ⟨139, 2048, 17, 4000, 3128, 3125⟩,
    ⟨35, 512, 17, 4000, 3128, 3125⟩,
    ⟨141, 2048, 17, 4000, 3128, 3125⟩,
    ⟨285, 4096, 9, 2000, 50051, 50000⟩,
    ⟨287, 4096, 9, 2000, 50051, 50000⟩,
    ⟨145, 2048, 9, 2000, 50051, 50000⟩,
    ⟨73, 1024, 9, 2000, 50051, 50000⟩,
    ⟨37, 512, 19, 4000, 25027, 25000⟩,
    ⟨299, 4096, 19, 4000, 25027, 25000⟩,
    ⟨303, 4096, 1, 200, 6257, 6250⟩,
    ⟨307, 4096, 1, 200, 6257, 6250⟩,
    ⟨39, 512, 21, 4000, 50059, 50000⟩,
    ⟨317, 4096, 21, 4000, 50059, 50000⟩,
    ⟨81, 1024, 11, 2000, 25031, 25000⟩,
    ⟨83, 1024, 23, 4000, 10013, 10000⟩,
    ⟨341, 4096, 3, 500, 50067, 50000⟩,
    ⟨353, 4096, 13, 2000, 50073, 50000⟩,
    ⟨369, 4096, 7, 1000, 50079, 50000⟩,
    ⟨389, 4096, 31, 4000, 50087, 50000⟩,
    ⟨417, 4096, 7, 800, 25049, 25000⟩,
    ⟨115, 1024, 21, 2000, 25059, 25000⟩,
    ⟨33, 256, 27, 2000, 50151, 50000⟩,
    ⟨655, 4096, 1, 50, 3139, 3125⟩,
    ⟨939, 4096, 3, 80, 50421, 50000⟩,
    ⟨441, 1024, 443, 4000, 12813, 12500⟩,
    ⟨1, 1, 1, 2, 27951, 25000⟩
  ]

theorem botGridOk_19_c125 : checkBotGridOk 19 5 4 749 500 botGrid_19_c125 = true := by
  decide +kernel

def botGrid_19_c138 : List GridPt := [
    ⟨11, 512, 1, 2000, 50009, 50000⟩,
    ⟨65, 2048, 1, 1000, 50017, 50000⟩,
    ⟨39, 1024, 3, 2000, 2001, 2000⟩,
    ⟨173, 4096, 7, 4000, 50029, 50000⟩,
    ⟨93, 2048, 1, 500, 50033, 50000⟩,
    ⟨49, 1024, 9, 4000, 50037, 50000⟩,
    ⟨51, 1024, 1, 400, 50041, 50000⟩,
    ⟨211, 4096, 1, 400, 50041, 50000⟩,
    ⟨27, 512, 11, 4000, 10009, 10000⟩,
    ⟨221, 4096, 11, 4000, 10009, 10000⟩,
    ⟨225, 4096, 11, 4000, 10009, 10000⟩,
    ⟨229, 4096, 3, 1000, 50049, 50000⟩,
    ⟨29, 512, 3, 1000, 50049, 50000⟩,
    ⟨235, 4096, 3, 1000, 50049, 50000⟩,
    ⟨119, 2048, 13, 4000, 50053, 50000⟩,
    ⟨15, 256, 13, 4000, 50053, 50000⟩,
    ⟨243, 4096, 13, 4000, 50053, 50000⟩,
    ⟨245, 4096, 13, 4000, 50053, 50000⟩,
    ⟨247, 4096, 7, 2000, 50057, 50000⟩,
    ⟨249, 4096, 7, 2000, 50057, 50000⟩,
    ⟨251, 4096, 7, 2000, 50057, 50000⟩,
    ⟨253, 4096, 7, 2000, 50057, 50000⟩,
    ⟨127, 2048, 7, 2000, 50057, 50000⟩,
    ⟨1, 16, 7, 2000, 50057, 50000⟩,
    ⟨129, 2048, 3, 800, 50061, 50000⟩,
    ⟨259, 4096, 3, 800, 50061, 50000⟩,
    ⟨261, 4096, 3, 800, 50061, 50000⟩,
    ⟨263, 4096, 3, 800, 50061, 50000⟩,
    ⟨33, 512, 3, 800, 50061, 50000⟩,
    ⟨133, 2048, 3, 800, 50061, 50000⟩,
    ⟨267, 4096, 1, 250, 10013, 10000⟩,
    ⟨269, 4096, 1, 250, 10013, 10000⟩,
    ⟨271, 4096, 1, 250, 10013, 10000⟩,
    ⟨17, 256, 1, 250, 10013, 10000⟩,
    ⟨137, 2048, 1, 250, 10013, 10000⟩,
    ⟨69, 1024, 17, 4000, 50069, 50000⟩,
    ⟨139, 2048, 17, 4000, 50069, 50000⟩,
    ⟨279, 4096, 17, 4000, 50069, 50000⟩,
    ⟨281, 4096, 17, 4000, 50069, 50000⟩,
    ⟨71, 1024, 17, 4000, 50069, 50000⟩,
    ⟨143, 2048, 9, 2000, 50073, 50000⟩,
    ⟨9, 128, 9, 2000, 50073, 50000⟩,
    ⟨291, 4096, 9, 2000, 50073, 50000⟩,
    ⟨293, 4096, 9, 2000, 50073, 50000⟩,
    ⟨37, 512, 19, 4000, 50077, 50000⟩,
    ⟨75, 1024, 19, 4000, 50077, 50000⟩,
    ⟨303, 4096, 1, 200, 50081, 50000⟩,
    ⟨307, 4096, 1, 200, 50081, 50000⟩,
    ⟨39, 512, 21, 4000, 10017, 10000⟩,
    ⟨317, 4096, 21, 4000, 10017, 10000⟩,
    ⟨323, 4096, 11, 2000, 50089, 50000⟩,
    ⟨331, 4096, 23, 4000, 50093, 50000⟩,
    ⟨339, 4096, 3, 500, 50097, 50000⟩,
    ⟨175, 2048, 13, 2000, 10021, 10000⟩,
    ⟨363, 4096, 27, 4000, 50109, 50000⟩,
    ⟨95, 1024, 3, 400, 50121, 50000⟩,
    ⟨101, 1024, 33, 4000, 25067, 25000⟩,
    ⟨437, 4096, 19, 2000, 25077, 25000⟩,
    ⟨487, 4096, 47, 4000, 5019, 5000⟩,
    ⟨571, 4096, 31, 2000, 50251, 50000⟩,
    ⟨731, 4096, 97, 4000, 50393, 50000⟩,
    ⟨1097, 4096, 49, 1000, 12699, 12500⟩,
    ⟨1045, 2048, 37, 250, 26221, 25000⟩,
    ⟨1, 1, 1, 2, 58737, 50000⟩
  ]

theorem botGridOk_19_c138 : checkBotGridOk 19 69 50 9361 6250 botGrid_19_c138 = true := by
  decide +kernel

def botGrid_19_c150 : List GridPt := [
    ⟨11, 512, 1, 2000, 50011, 50000⟩,
    ⟨131, 4096, 1, 1000, 50021, 50000⟩,
    ⟨39, 1024, 3, 2000, 50031, 50000⟩,
    ⟨87, 2048, 7, 4000, 12509, 12500⟩,
    ⟨187, 4096, 1, 500, 50041, 50000⟩,
    ⟨197, 4096, 9, 4000, 25023, 25000⟩,
    ⟨205, 4096, 1, 400, 50051, 50000⟩,
    ⟨53, 1024, 1, 400, 50051, 50000⟩,
    ⟨217, 4096, 11, 4000, 6257, 6250⟩,
    ⟨111, 2048, 11, 4000, 6257, 6250⟩,
    ⟨113, 2048, 11, 4000, 6257, 6250⟩,
    ⟨115, 2048, 3, 1000, 50061, 50000⟩,
    ⟨117, 2048, 3, 1000, 50061, 50000⟩,
    ⟨237, 4096, 13, 4000, 25033, 25000⟩,
    ⟨239, 4096, 13, 4000, 25033, 25000⟩,
    ⟨121, 2048, 13, 4000, 25033, 25000⟩,
    ⟨61, 1024, 13, 4000, 25033, 25000⟩,
    ⟨247, 4096, 7, 2000, 6259, 6250⟩,
    ⟨249, 4096, 7, 2000, 6259, 6250⟩,
    ⟨251, 4096, 7, 2000, 6259, 6250⟩,
    ⟨253, 4096, 7, 2000, 6259, 6250⟩,
    ⟨127, 2048, 7, 2000, 6259, 6250⟩,
    ⟨1, 16, 7, 2000, 6259, 6250⟩,
    ⟨129, 2048, 3, 800, 50077, 50000⟩,
    ⟨65, 1024, 3, 800, 50077, 50000⟩,
    ⟨261, 4096, 3, 800, 50077, 50000⟩,
    ⟨263, 4096, 3, 800, 50077, 50000⟩,
    ⟨265, 4096, 3, 800, 50077, 50000⟩,
    ⟨133, 2048, 3, 800, 50077, 50000⟩,
    ⟨67, 1024, 1, 250, 25041, 25000⟩,
    ⟨135, 2048, 1, 250, 25041, 25000⟩,
    ⟨271, 4096, 1, 250, 25041, 25000⟩,
    ⟨273, 4096, 1, 250, 25041, 25000⟩,
    ⟨275, 4096, 1, 250, 25041, 25000⟩,
    ⟨277, 4096, 17, 4000, 50087, 50000⟩,
    ⟨139, 2048, 17, 4000, 50087, 50000⟩,
    ⟨35, 512, 17, 4000, 50087, 50000⟩,
    ⟨141, 2048, 17, 4000, 50087, 50000⟩,
    ⟨71, 1024, 17, 4000, 50087, 50000⟩,
    ⟨287, 4096, 9, 2000, 12523, 12500⟩,
    ⟨289, 4096, 9, 2000, 12523, 12500⟩,
    ⟨291, 4096, 9, 2000, 12523, 12500⟩,
    ⟨147, 2048, 19, 4000, 50097, 50000⟩,
    ⟨297, 4096, 19, 4000, 50097, 50000⟩,
    ⟨75, 1024, 19, 4000, 50097, 50000⟩,
    ⟨19, 256, 1, 200, 25051, 25000⟩,
    ⟨77, 1024, 1, 200, 25051, 25000⟩,
    ⟨39, 512, 21, 4000, 50107, 50000⟩,
    ⟨317, 4096, 21, 4000, 50107, 50000⟩,
    ⟨323, 4096, 11, 2000, 3132, 3125⟩,
    ⟨329, 4096, 23, 4000, 50117, 50000⟩,
    ⟨337, 4096, 3, 500, 25061, 25000⟩,
    ⟨347, 4096, 1, 160, 50127, 50000⟩,
    ⟨179, 2048, 27, 4000, 25069, 25000⟩,
    ⟨373, 4096, 29, 4000, 12537, 12500⟩,
    ⟨393, 4096, 1, 125, 50163, 50000⟩,
    ⟨105, 1024, 9, 1000, 50183, 50000⟩,
    ⟨459, 4096, 21, 2000, 25107, 25000⟩,
    ⟨519, 4096, 13, 1000, 10053, 10000⟩,
    ⟨311, 2048, 73, 4000, 12593, 12500⟩,
    ⟨825, 4096, 3, 100, 12653, 12500⟩,
    ⟨1295, 4096, 261, 4000, 51341, 50000⟩,
    ⟨2429, 4096, 767, 4000, 54043, 50000⟩,
    ⟨1, 1, 1, 2, 30619, 25000⟩
  ]

theorem botGridOk_19_c150 : checkBotGridOk 19 3 2 74857 50000 botGrid_19_c150 = true := by
  decide +kernel

def botGrid_19_c200 : List GridPt := [
    ⟨151, 4096, 3, 2000, 50053, 50000⟩,
    ⟨287, 4096, 9, 2000, 50157, 50000⟩,
    ⟨473, 4096, 11, 1000, 50383, 50000⟩,
    ⟨815, 4096, 117, 4000, 2041, 2000⟩,
    ⟨1555, 4096, 357, 4000, 53191, 50000⟩,
    ⟨11, 16, 497, 2000, 59399, 50000⟩,
    ⟨1915, 2048, 1753, 4000, 16937, 12500⟩,
    ⟨4085, 4096, 199, 400, 70589, 50000⟩,
    ⟨4095, 4096, 1, 2, 70711, 50000⟩,
    ⟨1, 1, 1, 2, 70711, 50000⟩
  ]

theorem botGridOk_19_c200 : checkBotGridOk 19 2 1 14139 10000 botGrid_19_c200 = true := by
  decide +kernel

def botGrid_19_c225 : List GridPt := [
    ⟨259, 4096, 3, 800, 50153, 50000⟩,
    ⟨679, 4096, 17, 800, 5087, 5000⟩,
    ⟨1605, 4096, 377, 4000, 13493, 12500⟩,
    ⟨381, 512, 229, 800, 12613, 10000⟩,
    ⟨493, 512, 58, 125, 72843, 50000⟩,
    ⟨4093, 4096, 999, 2000, 7497, 5000⟩,
    ⟨4095, 4096, 1, 2, 75001, 50000⟩,
    ⟨1, 1, 1, 2, 75001, 50000⟩
  ]

theorem botGridOk_19_c225 : checkBotGridOk 19 9 4 66651 50000 botGrid_19_c225 = true := by
  decide +kernel

def botGrid_19_c260 : List GridPt := [
    ⟨239, 2048, 9, 800, 50541, 50000⟩,
    ⟨1555, 4096, 357, 4000, 13613, 12500⟩,
    ⟨3157, 4096, 1221, 4000, 33467, 25000⟩,
    ⟨499, 512, 1901, 4000, 78739, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 20151, 12500⟩,
    ⟨4095, 4096, 1, 2, 80623, 50000⟩,
    ⟨1, 1, 1, 2, 80623, 50000⟩
  ]

theorem botGridOk_19_c260 : checkBotGridOk 19 13 5 61999 50000 botGrid_19_c260 = true := by
  decide +kernel

def botGrid_19_c300 : List GridPt := [
    ⟨785, 4096, 11, 400, 25767, 25000⟩,
    ⟨605, 1024, 381, 2000, 1541, 1250⟩,
    ⟨473, 512, 107, 250, 80017, 50000⟩,
    ⟨2043, 2048, 1991, 4000, 86389, 50000⟩,
    ⟨4095, 4096, 1, 2, 86603, 50000⟩,
    ⟨1, 1, 1, 2, 86603, 50000⟩
  ]

theorem botGridOk_19_c300 : checkBotGridOk 19 3 1 14431 12500 botGrid_19_c300 = true := by
  decide +kernel

def botGrid_19_c350 : List GridPt := [
    ⟨9, 32, 107, 2000, 26733, 25000⟩,
    ⟨381, 512, 229, 800, 71567, 50000⟩,
    ⟨1997, 2048, 1903, 4000, 90743, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 93513, 50000⟩,
    ⟨4095, 4096, 1, 2, 46771, 25000⟩,
    ⟨1, 1, 1, 2, 46771, 25000⟩
  ]

theorem botGridOk_19_c350 : checkBotGridOk 19 7 2 26719 25000 botGrid_19_c350 = true := by
  decide +kernel

def botGrid_19_c400 : List GridPt := [
    ⟨181, 512, 79, 1000, 55787, 50000⟩,
    ⟨3379, 4096, 1383, 4000, 80749, 50000⟩,
    ⟨4053, 4096, 1959, 4000, 9859, 5000⟩,
    ⟨4095, 4096, 1, 2, 2, 1⟩,
    ⟨1, 1, 1, 2, 2, 1⟩
  ]

theorem botGridOk_19_c400 : checkBotGridOk 19 4 1 24991 25000 botGrid_19_c400 = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_19_r4_w3_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((72349 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (72349 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24927) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w25_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15103 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (15103 / 20 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 13009) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w13_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15741 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (15741 / 20 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27117) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w27_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8193 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (8193 / 10 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7057) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17039 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (17039 / 20 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w29_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44239 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (44239 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 7621) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22951 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (22951 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w31_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1903 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (1903 / 2 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 32783) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((98523 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (98523 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w33_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4077 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (4077 / 4 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 17559) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5267 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (5267 / 5 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w35_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1088 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (1088 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 18743) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r4_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22453 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (22453 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w37_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4657 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (4657 / 4 : ℚ))
    (R_lo_num := 28437) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24791 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (24791 / 20 : ℚ))
    (R_lo_num := 737) (R_lo_den := 250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w39_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26377 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (26377 / 20 : ℚ))
    (R_lo_num := 15281) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28047 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (28047 / 20 : ℚ))
    (R_lo_num := 7921) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w41_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14901 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (14901 / 10 : ℚ))
    (R_lo_num := 16423) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31649 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (31649 / 20 : ℚ))
    (R_lo_num := 34051) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w43_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8398 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (8398 / 5 : ℚ))
    (R_lo_num := 35301) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7127 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (7127 / 4 : ℚ))
    (R_lo_num := 9149) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18891 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (18891 / 10 : ℚ))
    (R_lo_num := 37939) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2002 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2002 : ℚ))
    (R_lo_num := 9833) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42411 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (42411 / 20 : ℚ))
    (R_lo_num := 1631) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((44903 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (44903 / 20 : ℚ))
    (R_lo_num := 42271) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2376 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (2376 : ℚ))
    (R_lo_num := 21911) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5027 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (5027 / 2 : ℚ))
    (R_lo_num := 45431) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53157 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (53157 / 20 : ℚ))
    (R_lo_num := 23549) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14047 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (14047 / 5 : ℚ))
    (R_lo_num := 24413) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5937 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (5937 / 2 : ℚ))
    (R_lo_num := 25309) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6271 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (6271 / 2 : ℚ))
    (R_lo_num := 2099) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13243 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (13243 / 4 : ℚ))
    (R_lo_num := 54401) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((69893 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (69893 / 20 : ℚ))
    (R_lo_num := 56397) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18438 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (18438 / 5 : ℚ))
    (R_lo_num := 58467) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((77799 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (77799 / 20 : ℚ))
    (R_lo_num := 15153) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16409 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (16409 / 4 : ℚ))
    (R_lo_num := 15709) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((86497 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (86497 / 20 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((91167 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (91167 / 20 : ℚ))
    (R_lo_num := 67533) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((96061 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (96061 / 20 : ℚ))
    (R_lo_num := 70011) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25298 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (25298 / 5 : ℚ))
    (R_lo_num := 3629) (R_lo_den := 500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10657 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10657 / 2 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((112207 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (112207 / 20 : ℚ))
    (R_lo_num := 19501) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23623 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (23623 / 4 : ℚ))
    (R_lo_num := 80867) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31076 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (31076 / 5 : ℚ))
    (R_lo_num := 41917) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13079 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (13079 / 2 : ℚ))
    (R_lo_num := 86911) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((137583 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (137583 / 20 : ℚ))
    (R_lo_num := 901) (R_lo_den := 100)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((72349 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (72349 / 10 : ℚ))
    (R_lo_num := 46703) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38038 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (38038 / 5 : ℚ))
    (R_lo_num := 48417) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((39989 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (39989 / 5 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16813 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (16813 / 2 : ℚ))
    (R_lo_num := 104071) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((176687 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (176687 / 20 : ℚ))
    (R_lo_num := 10789) (R_lo_den := 1000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((92823 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (92823 / 10 : ℚ))
    (R_lo_num := 111849) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48756 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (48756 / 5 : ℚ))
    (R_lo_num := 115953) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10242 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (10242 : ℚ))
    (R_lo_num := 7513) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43023 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (43023 / 4 : ℚ))
    (R_lo_num := 124619) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56467 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (56467 / 5 : ℚ))
    (R_lo_num := 16149) (R_lo_den := 1250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((237121 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (237121 / 20 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((49779 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (49779 / 4 : ℚ))
    (R_lo_num := 8678) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((130607 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (130607 / 10 : ℚ))
    (R_lo_num := 143943) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((137051 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (137051 / 10 : ℚ))
    (R_lo_num := 5969) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((71896 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (71896 / 5 : ℚ))
    (R_lo_num := 154701) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((150843 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (150843 / 10 : ℚ))
    (R_lo_num := 80189) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((79109 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (79109 / 5 : ℚ))
    (R_lo_num := 166263) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((165931 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (165931 / 10 : ℚ))
    (R_lo_num := 43091) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((69599 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (69599 / 4 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((506493 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (506493 / 20 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((366029 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (366029 / 10 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((262954 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (262954 / 5 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((300707 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (300707 / 4 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1069849 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1069849 / 10 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3033131 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (3033131 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r4_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1071186 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1071186 / 5 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2841 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (2841 / 5 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w29_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59009 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (59009 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 7621) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15307 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (15307 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w31_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3173 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (3173 / 5 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 32783) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((65709 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (65709 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w33_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3399 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (3399 / 5 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 17559) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35129 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (35129 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w35_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18141 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (18141 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 18743) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2995 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (2995 / 4 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w37_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((77209 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (77209 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 19943) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1591 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (1591 / 2 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w39_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((81911 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (81911 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8463) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((84279 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (84279 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w41_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21666 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (21666 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 4477) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22264 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (22264 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w43_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22866 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (22866 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 189) (s2_lo_den := 40)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((46939 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (46939 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r5_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24077 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (24077 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 6219) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20061 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (20061 / 20 : ℚ))
    (R_lo_num := 9833) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2125 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (2125 / 2 : ℚ))
    (R_lo_num := 1631) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((11249 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (11249 / 10 : ℚ))
    (R_lo_num := 42271) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23809 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (23809 / 20 : ℚ))
    (R_lo_num := 21911) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25187 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (25187 / 20 : ℚ))
    (R_lo_num := 45431) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13317 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (13317 / 10 : ℚ))
    (R_lo_num := 23549) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((7038 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (7038 / 5 : ℚ))
    (R_lo_num := 24413) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29747 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (29747 / 20 : ℚ))
    (R_lo_num := 25309) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1571 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (1571 : ℚ))
    (R_lo_num := 2099) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33177 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (33177 / 20 : ℚ))
    (R_lo_num := 54401) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((35019 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (35019 / 20 : ℚ))
    (R_lo_num := 56397) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36953 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (36953 / 20 : ℚ))
    (R_lo_num := 58467) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38981 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (38981 / 20 : ℚ))
    (R_lo_num := 15153) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10277 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (10277 / 5 : ℚ))
    (R_lo_num := 15709) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((43339 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (43339 / 20 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22839 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (22839 / 10 : ℚ))
    (R_lo_num := 67533) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48131 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (48131 / 20 : ℚ))
    (R_lo_num := 70011) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25351 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (25351 / 10 : ℚ))
    (R_lo_num := 3629) (R_lo_den := 500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((13349 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (13349 / 5 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56221 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (56221 / 20 : ℚ))
    (R_lo_num := 19501) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((59181 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (59181 / 20 : ℚ))
    (R_lo_num := 80867) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31141 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (31141 / 10 : ℚ))
    (R_lo_num := 41917) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((65531 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (65531 / 20 : ℚ))
    (R_lo_num := 86911) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13787 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (13787 / 4 : ℚ))
    (R_lo_num := 901) (R_lo_den := 100)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3625 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (3625 : ℚ))
    (R_lo_num := 46703) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15247 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (15247 / 4 : ℚ))
    (R_lo_num := 48417) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16029 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (16029 / 4 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4212 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (4212 : ℚ))
    (R_lo_num := 104071) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22132 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (22132 / 5 : ℚ))
    (R_lo_num := 10789) (R_lo_den := 1000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23254 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (23254 / 5 : ℚ))
    (R_lo_num := 111849) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19543 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (19543 / 4 : ℚ))
    (R_lo_num := 115953) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51317 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (51317 / 10 : ℚ))
    (R_lo_num := 7513) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((53891 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (53891 / 10 : ℚ))
    (R_lo_num := 124619) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((113169 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (113169 / 20 : ℚ))
    (R_lo_num := 16149) (R_lo_den := 1250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((29702 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (29702 / 5 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((124707 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (124707 / 20 : ℚ))
    (R_lo_num := 8678) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((130879 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (130879 / 20 : ℚ))
    (R_lo_num := 143943) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((137337 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (137337 / 20 : ℚ))
    (R_lo_num := 5969) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36023 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (36023 / 5 : ℚ))
    (R_lo_num := 154701) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((75579 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (75579 / 10 : ℚ))
    (R_lo_num := 80189) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39637 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (39637 / 5 : ℚ))
    (R_lo_num := 166263) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((166277 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (166277 / 20 : ℚ))
    (R_lo_num := 43091) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8718 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (8718 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((50755 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (50755 / 4 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((366793 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (366793 / 20 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((263503 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (263503 / 10 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((753337 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (753337 / 20 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((536041 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (536041 / 10 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((379933 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (379933 / 5 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r5_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((429369 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (429369 / 4 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w33_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22669 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (22669 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 17559) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23429 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (23429 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w35_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12099 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (12099 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 18743) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((49937 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (49937 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w37_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25747 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (25747 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 19943) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10611 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (10611 / 20 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w39_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5463 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (5463 / 10 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8463) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((56209 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (56209 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w41_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57799 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (57799 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 4477) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11879 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (11879 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w43_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((61001 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (61001 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 189) (s2_lo_den := 40)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((62611 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (62611 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64231 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (64231 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 6219) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32927 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (32927 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 51009) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((67489 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (67489 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 2091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((2765 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (2765 / 4 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 26771) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70771 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (70771 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 54817) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((36209 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (36209 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56093) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37037 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (37037 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 3586) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((75733 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (75733 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 58661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((77399 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (77399 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 59951) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r6_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19767 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (19767 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 15311) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16623 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (16623 / 20 : ℚ))
    (R_lo_num := 54401) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21933 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21933 / 25 : ℚ))
    (R_lo_num := 56397) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23144 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (23144 / 25 : ℚ))
    (R_lo_num := 58467) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24414 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (24414 / 25 : ℚ))
    (R_lo_num := 15153) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20597 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (20597 / 20 : ℚ))
    (R_lo_num := 15709) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10857 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (10857 / 10 : ℚ))
    (R_lo_num := 32571) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22887 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (22887 / 20 : ℚ))
    (R_lo_num := 67533) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4823 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (4823 / 4 : ℚ))
    (R_lo_num := 70011) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25403 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (25403 / 20 : ℚ))
    (R_lo_num := 3629) (R_lo_den := 500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((13377 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (13377 / 10 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28169 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (28169 / 20 : ℚ))
    (R_lo_num := 19501) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7413 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (7413 / 5 : ℚ))
    (R_lo_num := 80867) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15603 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (15603 / 10 : ℚ))
    (R_lo_num := 41917) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16417 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (16417 / 10 : ℚ))
    (R_lo_num := 86911) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34539 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (34539 / 20 : ℚ))
    (R_lo_num := 901) (R_lo_den := 100)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7265 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (7265 / 4 : ℚ))
    (R_lo_num := 46703) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38197 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (38197 / 20 : ℚ))
    (R_lo_num := 48417) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10039 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (10039 / 5 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10552 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (10552 / 5 : ℚ))
    (R_lo_num := 104071) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11089 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (11089 / 5 : ℚ))
    (R_lo_num := 10789) (R_lo_den := 1000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9321 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (9321 / 4 : ℚ))
    (R_lo_num := 111849) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((48959 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (48959 / 20 : ℚ))
    (R_lo_num := 115953) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12856 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (12856 / 5 : ℚ))
    (R_lo_num := 7513) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((54003 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (54003 / 20 : ℚ))
    (R_lo_num := 124619) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56703 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (56703 / 20 : ℚ))
    (R_lo_num := 16149) (R_lo_den := 1250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((14882 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (14882 / 5 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15621 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (15621 / 5 : ℚ))
    (R_lo_num := 8678) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16394 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (16394 / 5 : ℚ))
    (R_lo_num := 143943) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((68811 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (68811 / 20 : ℚ))
    (R_lo_num := 5969) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18049 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (18049 / 5 : ℚ))
    (R_lo_num := 154701) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18934 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (18934 / 5 : ℚ))
    (R_lo_num := 80189) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((79439 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (79439 / 20 : ℚ))
    (R_lo_num := 166263) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20828 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (20828 / 5 : ℚ))
    (R_lo_num := 43091) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43681 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (43681 / 10 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((31788 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (31788 / 5 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((183779 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (183779 / 20 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((264053 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (264053 / 20 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((75491 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (75491 / 4 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((26858 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (26858 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((190363 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (190363 / 5 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r6_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1075663 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1075663 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8846 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (8846 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w39_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7287 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (7287 / 20 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8463) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9372 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (9372 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w41_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38549 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (38549 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 4477) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((39613 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (39613 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w43_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10171 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (10171 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 189) (s2_lo_den := 40)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20879 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (20879 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((42839 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (42839 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 6219) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((43921 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (43921 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 51009) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45011 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (45011 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 2091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((23051 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (23051 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 26771) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((472 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (472 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 54817) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24149 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (24149 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56093) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((49403 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (49403 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 3586) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5051 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (5051 / 10 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 58661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2581 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2581 / 5 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 59951) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26367 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (26367 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 15311) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1077 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (1077 / 2 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3127) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5497 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (5497 / 10 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 63841) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5609 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (5609 / 10 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 32571) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14304 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (14304 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1329) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((58343 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (58343 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33879) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((59469 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (59469 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 34533) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15149 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15149 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 563) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r7_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30861 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (30861 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 71683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31821 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (31821 / 50 : ℚ))
    (R_lo_num := 3629) (R_lo_den := 500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((16756 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (16756 / 25 : ℚ))
    (R_lo_num := 75243) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7057 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (7057 / 10 : ℚ))
    (R_lo_num := 19501) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14857 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (14857 / 20 : ℚ))
    (R_lo_num := 80867) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39089 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (39089 / 50 : ℚ))
    (R_lo_num := 41917) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((82257 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (82257 / 100 : ℚ))
    (R_lo_num := 86911) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((86529 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (86529 / 100 : ℚ))
    (R_lo_num := 901) (R_lo_den := 100)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22751 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (22751 / 25 : ℚ))
    (R_lo_num := 46703) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23923 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (23923 / 25 : ℚ))
    (R_lo_num := 48417) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1006 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (1006 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5287 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (5287 / 5 : ℚ))
    (R_lo_num := 104071) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5556 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (5556 / 5 : ℚ))
    (R_lo_num := 10789) (R_lo_den := 1000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23351 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (23351 / 20 : ℚ))
    (R_lo_num := 111849) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((24531 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (24531 / 20 : ℚ))
    (R_lo_num := 115953) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5153 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (5153 / 4 : ℚ))
    (R_lo_num := 7513) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13529 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (13529 / 10 : ℚ))
    (R_lo_num := 124619) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2841 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (2841 / 2 : ℚ))
    (R_lo_num := 16149) (R_lo_den := 1250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((14913 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (14913 / 10 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31307 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (31307 / 20 : ℚ))
    (R_lo_num := 8678) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8214 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (8214 / 5 : ℚ))
    (R_lo_num := 143943) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34477 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (34477 / 20 : ℚ))
    (R_lo_num := 5969) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((36173 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (36173 / 20 : ℚ))
    (R_lo_num := 154701) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37947 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (37947 / 20 : ℚ))
    (R_lo_num := 80189) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19901 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (19901 / 10 : ℚ))
    (R_lo_num := 166263) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41743 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (41743 / 20 : ℚ))
    (R_lo_num := 43091) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10943 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (10943 / 5 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((63709 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (63709 / 20 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((92081 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (92081 / 20 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((66151 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (66151 / 10 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((189121 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (189121 / 20 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((269141 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (269141 / 20 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((381521 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (381521 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r7_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((269477 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (269477 / 10 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28571 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (28571 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 6219) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29293 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (29293 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 51009) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1501 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1501 / 5 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 2091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((30747 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (30747 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 26771) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31479 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (31479 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 54817) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8053 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (8053 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56093) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32949 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (32949 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 3586) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33687 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (33687 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 58661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8607 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (8607 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 59951) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3517 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (3517 / 10 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 15311) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17957 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (17957 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3127) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18331 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (18331 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 63841) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37409 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (37409 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 32571) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1908 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (1908 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1329) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38911 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (38911 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33879) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19831 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (19831 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 34533) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20207 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (20207 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 563) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8233 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (8233 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 71683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41917 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (41917 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4562) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((10667 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (10667 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 743) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43419 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (43419 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 9451) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44171 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (44171 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76917) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22461 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (22461 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 3129) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22837 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (22837 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39767) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1857 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (1857 / 4 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 40421) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r8_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11794 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (11794 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1643) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9589 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (9589 / 20 : ℚ))
    (R_lo_num := 48417) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10081 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (10081 / 20 : ℚ))
    (R_lo_num := 100387) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2649 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (2649 / 5 : ℚ))
    (R_lo_num := 104071) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((55677 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (55677 / 100 : ℚ))
    (R_lo_num := 10789) (R_lo_den := 1000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((585 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (585 : ℚ))
    (R_lo_num := 111849) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((12291 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (12291 / 20 : ℚ))
    (R_lo_num := 115953) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64549 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (64549 / 100 : ℚ))
    (R_lo_num := 7513) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((33893 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (33893 / 50 : ℚ))
    (R_lo_num := 124619) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2847 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (2847 / 4 : ℚ))
    (R_lo_num := 16149) (R_lo_den := 1250)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((74721 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (74721 / 100 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((78431 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (78431 / 100 : ℚ))
    (R_lo_num := 8678) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((82313 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (82313 / 100 : ℚ))
    (R_lo_num := 143943) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43187 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (43187 / 50 : ℚ))
    (R_lo_num := 5969) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((45311 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (45311 / 50 : ℚ))
    (R_lo_num := 154701) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47533 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (47533 / 50 : ℚ))
    (R_lo_num := 80189) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((49857 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (49857 / 50 : ℚ))
    (R_lo_num := 166263) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4183 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (4183 / 4 : ℚ))
    (R_lo_num := 43091) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21931 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (21931 / 20 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((31921 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (31921 / 20 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11534 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (11534 / 5 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((66289 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (66289 / 20 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((47379 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (47379 / 10 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((134851 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (134851 / 20 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((95579 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (95579 / 10 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r8_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((13502 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (13502 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22467 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (22467 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 58661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22961 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (22961 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 59951) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5864 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (5864 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 15311) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23953 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (23953 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3127) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((24451 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (24451 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 63841) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24949 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (24949 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 32571) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((509 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (509 / 2 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1329) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25951 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (25951 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33879) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6613 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (6613 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 34533) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13477 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (13477 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 563) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5491 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (5491 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 71683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6989 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (6989 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4562) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((28457 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (28457 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 743) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14479 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (14479 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 9451) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29459 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (29459 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76917) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1498 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1498 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 3129) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30461 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (30461 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39767) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15481 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (15481 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 40421) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((31463 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (31463 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1643) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6393 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (6393 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16233 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (16233 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 84767) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32967 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (32967 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 21519) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8367 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (8367 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10923) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33969 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (33969 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 22173) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3447 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (3447 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90001) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34971 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (34971 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 91309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35473 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (35473 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46309) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r9_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17987 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (17987 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46963) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((18719 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (18719 / 50 : ℚ))
    (R_lo_num := 133933) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39297 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (39297 / 100 : ℚ))
    (R_lo_num := 8678) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20621 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (20621 / 50 : ℚ))
    (R_lo_num := 143943) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43277 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (43277 / 100 : ℚ))
    (R_lo_num := 5969) (R_lo_den := 400)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22703 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (22703 / 50 : ℚ))
    (R_lo_num := 154701) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11908 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (11908 / 25 : ℚ))
    (R_lo_num := 80189) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((49961 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (49961 / 100 : ℚ))
    (R_lo_num := 166263) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((52397 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (52397 / 100 : ℚ))
    (R_lo_num := 43091) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13736 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (13736 / 25 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((79969 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (79969 / 100 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5779 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (5779 / 5 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((33213 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (33213 / 20 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((23739 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (23739 / 10 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((33783 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (33783 / 10 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((95779 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (95779 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r9_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((135301 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (135301 / 20 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w5_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((732 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (732 / 25 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 1433) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w3_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3349 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (3349 / 100 : ℚ))
    (u0Num := 1) (u0Den := 8)
    (s2_lo_num := 1639) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w7_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3801 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (3801 / 100 : ℚ))
    (u0Num := 11) (u0Den := 64)
    (s2_lo_num := 14881) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w1_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((4277 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (4277 / 100 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 8373) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w9_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((191 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (191 / 4 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 3739) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w5_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((529 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (529 / 10 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 2071) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w11_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2911 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (2911 / 50 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 22793) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w3_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6367 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (6367 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24927) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w25_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3323 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (3323 / 50 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 13009) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w13_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3463 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (3463 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27117) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w27_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((721 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (721 / 10 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7057) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3749 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (3749 / 50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w29_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3893 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (3893 / 50 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 7621) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8079 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (8079 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w31_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4187 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (4187 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 32783) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((8671 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (8671 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w33_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((897 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (897 / 10 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 17559) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9271 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (9271 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w35_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((383 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (383 / 4 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 18743) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((494 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (494 / 5 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w37_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2547 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (2547 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 19943) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10497 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (10497 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w39_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10809 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (10809 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8463) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11121 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (11121 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w41_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2859 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (2859 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 4477) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11751 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (11751 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w43_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12069 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (12069 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 189) (s2_lo_den := 40)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3097 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (3097 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3177 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (3177 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 6219) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13029 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (13029 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 51009) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13353 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (13353 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 2091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3419 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3419 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 26771) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7001 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (7001 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 54817) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3582 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (3582 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56093) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3664 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (3664 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 3586) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3746 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (3746 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 58661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7657 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (7657 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 59951) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3911 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (3911 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 15311) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((639 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (639 / 4 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3127) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16307 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (16307 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 63841) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((832 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (832 / 5 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 32571) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8487 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (8487 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1329) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4327 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (4327 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33879) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8821 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (8821 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 34533) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4494 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (4494 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 563) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1831 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1831 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 71683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3729 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (3729 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4562) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((18979 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (18979 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 743) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19313 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (19313 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 9451) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19647 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (19647 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76917) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9991 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (9991 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 3129) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5079 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (5079 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39767) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((413 / 2 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (413 / 2 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 40421) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5246 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (5246 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1643) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21319 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (21319 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21653 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (21653 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 84767) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21987 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (21987 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 21519) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22321 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (22321 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10923) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4531 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (4531 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 22173) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2299 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (2299 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90001) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5831 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (5831 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 91309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11829 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (11829 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46309) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5998 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (5998 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46963) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((24327 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (24327 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19047) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24661 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (24661 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 96543) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4999 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (4999 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 97851) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25329 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (25329 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 2479) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((25663 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (25663 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 25117) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12999 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (12999 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 101777) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6583 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (6583 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20617) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r10_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13333 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (13333 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 104393) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((27529 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (27529 / 100 : ℚ))
    (R_lo_num := 178689) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10017 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10017 / 25 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14478 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (14478 / 25 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((83207 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (83207 / 100 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5947 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (5947 / 5 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((33853 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (33853 / 20 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((47989 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (47989 / 20 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r10_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((16948 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (16948 / 5 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w5_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1953 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1953 / 100 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 1433) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w3_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2233 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (2233 / 100 : ℚ))
    (u0Num := 1) (u0Den := 8)
    (s2_lo_num := 1639) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w7_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((507 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (507 / 20 : ℚ))
    (u0Num := 11) (u0Den := 64)
    (s2_lo_num := 14881) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w1_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((713 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (713 / 25 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 8373) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w9_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((796 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (796 / 25 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 3739) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w5_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((882 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (882 / 25 : ℚ))
    (u0Num := 1) (u0Den := 4)
    (s2_lo_num := 2071) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w11_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3883 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (3883 / 100 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 22793) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w3_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2123 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (2123 / 50 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24927) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w25_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1108 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (1108 / 25 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 13009) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w13_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4619 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (4619 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 27117) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w27_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4809 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (4809 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7057) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w7_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (50 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 29353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w29_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5193 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (5193 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 7621) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w15_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1347 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1347 / 25 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 3163) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w31_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1117 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (1117 / 20 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 32783) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w2_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((5783 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (5783 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 6789) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w33_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2991 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (2991 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 17559) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w17_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6183 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (6183 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7259) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w35_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3193 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (3193 / 50 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 18743) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w9_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6589 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (6589 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 967) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w37_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1359 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (1359 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 19943) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w19_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7001 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (7001 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8219) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w39_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7209 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (7209 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 8463) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w5_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7417 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (7417 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 21769) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w41_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7627 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (7627 / 100 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 4477) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w21_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7837 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (7837 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 23003) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w43_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8049 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (8049 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 189) (s2_lo_den := 40)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w11_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4131 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (4131 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 48497) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w45_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2119 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (2119 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 6219) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w23_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((869 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (869 / 10 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 51009) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w47_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1781 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (1781 / 20 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 2091) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w3_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((9121 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (9121 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 26771) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w49_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4669 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (4669 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 54817) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w25_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2389 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (2389 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56093) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w51_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4887 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (4887 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 3586) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w13_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9993 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (9993 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 58661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w53_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10213 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (10213 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 59951) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w27_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10433 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (10433 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 15311) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w55_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5327 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (5327 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 3127) (s2_lo_den := 500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w7_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2719 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (2719 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 63841) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w57_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11097 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (11097 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 32571) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w29_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((566 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (566 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1329) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w59_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11543 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (11543 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 33879) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w15_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5883 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5883 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 34533) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w61_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11989 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (11989 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 563) (s2_lo_den := 80)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w31_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3053 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (3053 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 71683) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w63_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2487 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (2487 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 4562) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w4_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6329 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6329 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 743) (s2_lo_den := 100)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w65_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12881 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (12881 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 9451) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w33_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3276 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (3276 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76917) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w67_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6663 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (6663 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 3129) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w17_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13549 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (13549 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 39767) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w69_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3443 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (3443 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 40421) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w35_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2799 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (2799 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 1643) (s2_lo_den := 200)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w71_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7109 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (7109 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 83459) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w9_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14441 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (14441 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 84767) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w73_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3666 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (3666 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 21519) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w37_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14887 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (14887 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10923) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w75_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1511 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (1511 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 22173) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w19_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15333 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (15333 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90001) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w77_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3111 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (3111 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 91309) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w39_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7889 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (7889 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46309) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w79_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16001 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (16001 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 46963) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w5_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((4056 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (4056 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19047) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w81_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16447 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (16447 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 96543) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w41_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1667 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (1667 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 97851) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w83_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16893 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (16893 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 2479) (s2_lo_den := 250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w21_4 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4279 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (4279 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 25117) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w85_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17339 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (17339 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 101777) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w43_8 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((8781 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (8781 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20617) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w87_16 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4446 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (4446 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 104393) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_19_r11_w11_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((18007 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (18007 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 52851) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w6_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((803 / 4 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (803 / 4 : ℚ))
    (R_lo_num := 119201) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w13_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7254 / 25 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (7254 / 25 : ℚ))
    (R_lo_num := 79517) (R_lo_den := 2500)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w7_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((4169 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (4169 / 10 : ℚ))
    (R_lo_num := 84871) (R_lo_den := 2000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w15_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((11919 / 20 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (11919 / 20 : ℚ))
    (R_lo_num := 566161) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w8_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((84811 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (84811 / 100 : ℚ))
    (R_lo_num := 755353) (R_lo_den := 10000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w17_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6011 / 5 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (6011 / 5 : ℚ))
    (R_lo_num := 503883) (R_lo_den := 5000)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

theorem directW_19_r11_w9_1 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((16983 / 10 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        totalW u * ∏ j : Fin 8, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (16983 / 10 : ℚ))
    (R_lo_num := 84033) (R_lo_den := 625)
    botGridOk_19_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_19 : List SchurWEntry := [
    ⟨19, 4, (3 / 2 : ℚ), (72349 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (25 / 16 : ℚ), (15103 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (13 / 8 : ℚ), (15741 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (27 / 16 : ℚ), (8193 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (7 / 4 : ℚ), (17039 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (29 / 16 : ℚ), (44239 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (15 / 8 : ℚ), (22951 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (31 / 16 : ℚ), (1903 / 2 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (2 : ℚ), (98523 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (33 / 16 : ℚ), (4077 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (17 / 8 : ℚ), (5267 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (35 / 16 : ℚ), (1088 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (9 / 4 : ℚ), (22453 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 4, (37 / 16 : ℚ), (4657 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (19 / 8 : ℚ), (24791 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (39 / 16 : ℚ), (26377 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (5 / 2 : ℚ), (28047 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (41 / 16 : ℚ), (14901 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (21 / 8 : ℚ), (31649 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (43 / 16 : ℚ), (8398 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (11 / 4 : ℚ), (7127 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (45 / 16 : ℚ), (18891 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (23 / 8 : ℚ), (2002 : ℚ), .directW⟩,
    ⟨19, 4, (47 / 16 : ℚ), (42411 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (3 : ℚ), (44903 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (49 / 16 : ℚ), (2376 : ℚ), .directW⟩,
    ⟨19, 4, (25 / 8 : ℚ), (5027 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (51 / 16 : ℚ), (53157 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (13 / 4 : ℚ), (14047 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (53 / 16 : ℚ), (5937 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (27 / 8 : ℚ), (6271 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (55 / 16 : ℚ), (13243 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (7 / 2 : ℚ), (69893 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (57 / 16 : ℚ), (18438 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (29 / 8 : ℚ), (77799 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (59 / 16 : ℚ), (16409 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (15 / 4 : ℚ), (86497 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (61 / 16 : ℚ), (91167 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (31 / 8 : ℚ), (96061 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (63 / 16 : ℚ), (25298 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (4 : ℚ), (10657 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (65 / 16 : ℚ), (112207 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (33 / 8 : ℚ), (23623 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (67 / 16 : ℚ), (31076 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (17 / 4 : ℚ), (13079 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (69 / 16 : ℚ), (137583 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (35 / 8 : ℚ), (72349 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (71 / 16 : ℚ), (38038 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (9 / 2 : ℚ), (39989 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (73 / 16 : ℚ), (16813 / 2 : ℚ), .directW⟩,
    ⟨19, 4, (37 / 8 : ℚ), (176687 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (75 / 16 : ℚ), (92823 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (19 / 4 : ℚ), (48756 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (77 / 16 : ℚ), (10242 : ℚ), .directW⟩,
    ⟨19, 4, (39 / 8 : ℚ), (43023 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (79 / 16 : ℚ), (56467 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (5 : ℚ), (237121 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (81 / 16 : ℚ), (49779 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (41 / 8 : ℚ), (130607 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (83 / 16 : ℚ), (137051 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (21 / 4 : ℚ), (71896 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (85 / 16 : ℚ), (150843 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (43 / 8 : ℚ), (79109 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (87 / 16 : ℚ), (165931 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (11 / 2 : ℚ), (69599 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (6 : ℚ), (506493 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (13 / 2 : ℚ), (366029 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (7 : ℚ), (262954 / 5 : ℚ), .directW⟩,
    ⟨19, 4, (15 / 2 : ℚ), (300707 / 4 : ℚ), .directW⟩,
    ⟨19, 4, (8 : ℚ), (1069849 / 10 : ℚ), .directW⟩,
    ⟨19, 4, (17 / 2 : ℚ), (3033131 / 20 : ℚ), .directW⟩,
    ⟨19, 4, (9 : ℚ), (1071186 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (7 / 4 : ℚ), (2841 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (29 / 16 : ℚ), (59009 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (15 / 8 : ℚ), (15307 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (31 / 16 : ℚ), (3173 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (2 : ℚ), (65709 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (33 / 16 : ℚ), (3399 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (17 / 8 : ℚ), (35129 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (35 / 16 : ℚ), (18141 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (9 / 4 : ℚ), (2995 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (37 / 16 : ℚ), (77209 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (19 / 8 : ℚ), (1591 / 2 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (39 / 16 : ℚ), (81911 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (5 / 2 : ℚ), (84279 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (41 / 16 : ℚ), (21666 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (21 / 8 : ℚ), (22264 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (43 / 16 : ℚ), (22866 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (11 / 4 : ℚ), (46939 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (45 / 16 : ℚ), (24077 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 5, (23 / 8 : ℚ), (20061 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (47 / 16 : ℚ), (2125 / 2 : ℚ), .directW⟩,
    ⟨19, 5, (3 : ℚ), (11249 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (49 / 16 : ℚ), (23809 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (25 / 8 : ℚ), (25187 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (51 / 16 : ℚ), (13317 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (13 / 4 : ℚ), (7038 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (53 / 16 : ℚ), (29747 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (27 / 8 : ℚ), (1571 : ℚ), .directW⟩,
    ⟨19, 5, (55 / 16 : ℚ), (33177 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (7 / 2 : ℚ), (35019 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (57 / 16 : ℚ), (36953 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (29 / 8 : ℚ), (38981 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (59 / 16 : ℚ), (10277 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (15 / 4 : ℚ), (43339 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (61 / 16 : ℚ), (22839 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (31 / 8 : ℚ), (48131 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (63 / 16 : ℚ), (25351 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (4 : ℚ), (13349 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (65 / 16 : ℚ), (56221 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (33 / 8 : ℚ), (59181 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (67 / 16 : ℚ), (31141 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (17 / 4 : ℚ), (65531 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (69 / 16 : ℚ), (13787 / 4 : ℚ), .directW⟩,
    ⟨19, 5, (35 / 8 : ℚ), (3625 : ℚ), .directW⟩,
    ⟨19, 5, (71 / 16 : ℚ), (15247 / 4 : ℚ), .directW⟩,
    ⟨19, 5, (9 / 2 : ℚ), (16029 / 4 : ℚ), .directW⟩,
    ⟨19, 5, (73 / 16 : ℚ), (4212 : ℚ), .directW⟩,
    ⟨19, 5, (37 / 8 : ℚ), (22132 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (75 / 16 : ℚ), (23254 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (19 / 4 : ℚ), (19543 / 4 : ℚ), .directW⟩,
    ⟨19, 5, (77 / 16 : ℚ), (51317 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (39 / 8 : ℚ), (53891 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (79 / 16 : ℚ), (113169 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (5 : ℚ), (29702 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (81 / 16 : ℚ), (124707 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (41 / 8 : ℚ), (130879 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (83 / 16 : ℚ), (137337 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (21 / 4 : ℚ), (36023 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (85 / 16 : ℚ), (75579 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (43 / 8 : ℚ), (39637 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (87 / 16 : ℚ), (166277 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (11 / 2 : ℚ), (8718 : ℚ), .directW⟩,
    ⟨19, 5, (6 : ℚ), (50755 / 4 : ℚ), .directW⟩,
    ⟨19, 5, (13 / 2 : ℚ), (366793 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (7 : ℚ), (263503 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (15 / 2 : ℚ), (753337 / 20 : ℚ), .directW⟩,
    ⟨19, 5, (8 : ℚ), (536041 / 10 : ℚ), .directW⟩,
    ⟨19, 5, (17 / 2 : ℚ), (379933 / 5 : ℚ), .directW⟩,
    ⟨19, 5, (9 : ℚ), (429369 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (33 / 16 : ℚ), (22669 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (17 / 8 : ℚ), (23429 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (35 / 16 : ℚ), (12099 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (9 / 4 : ℚ), (49937 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (37 / 16 : ℚ), (25747 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (19 / 8 : ℚ), (10611 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (39 / 16 : ℚ), (5463 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (5 / 2 : ℚ), (56209 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (41 / 16 : ℚ), (57799 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (21 / 8 : ℚ), (11879 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (43 / 16 : ℚ), (61001 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (11 / 4 : ℚ), (62611 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (45 / 16 : ℚ), (64231 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (23 / 8 : ℚ), (32927 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (47 / 16 : ℚ), (67489 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (3 : ℚ), (2765 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (49 / 16 : ℚ), (70771 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (25 / 8 : ℚ), (36209 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (51 / 16 : ℚ), (37037 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (13 / 4 : ℚ), (75733 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (53 / 16 : ℚ), (77399 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (27 / 8 : ℚ), (19767 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 6, (55 / 16 : ℚ), (16623 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (7 / 2 : ℚ), (21933 / 25 : ℚ), .directW⟩,
    ⟨19, 6, (57 / 16 : ℚ), (23144 / 25 : ℚ), .directW⟩,
    ⟨19, 6, (29 / 8 : ℚ), (24414 / 25 : ℚ), .directW⟩,
    ⟨19, 6, (59 / 16 : ℚ), (20597 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (15 / 4 : ℚ), (10857 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (61 / 16 : ℚ), (22887 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (31 / 8 : ℚ), (4823 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (63 / 16 : ℚ), (25403 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (4 : ℚ), (13377 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (65 / 16 : ℚ), (28169 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (33 / 8 : ℚ), (7413 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (67 / 16 : ℚ), (15603 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (17 / 4 : ℚ), (16417 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (69 / 16 : ℚ), (34539 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (35 / 8 : ℚ), (7265 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (71 / 16 : ℚ), (38197 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (9 / 2 : ℚ), (10039 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (73 / 16 : ℚ), (10552 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (37 / 8 : ℚ), (11089 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (75 / 16 : ℚ), (9321 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (19 / 4 : ℚ), (48959 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (77 / 16 : ℚ), (12856 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (39 / 8 : ℚ), (54003 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (79 / 16 : ℚ), (56703 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (5 : ℚ), (14882 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (81 / 16 : ℚ), (15621 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (41 / 8 : ℚ), (16394 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (83 / 16 : ℚ), (68811 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (21 / 4 : ℚ), (18049 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (85 / 16 : ℚ), (18934 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (43 / 8 : ℚ), (79439 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (87 / 16 : ℚ), (20828 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (11 / 2 : ℚ), (43681 / 10 : ℚ), .directW⟩,
    ⟨19, 6, (6 : ℚ), (31788 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (13 / 2 : ℚ), (183779 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (7 : ℚ), (264053 / 20 : ℚ), .directW⟩,
    ⟨19, 6, (15 / 2 : ℚ), (75491 / 4 : ℚ), .directW⟩,
    ⟨19, 6, (8 : ℚ), (26858 : ℚ), .directW⟩,
    ⟨19, 6, (17 / 2 : ℚ), (190363 / 5 : ℚ), .directW⟩,
    ⟨19, 6, (9 : ℚ), (1075663 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (19 / 8 : ℚ), (8846 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (39 / 16 : ℚ), (7287 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (5 / 2 : ℚ), (9372 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (41 / 16 : ℚ), (38549 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (21 / 8 : ℚ), (39613 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (43 / 16 : ℚ), (10171 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (11 / 4 : ℚ), (20879 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (45 / 16 : ℚ), (42839 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (23 / 8 : ℚ), (43921 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (47 / 16 : ℚ), (45011 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (3 : ℚ), (23051 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (49 / 16 : ℚ), (472 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (25 / 8 : ℚ), (24149 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (51 / 16 : ℚ), (49403 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (13 / 4 : ℚ), (5051 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (53 / 16 : ℚ), (2581 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (27 / 8 : ℚ), (26367 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (55 / 16 : ℚ), (1077 / 2 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (7 / 2 : ℚ), (5497 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (57 / 16 : ℚ), (5609 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (29 / 8 : ℚ), (14304 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (59 / 16 : ℚ), (58343 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (15 / 4 : ℚ), (59469 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (61 / 16 : ℚ), (15149 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (31 / 8 : ℚ), (30861 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 7, (63 / 16 : ℚ), (31821 / 50 : ℚ), .directW⟩,
    ⟨19, 7, (4 : ℚ), (16756 / 25 : ℚ), .directW⟩,
    ⟨19, 7, (65 / 16 : ℚ), (7057 / 10 : ℚ), .directW⟩,
    ⟨19, 7, (33 / 8 : ℚ), (14857 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (67 / 16 : ℚ), (39089 / 50 : ℚ), .directW⟩,
    ⟨19, 7, (17 / 4 : ℚ), (82257 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (69 / 16 : ℚ), (86529 / 100 : ℚ), .directW⟩,
    ⟨19, 7, (35 / 8 : ℚ), (22751 / 25 : ℚ), .directW⟩,
    ⟨19, 7, (71 / 16 : ℚ), (23923 / 25 : ℚ), .directW⟩,
    ⟨19, 7, (9 / 2 : ℚ), (1006 : ℚ), .directW⟩,
    ⟨19, 7, (73 / 16 : ℚ), (5287 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (37 / 8 : ℚ), (5556 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (75 / 16 : ℚ), (23351 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (19 / 4 : ℚ), (24531 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (77 / 16 : ℚ), (5153 / 4 : ℚ), .directW⟩,
    ⟨19, 7, (39 / 8 : ℚ), (13529 / 10 : ℚ), .directW⟩,
    ⟨19, 7, (79 / 16 : ℚ), (2841 / 2 : ℚ), .directW⟩,
    ⟨19, 7, (5 : ℚ), (14913 / 10 : ℚ), .directW⟩,
    ⟨19, 7, (81 / 16 : ℚ), (31307 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (41 / 8 : ℚ), (8214 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (83 / 16 : ℚ), (34477 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (21 / 4 : ℚ), (36173 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (85 / 16 : ℚ), (37947 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (43 / 8 : ℚ), (19901 / 10 : ℚ), .directW⟩,
    ⟨19, 7, (87 / 16 : ℚ), (41743 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (11 / 2 : ℚ), (10943 / 5 : ℚ), .directW⟩,
    ⟨19, 7, (6 : ℚ), (63709 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (13 / 2 : ℚ), (92081 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (7 : ℚ), (66151 / 10 : ℚ), .directW⟩,
    ⟨19, 7, (15 / 2 : ℚ), (189121 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (8 : ℚ), (269141 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (17 / 2 : ℚ), (381521 / 20 : ℚ), .directW⟩,
    ⟨19, 7, (9 : ℚ), (269477 / 10 : ℚ), .directW⟩,
    ⟨19, 8, (45 / 16 : ℚ), (28571 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (23 / 8 : ℚ), (29293 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (47 / 16 : ℚ), (1501 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (3 : ℚ), (30747 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (49 / 16 : ℚ), (31479 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (25 / 8 : ℚ), (8053 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (51 / 16 : ℚ), (32949 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (13 / 4 : ℚ), (33687 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (53 / 16 : ℚ), (8607 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (27 / 8 : ℚ), (3517 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (55 / 16 : ℚ), (17957 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (7 / 2 : ℚ), (18331 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (57 / 16 : ℚ), (37409 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (29 / 8 : ℚ), (1908 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (59 / 16 : ℚ), (38911 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (15 / 4 : ℚ), (19831 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (61 / 16 : ℚ), (20207 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (31 / 8 : ℚ), (8233 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (63 / 16 : ℚ), (41917 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (4 : ℚ), (10667 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (65 / 16 : ℚ), (43419 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (33 / 8 : ℚ), (44171 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (67 / 16 : ℚ), (22461 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (17 / 4 : ℚ), (22837 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (69 / 16 : ℚ), (1857 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (35 / 8 : ℚ), (11794 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 8, (71 / 16 : ℚ), (9589 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (9 / 2 : ℚ), (10081 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (73 / 16 : ℚ), (2649 / 5 : ℚ), .directW⟩,
    ⟨19, 8, (37 / 8 : ℚ), (55677 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (75 / 16 : ℚ), (585 : ℚ), .directW⟩,
    ⟨19, 8, (19 / 4 : ℚ), (12291 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (77 / 16 : ℚ), (64549 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (39 / 8 : ℚ), (33893 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (79 / 16 : ℚ), (2847 / 4 : ℚ), .directW⟩,
    ⟨19, 8, (5 : ℚ), (74721 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (81 / 16 : ℚ), (78431 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (41 / 8 : ℚ), (82313 / 100 : ℚ), .directW⟩,
    ⟨19, 8, (83 / 16 : ℚ), (43187 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (21 / 4 : ℚ), (45311 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (85 / 16 : ℚ), (47533 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (43 / 8 : ℚ), (49857 / 50 : ℚ), .directW⟩,
    ⟨19, 8, (87 / 16 : ℚ), (4183 / 4 : ℚ), .directW⟩,
    ⟨19, 8, (11 / 2 : ℚ), (21931 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (6 : ℚ), (31921 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (13 / 2 : ℚ), (11534 / 5 : ℚ), .directW⟩,
    ⟨19, 8, (7 : ℚ), (66289 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (15 / 2 : ℚ), (47379 / 10 : ℚ), .directW⟩,
    ⟨19, 8, (8 : ℚ), (134851 / 20 : ℚ), .directW⟩,
    ⟨19, 8, (17 / 2 : ℚ), (95579 / 10 : ℚ), .directW⟩,
    ⟨19, 8, (9 : ℚ), (13502 : ℚ), .directW⟩,
    ⟨19, 9, (13 / 4 : ℚ), (22467 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (53 / 16 : ℚ), (22961 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (27 / 8 : ℚ), (5864 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (55 / 16 : ℚ), (23953 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (7 / 2 : ℚ), (24451 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (57 / 16 : ℚ), (24949 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (29 / 8 : ℚ), (509 / 2 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (59 / 16 : ℚ), (25951 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (15 / 4 : ℚ), (6613 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (61 / 16 : ℚ), (13477 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (31 / 8 : ℚ), (5491 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (63 / 16 : ℚ), (6989 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (4 : ℚ), (28457 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (65 / 16 : ℚ), (14479 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (33 / 8 : ℚ), (29459 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (67 / 16 : ℚ), (1498 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (17 / 4 : ℚ), (30461 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (69 / 16 : ℚ), (15481 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (35 / 8 : ℚ), (31463 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (71 / 16 : ℚ), (6393 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (9 / 2 : ℚ), (16233 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (73 / 16 : ℚ), (32967 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (37 / 8 : ℚ), (8367 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (75 / 16 : ℚ), (33969 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (19 / 4 : ℚ), (3447 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (77 / 16 : ℚ), (34971 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (39 / 8 : ℚ), (35473 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (79 / 16 : ℚ), (17987 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 9, (5 : ℚ), (18719 / 50 : ℚ), .directW⟩,
    ⟨19, 9, (81 / 16 : ℚ), (39297 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (41 / 8 : ℚ), (20621 / 50 : ℚ), .directW⟩,
    ⟨19, 9, (83 / 16 : ℚ), (43277 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (21 / 4 : ℚ), (22703 / 50 : ℚ), .directW⟩,
    ⟨19, 9, (85 / 16 : ℚ), (11908 / 25 : ℚ), .directW⟩,
    ⟨19, 9, (43 / 8 : ℚ), (49961 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (87 / 16 : ℚ), (52397 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (11 / 2 : ℚ), (13736 / 25 : ℚ), .directW⟩,
    ⟨19, 9, (6 : ℚ), (79969 / 100 : ℚ), .directW⟩,
    ⟨19, 9, (13 / 2 : ℚ), (5779 / 5 : ℚ), .directW⟩,
    ⟨19, 9, (7 : ℚ), (33213 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (15 / 2 : ℚ), (23739 / 10 : ℚ), .directW⟩,
    ⟨19, 9, (8 : ℚ), (33783 / 10 : ℚ), .directW⟩,
    ⟨19, 9, (17 / 2 : ℚ), (95779 / 20 : ℚ), .directW⟩,
    ⟨19, 9, (9 : ℚ), (135301 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (5 / 8 : ℚ), (732 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (3 / 4 : ℚ), (3349 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (7 / 8 : ℚ), (3801 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (1 : ℚ), (4277 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (9 / 8 : ℚ), (191 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (5 / 4 : ℚ), (529 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (11 / 8 : ℚ), (2911 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (3 / 2 : ℚ), (6367 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (25 / 16 : ℚ), (3323 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (13 / 8 : ℚ), (3463 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (27 / 16 : ℚ), (721 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (7 / 4 : ℚ), (3749 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (29 / 16 : ℚ), (3893 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (15 / 8 : ℚ), (8079 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (31 / 16 : ℚ), (4187 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (2 : ℚ), (8671 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (33 / 16 : ℚ), (897 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (17 / 8 : ℚ), (9271 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (35 / 16 : ℚ), (383 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (9 / 4 : ℚ), (494 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (37 / 16 : ℚ), (2547 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (19 / 8 : ℚ), (10497 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (39 / 16 : ℚ), (10809 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (5 / 2 : ℚ), (11121 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (41 / 16 : ℚ), (2859 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (21 / 8 : ℚ), (11751 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (43 / 16 : ℚ), (12069 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (11 / 4 : ℚ), (3097 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (45 / 16 : ℚ), (3177 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (23 / 8 : ℚ), (13029 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (47 / 16 : ℚ), (13353 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (3 : ℚ), (3419 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (49 / 16 : ℚ), (7001 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (25 / 8 : ℚ), (3582 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (51 / 16 : ℚ), (3664 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (13 / 4 : ℚ), (3746 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (53 / 16 : ℚ), (7657 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (27 / 8 : ℚ), (3911 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (55 / 16 : ℚ), (639 / 4 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (7 / 2 : ℚ), (16307 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (57 / 16 : ℚ), (832 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (29 / 8 : ℚ), (8487 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (59 / 16 : ℚ), (4327 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (15 / 4 : ℚ), (8821 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (61 / 16 : ℚ), (4494 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (31 / 8 : ℚ), (1831 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (63 / 16 : ℚ), (3729 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (4 : ℚ), (18979 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (65 / 16 : ℚ), (19313 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (33 / 8 : ℚ), (19647 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (67 / 16 : ℚ), (9991 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (17 / 4 : ℚ), (5079 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (69 / 16 : ℚ), (413 / 2 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (35 / 8 : ℚ), (5246 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (71 / 16 : ℚ), (21319 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (9 / 2 : ℚ), (21653 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (73 / 16 : ℚ), (21987 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (37 / 8 : ℚ), (22321 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (75 / 16 : ℚ), (4531 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (19 / 4 : ℚ), (2299 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (77 / 16 : ℚ), (5831 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (39 / 8 : ℚ), (11829 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (79 / 16 : ℚ), (5998 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (5 : ℚ), (24327 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (81 / 16 : ℚ), (24661 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (41 / 8 : ℚ), (4999 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (83 / 16 : ℚ), (25329 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (21 / 4 : ℚ), (25663 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (85 / 16 : ℚ), (12999 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (43 / 8 : ℚ), (6583 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (87 / 16 : ℚ), (13333 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 10, (11 / 2 : ℚ), (27529 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (6 : ℚ), (10017 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (13 / 2 : ℚ), (14478 / 25 : ℚ), .directW⟩,
    ⟨19, 10, (7 : ℚ), (83207 / 100 : ℚ), .directW⟩,
    ⟨19, 10, (15 / 2 : ℚ), (5947 / 5 : ℚ), .directW⟩,
    ⟨19, 10, (8 : ℚ), (33853 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (17 / 2 : ℚ), (47989 / 20 : ℚ), .directW⟩,
    ⟨19, 10, (9 : ℚ), (16948 / 5 : ℚ), .directW⟩,
    ⟨19, 11, (5 / 8 : ℚ), (1953 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (3 / 4 : ℚ), (2233 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (7 / 8 : ℚ), (507 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (1 : ℚ), (713 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (9 / 8 : ℚ), (796 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (5 / 4 : ℚ), (882 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (11 / 8 : ℚ), (3883 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (3 / 2 : ℚ), (2123 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (25 / 16 : ℚ), (1108 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (13 / 8 : ℚ), (4619 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (27 / 16 : ℚ), (4809 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (7 / 4 : ℚ), (50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (29 / 16 : ℚ), (5193 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (15 / 8 : ℚ), (1347 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (31 / 16 : ℚ), (1117 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (2 : ℚ), (5783 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (33 / 16 : ℚ), (2991 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (17 / 8 : ℚ), (6183 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (35 / 16 : ℚ), (3193 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (9 / 4 : ℚ), (6589 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (37 / 16 : ℚ), (1359 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (19 / 8 : ℚ), (7001 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (39 / 16 : ℚ), (7209 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (5 / 2 : ℚ), (7417 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (41 / 16 : ℚ), (7627 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (21 / 8 : ℚ), (7837 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (43 / 16 : ℚ), (8049 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (11 / 4 : ℚ), (4131 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (45 / 16 : ℚ), (2119 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (23 / 8 : ℚ), (869 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (47 / 16 : ℚ), (1781 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (3 : ℚ), (9121 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (49 / 16 : ℚ), (4669 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (25 / 8 : ℚ), (2389 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (51 / 16 : ℚ), (4887 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (13 / 4 : ℚ), (9993 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (53 / 16 : ℚ), (10213 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (27 / 8 : ℚ), (10433 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (55 / 16 : ℚ), (5327 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (7 / 2 : ℚ), (2719 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (57 / 16 : ℚ), (11097 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (29 / 8 : ℚ), (566 / 5 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (59 / 16 : ℚ), (11543 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (15 / 4 : ℚ), (5883 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (61 / 16 : ℚ), (11989 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (31 / 8 : ℚ), (3053 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (63 / 16 : ℚ), (2487 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (4 : ℚ), (6329 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (65 / 16 : ℚ), (12881 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (33 / 8 : ℚ), (3276 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (67 / 16 : ℚ), (6663 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (17 / 4 : ℚ), (13549 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (69 / 16 : ℚ), (3443 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (35 / 8 : ℚ), (2799 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (71 / 16 : ℚ), (7109 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (9 / 2 : ℚ), (14441 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (73 / 16 : ℚ), (3666 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (37 / 8 : ℚ), (14887 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (75 / 16 : ℚ), (1511 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (19 / 4 : ℚ), (15333 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (77 / 16 : ℚ), (3111 / 20 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (39 / 8 : ℚ), (7889 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (79 / 16 : ℚ), (16001 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (5 : ℚ), (4056 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (81 / 16 : ℚ), (16447 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (41 / 8 : ℚ), (1667 / 10 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (83 / 16 : ℚ), (16893 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (21 / 4 : ℚ), (4279 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (85 / 16 : ℚ), (17339 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (43 / 8 : ℚ), (8781 / 50 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (87 / 16 : ℚ), (4446 / 25 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (11 / 2 : ℚ), (18007 / 100 : ℚ), .schurWJensen⟩,
    ⟨19, 11, (6 : ℚ), (803 / 4 : ℚ), .directW⟩,
    ⟨19, 11, (13 / 2 : ℚ), (7254 / 25 : ℚ), .directW⟩,
    ⟨19, 11, (7 : ℚ), (4169 / 10 : ℚ), .directW⟩,
    ⟨19, 11, (15 / 2 : ℚ), (11919 / 20 : ℚ), .directW⟩,
    ⟨19, 11, (8 : ℚ), (84811 / 100 : ℚ), .directW⟩,
    ⟨19, 11, (17 / 2 : ℚ), (6011 / 5 : ℚ), .directW⟩,
    ⟨19, 11, (9 : ℚ), (16983 / 10 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCerts
