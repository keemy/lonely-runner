module

public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsBase

@[expose] public section

/-!
# Kernel-Verified W-Parameterized Schur-Shape Certificates (n = 20..20)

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

def botGrid_20_c1 : List GridPt := [
    ⟨41, 2048, 1, 2, 1, 1⟩,
    ⟨121, 4096, 1, 2, 1, 1⟩,
    ⟨145, 4096, 1, 2, 1, 1⟩,
    ⟨161, 4096, 1, 2, 1, 1⟩,
    ⟨173, 4096, 1, 2, 1, 1⟩,
    ⟨91, 2048, 1, 2, 1, 1⟩,
    ⟨189, 4096, 1, 2, 1, 1⟩,
    ⟨195, 4096, 1, 2, 1, 1⟩,
    ⟨199, 4096, 1, 2, 1, 1⟩,
    ⟨51, 1024, 1, 2, 1, 1⟩,
    ⟨207, 4096, 1, 2, 1, 1⟩,
    ⟨211, 4096, 1, 2, 1, 1⟩,
    ⟨213, 4096, 1, 2, 1, 1⟩,
    ⟨27, 512, 1, 2, 1, 1⟩,
    ⟨109, 2048, 1, 2, 1, 1⟩,
    ⟨221, 4096, 1, 2, 1, 1⟩,
    ⟨223, 4096, 1, 2, 1, 1⟩,
    ⟨225, 4096, 1, 2, 1, 1⟩,
    ⟨113, 2048, 1, 2, 1, 1⟩,
    ⟨57, 1024, 1, 2, 1, 1⟩,
    ⟨115, 2048, 1, 2, 1, 1⟩,
    ⟨231, 4096, 1, 2, 1, 1⟩,
    ⟨233, 4096, 1, 2, 1, 1⟩,
    ⟨117, 2048, 1, 2, 1, 1⟩,
    ⟨59, 1024, 1, 2, 1, 1⟩,
    ⟨237, 4096, 1, 2, 1, 1⟩,
    ⟨119, 2048, 1, 2, 1, 1⟩,
    ⟨15, 256, 1, 2, 1, 1⟩,
    ⟨241, 4096, 1, 2, 1, 1⟩,
    ⟨121, 2048, 1, 2, 1, 1⟩,
    ⟨61, 1024, 1, 2, 1, 1⟩,
    ⟨245, 4096, 1, 2, 1, 1⟩,
    ⟨123, 2048, 1, 2, 1, 1⟩,
    ⟨31, 512, 1, 2, 1, 1⟩,
    ⟨249, 4096, 1, 2, 1, 1⟩,
    ⟨251, 4096, 1, 2, 1, 1⟩,
    ⟨63, 1024, 1, 2, 1, 1⟩,
    ⟨127, 2048, 1, 2, 1, 1⟩,
    ⟨255, 4096, 1, 2, 1, 1⟩,
    ⟨257, 4096, 1, 2, 1, 1⟩,
    ⟨259, 4096, 1, 2, 1, 1⟩,
    ⟨261, 4096, 1, 2, 1, 1⟩,
    ⟨263, 4096, 1, 2, 1, 1⟩,
    ⟨265, 4096, 1, 2, 1, 1⟩,
    ⟨267, 4096, 1, 2, 1, 1⟩,
    ⟨135, 2048, 1, 2, 1, 1⟩,
    ⟨17, 256, 1, 2, 1, 1⟩,
    ⟨275, 4096, 1, 2, 1, 1⟩,
    ⟨279, 4096, 1, 2, 1, 1⟩,
    ⟨283, 4096, 1, 2, 1, 1⟩,
    ⟨287, 4096, 1, 2, 1, 1⟩,
    ⟨73, 1024, 1, 2, 1, 1⟩,
    ⟨149, 2048, 1, 2, 1, 1⟩,
    ⟨153, 2048, 1, 2, 1, 1⟩,
    ⟨157, 2048, 1, 2, 1, 1⟩,
    ⟨163, 2048, 1, 2, 1, 1⟩,
    ⟨85, 1024, 1, 2, 1, 1⟩,
    ⟨45, 512, 1, 2, 1, 1⟩,
    ⟨389, 4096, 1, 2, 1, 1⟩,
    ⟨433, 4096, 1, 2, 1, 1⟩,
    ⟨255, 2048, 1, 2, 1, 1⟩,
    ⟨335, 2048, 1, 2, 1, 1⟩,
    ⟨569, 2048, 1, 2, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩
  ]

theorem botGridOk_20_c1 : checkBotGridOk 20 1 1 73889 50000 botGrid_20_c1 = true := by
  decide +kernel

def botGrid_20_copt : List GridPt := [
    ⟨21, 1024, 1, 2000, 3126, 3125⟩,
    ⟨31, 1024, 1, 1000, 50031, 50000⟩,
    ⟨149, 4096, 1, 800, 25019, 25000⟩,
    ⟨83, 2048, 7, 4000, 50053, 50000⟩,
    ⟨89, 2048, 7, 4000, 50053, 50000⟩,
    ⟨47, 1024, 1, 500, 50061, 50000⟩,
    ⟨195, 4096, 9, 4000, 50069, 50000⟩,
    ⟨101, 2048, 9, 4000, 50069, 50000⟩,
    ⟨207, 4096, 1, 400, 12519, 12500⟩,
    ⟨53, 1024, 1, 400, 12519, 12500⟩,
    ⟨27, 512, 11, 4000, 12521, 12500⟩,
    ⟨55, 1024, 11, 4000, 12521, 12500⟩,
    ⟨223, 4096, 11, 4000, 12521, 12500⟩,
    ⟨113, 2048, 11, 4000, 12521, 12500⟩,
    ⟨57, 1024, 3, 1000, 50091, 50000⟩,
    ⟨231, 4096, 3, 1000, 50091, 50000⟩,
    ⟨233, 4096, 3, 1000, 50091, 50000⟩,
    ⟨59, 1024, 3, 1000, 50091, 50000⟩,
    ⟨119, 2048, 13, 4000, 50099, 50000⟩,
    ⟨15, 256, 13, 4000, 50099, 50000⟩,
    ⟨121, 2048, 13, 4000, 50099, 50000⟩,
    ⟨243, 4096, 13, 4000, 50099, 50000⟩,
    ⟨245, 4096, 13, 4000, 50099, 50000⟩,
    ⟨247, 4096, 7, 2000, 25053, 25000⟩,
    ⟨249, 4096, 7, 2000, 25053, 25000⟩,
    ⟨125, 2048, 7, 2000, 25053, 25000⟩,
    ⟨63, 1024, 7, 2000, 25053, 25000⟩,
    ⟨127, 2048, 7, 2000, 25053, 25000⟩,
    ⟨255, 4096, 7, 2000, 25053, 25000⟩,
    ⟨257, 4096, 3, 800, 25057, 25000⟩,
    ⟨259, 4096, 3, 800, 25057, 25000⟩,
    ⟨261, 4096, 3, 800, 25057, 25000⟩,
    ⟨131, 2048, 3, 800, 25057, 25000⟩,
    ⟨33, 512, 3, 800, 25057, 25000⟩,
    ⟨133, 2048, 3, 800, 25057, 25000⟩,
    ⟨67, 1024, 1, 250, 25061, 25000⟩,
    ⟨135, 2048, 1, 250, 25061, 25000⟩,
    ⟨17, 256, 1, 250, 25061, 25000⟩,
    ⟨275, 4096, 1, 250, 25061, 25000⟩,
    ⟨277, 4096, 17, 4000, 50129, 50000⟩,
    ⟨35, 512, 17, 4000, 50129, 50000⟩,
    ⟨283, 4096, 17, 4000, 50129, 50000⟩,
    ⟨143, 2048, 9, 2000, 50137, 50000⟩,
    ⟨289, 4096, 9, 2000, 50137, 50000⟩,
    ⟨293, 4096, 9, 2000, 50137, 50000⟩,
    ⟨297, 4096, 19, 4000, 3134, 3125⟩,
    ⟨151, 2048, 1, 200, 6269, 6250⟩,
    ⟨307, 4096, 1, 200, 6269, 6250⟩,
    ⟨313, 4096, 21, 4000, 50159, 50000⟩,
    ⟨321, 4096, 11, 2000, 50167, 50000⟩,
    ⟨165, 2048, 23, 4000, 2007, 2000⟩,
    ⟨85, 1024, 3, 500, 25091, 25000⟩,
    ⟨177, 2048, 13, 2000, 50197, 50000⟩,
    ⟨93, 1024, 29, 4000, 2511, 2500⟩,
    ⟨99, 1024, 1, 125, 50243, 50000⟩,
    ⟨215, 2048, 37, 4000, 50281, 50000⟩,
    ⟨481, 4096, 23, 2000, 50349, 50000⟩,
    ⟨141, 1024, 61, 4000, 50463, 50000⟩,
    ⟨179, 1024, 93, 4000, 12677, 12500⟩,
    ⟨257, 1024, 11, 250, 12837, 12500⟩,
    ⟨1701, 4096, 417, 4000, 13313, 12500⟩,
    ⟨2849, 4096, 203, 800, 58287, 50000⟩,
    ⟨3823, 4096, 1747, 4000, 65103, 50000⟩,
    ⟨1, 1, 1, 2, 67639, 50000⟩
  ]

theorem botGridOk_20_copt : checkBotGridOk 20 183 100 73729 50000 botGrid_20_copt = true := by
  decide +kernel

def botGrid_20_c115 : List GridPt := [
    ⟨83, 4096, 1, 2000, 12501, 12500⟩,
    ⟨61, 2048, 1, 1000, 50007, 50000⟩,
    ⟨73, 2048, 1, 800, 50009, 50000⟩,
    ⟨81, 2048, 3, 2000, 50011, 50000⟩,
    ⟨87, 2048, 7, 4000, 50013, 50000⟩,
    ⟨183, 4096, 1, 500, 25007, 25000⟩,
    ⟨95, 2048, 1, 500, 25007, 25000⟩,
    ⟨49, 1024, 9, 4000, 3126, 3125⟩,
    ⟨201, 4096, 9, 4000, 3126, 3125⟩,
    ⟨205, 4096, 1, 400, 25009, 25000⟩,
    ⟨209, 4096, 1, 400, 25009, 25000⟩,
    ⟨53, 1024, 1, 400, 25009, 25000⟩,
    ⟨215, 4096, 1, 400, 25009, 25000⟩,
    ⟨109, 2048, 11, 4000, 2501, 2500⟩,
    ⟨221, 4096, 11, 4000, 2501, 2500⟩,
    ⟨223, 4096, 11, 4000, 2501, 2500⟩,
    ⟨225, 4096, 11, 4000, 2501, 2500⟩,
    ⟨227, 4096, 3, 1000, 50021, 50000⟩,
    ⟨229, 4096, 3, 1000, 50021, 50000⟩,
    ⟨115, 2048, 3, 1000, 50021, 50000⟩,
    ⟨29, 512, 3, 1000, 50021, 50000⟩,
    ⟨117, 2048, 3, 1000, 50021, 50000⟩,
    ⟨235, 4096, 3, 1000, 50021, 50000⟩,
    ⟨237, 4096, 13, 4000, 50023, 50000⟩,
    ⟨119, 2048, 13, 4000, 50023, 50000⟩,
    ⟨15, 256, 13, 4000, 50023, 50000⟩,
    ⟨241, 4096, 13, 4000, 50023, 50000⟩,
    ⟨121, 2048, 13, 4000, 50023, 50000⟩,
    ⟨61, 1024, 13, 4000, 50023, 50000⟩,
    ⟨245, 4096, 13, 4000, 50023, 50000⟩,
    ⟨247, 4096, 7, 2000, 2001, 2000⟩,
    ⟨31, 512, 7, 2000, 2001, 2000⟩,
    ⟨249, 4096, 7, 2000, 2001, 2000⟩,
    ⟨251, 4096, 7, 2000, 2001, 2000⟩,
    ⟨63, 1024, 7, 2000, 2001, 2000⟩,
    ⟨127, 2048, 7, 2000, 2001, 2000⟩,
    ⟨255, 4096, 7, 2000, 2001, 2000⟩,
    ⟨257, 4096, 3, 800, 50027, 50000⟩,
    ⟨259, 4096, 3, 800, 50027, 50000⟩,
    ⟨261, 4096, 3, 800, 50027, 50000⟩,
    ⟨131, 2048, 3, 800, 50027, 50000⟩,
    ⟨33, 512, 3, 800, 50027, 50000⟩,
    ⟨267, 4096, 1, 250, 12507, 12500⟩,
    ⟨269, 4096, 1, 250, 12507, 12500⟩,
    ⟨271, 4096, 1, 250, 12507, 12500⟩,
    ⟨137, 2048, 1, 250, 12507, 12500⟩,
    ⟨277, 4096, 17, 4000, 5003, 5000⟩,
    ⟨35, 512, 17, 4000, 5003, 5000⟩,
    ⟨71, 1024, 17, 4000, 5003, 5000⟩,
    ⟨9, 128, 9, 2000, 3127, 3125⟩,
    ⟨293, 4096, 9, 2000, 3127, 3125⟩,
    ⟨299, 4096, 19, 4000, 25017, 25000⟩,
    ⟨153, 2048, 1, 200, 10007, 10000⟩,
    ⟨157, 2048, 21, 4000, 50037, 50000⟩,
    ⟨81, 1024, 11, 2000, 50039, 50000⟩,
    ⟨337, 4096, 3, 500, 25021, 25000⟩,
    ⟨177, 2048, 13, 2000, 25023, 25000⟩,
    ⟨377, 4096, 29, 4000, 50051, 50000⟩,
    ⟨103, 1024, 17, 2000, 2503, 2500⟩,
    ⟨467, 4096, 43, 4000, 12519, 12500⟩,
    ⟨567, 4096, 61, 4000, 50107, 50000⟩,
    ⟨787, 4096, 11, 400, 50193, 50000⟩,
    ⟨91, 256, 319, 4000, 50561, 50000⟩,
    ⟨1, 1, 1, 2, 2681, 2500⟩
  ]

theorem botGridOk_20_c115 : checkBotGridOk 20 23 20 14767 10000 botGrid_20_c115 = true := by
  decide +kernel

def botGrid_20_c125 : List GridPt := [
    ⟨83, 4096, 1, 2000, 25003, 25000⟩,
    ⟨61, 2048, 1, 1000, 12503, 12500⟩,
    ⟨73, 2048, 1, 800, 25007, 25000⟩,
    ⟨163, 4096, 3, 2000, 50017, 50000⟩,
    ⟨87, 2048, 7, 4000, 2501, 2500⟩,
    ⟨23, 512, 1, 500, 50023, 50000⟩,
    ⟨191, 4096, 1, 500, 50023, 50000⟩,
    ⟨197, 4096, 9, 4000, 25013, 25000⟩,
    ⟨101, 2048, 9, 4000, 25013, 25000⟩,
    ⟨103, 2048, 1, 400, 12507, 12500⟩,
    ⟨105, 2048, 1, 400, 12507, 12500⟩,
    ⟨107, 2048, 1, 400, 12507, 12500⟩,
    ⟨217, 4096, 11, 4000, 50031, 50000⟩,
    ⟨219, 4096, 11, 4000, 50031, 50000⟩,
    ⟨111, 2048, 11, 4000, 50031, 50000⟩,
    ⟨7, 128, 11, 4000, 50031, 50000⟩,
    ⟨113, 2048, 11, 4000, 50031, 50000⟩,
    ⟨57, 1024, 3, 1000, 25017, 25000⟩,
    ⟨115, 2048, 3, 1000, 25017, 25000⟩,
    ⟨29, 512, 3, 1000, 25017, 25000⟩,
    ⟨117, 2048, 3, 1000, 25017, 25000⟩,
    ⟨235, 4096, 3, 1000, 25017, 25000⟩,
    ⟨237, 4096, 13, 4000, 50037, 50000⟩,
    ⟨119, 2048, 13, 4000, 50037, 50000⟩,
    ⟨15, 256, 13, 4000, 50037, 50000⟩,
    ⟨241, 4096, 13, 4000, 50037, 50000⟩,
    ⟨243, 4096, 13, 4000, 50037, 50000⟩,
    ⟨61, 1024, 13, 4000, 50037, 50000⟩,
    ⟨123, 2048, 13, 4000, 50037, 50000⟩,
    ⟨247, 4096, 7, 2000, 1251, 1250⟩,
    ⟨31, 512, 7, 2000, 1251, 1250⟩,
    ⟨125, 2048, 7, 2000, 1251, 1250⟩,
    ⟨251, 4096, 7, 2000, 1251, 1250⟩,
    ⟨253, 4096, 7, 2000, 1251, 1250⟩,
    ⟨127, 2048, 7, 2000, 1251, 1250⟩,
    ⟨1, 16, 7, 2000, 1251, 1250⟩,
    ⟨129, 2048, 3, 800, 25021, 25000⟩,
    ⟨259, 4096, 3, 800, 25021, 25000⟩,
    ⟨261, 4096, 3, 800, 25021, 25000⟩,
    ⟨263, 4096, 3, 800, 25021, 25000⟩,
    ⟨265, 4096, 3, 800, 25021, 25000⟩,
    ⟨267, 4096, 1, 250, 10009, 10000⟩,
    ⟨269, 4096, 1, 250, 10009, 10000⟩,
    ⟨17, 256, 1, 250, 10009, 10000⟩,
    ⟨137, 2048, 1, 250, 10009, 10000⟩,
    ⟨277, 4096, 17, 4000, 3128, 3125⟩,
    ⟨35, 512, 17, 4000, 3128, 3125⟩,
    ⟨71, 1024, 17, 4000, 3128, 3125⟩,
    ⟨9, 128, 9, 2000, 50051, 50000⟩,
    ⟨73, 1024, 9, 2000, 50051, 50000⟩,
    ⟨297, 4096, 19, 4000, 25027, 25000⟩,
    ⟨303, 4096, 1, 200, 6257, 6250⟩,
    ⟨155, 2048, 1, 200, 6257, 6250⟩,
    ⟨319, 4096, 11, 2000, 25031, 25000⟩,
    ⟨165, 2048, 23, 4000, 10013, 10000⟩,
    ⟨43, 512, 1, 160, 5007, 5000⟩,
    ⟨363, 4096, 27, 4000, 12519, 12500⟩,
    ⟨389, 4096, 31, 4000, 50087, 50000⟩,
    ⟨107, 1024, 37, 4000, 6263, 6250⟩,
    ⟨123, 1024, 3, 250, 10027, 10000⟩,
    ⟨305, 2048, 7, 400, 12549, 12500⟩,
    ⟨219, 1024, 133, 4000, 50373, 50000⟩,
    ⟨839, 2048, 407, 4000, 51149, 50000⟩,
    ⟨1, 1, 1, 2, 27951, 25000⟩
  ]

theorem botGridOk_20_c125 : checkBotGridOk 20 5 4 73827 50000 botGrid_20_c125 = true := by
  decide +kernel

def botGrid_20_c138 : List GridPt := [
    ⟨83, 4096, 1, 2000, 50009, 50000⟩,
    ⟨123, 4096, 1, 1000, 50017, 50000⟩,
    ⟨147, 4096, 1, 800, 50021, 50000⟩,
    ⟨163, 4096, 3, 2000, 2001, 2000⟩,
    ⟨175, 4096, 7, 4000, 50029, 50000⟩,
    ⟨185, 4096, 1, 500, 50033, 50000⟩,
    ⟨3, 64, 9, 4000, 50037, 50000⟩,
    ⟨99, 2048, 9, 4000, 50037, 50000⟩,
    ⟨203, 4096, 9, 4000, 50037, 50000⟩,
    ⟨13, 256, 1, 400, 50041, 50000⟩,
    ⟨53, 1024, 1, 400, 50041, 50000⟩,
    ⟨215, 4096, 1, 400, 50041, 50000⟩,
    ⟨109, 2048, 11, 4000, 10009, 10000⟩,
    ⟨221, 4096, 11, 4000, 10009, 10000⟩,
    ⟨223, 4096, 11, 4000, 10009, 10000⟩,
    ⟨113, 2048, 11, 4000, 10009, 10000⟩,
    ⟨57, 1024, 3, 1000, 50049, 50000⟩,
    ⟨115, 2048, 3, 1000, 50049, 50000⟩,
    ⟨29, 512, 3, 1000, 50049, 50000⟩,
    ⟨117, 2048, 3, 1000, 50049, 50000⟩,
    ⟨235, 4096, 3, 1000, 50049, 50000⟩,
    ⟨237, 4096, 13, 4000, 50053, 50000⟩,
    ⟨239, 4096, 13, 4000, 50053, 50000⟩,
    ⟨15, 256, 13, 4000, 50053, 50000⟩,
    ⟨121, 2048, 13, 4000, 50053, 50000⟩,
    ⟨243, 4096, 13, 4000, 50053, 50000⟩,
    ⟨245, 4096, 13, 4000, 50053, 50000⟩,
    ⟨123, 2048, 13, 4000, 50053, 50000⟩,
    ⟨31, 512, 7, 2000, 50057, 50000⟩,
    ⟨249, 4096, 7, 2000, 50057, 50000⟩,
    ⟨251, 4096, 7, 2000, 50057, 50000⟩,
    ⟨63, 1024, 7, 2000, 50057, 50000⟩,
    ⟨127, 2048, 7, 2000, 50057, 50000⟩,
    ⟨255, 4096, 7, 2000, 50057, 50000⟩,
    ⟨257, 4096, 3, 800, 50061, 50000⟩,
    ⟨259, 4096, 3, 800, 50061, 50000⟩,
    ⟨65, 1024, 3, 800, 50061, 50000⟩,
    ⟨131, 2048, 3, 800, 50061, 50000⟩,
    ⟨33, 512, 3, 800, 50061, 50000⟩,
    ⟨133, 2048, 3, 800, 50061, 50000⟩,
    ⟨67, 1024, 1, 250, 10013, 10000⟩,
    ⟨135, 2048, 1, 250, 10013, 10000⟩,
    ⟨17, 256, 1, 250, 10013, 10000⟩,
    ⟨275, 4096, 1, 250, 10013, 10000⟩,
    ⟨139, 2048, 17, 4000, 50069, 50000⟩,
    ⟨281, 4096, 17, 4000, 50069, 50000⟩,
    ⟨71, 1024, 17, 4000, 50069, 50000⟩,
    ⟨9, 128, 9, 2000, 50073, 50000⟩,
    ⟨73, 1024, 9, 2000, 50073, 50000⟩,
    ⟨297, 4096, 19, 4000, 50077, 50000⟩,
    ⟨151, 2048, 1, 200, 50081, 50000⟩,
    ⟨309, 4096, 1, 200, 50081, 50000⟩,
    ⟨317, 4096, 21, 4000, 10017, 10000⟩,
    ⟨327, 4096, 23, 4000, 50093, 50000⟩,
    ⟨339, 4096, 3, 500, 50097, 50000⟩,
    ⟨177, 2048, 13, 2000, 10021, 10000⟩,
    ⟨47, 512, 29, 4000, 50117, 50000⟩,
    ⟨203, 2048, 17, 2000, 25069, 25000⟩,
    ⟨113, 1024, 41, 4000, 25083, 25000⟩,
    ⟨529, 4096, 27, 2000, 25109, 25000⟩,
    ⟨675, 4096, 21, 1000, 2517, 2500⟩,
    ⟨1017, 4096, 43, 1000, 25349, 25000⟩,
    ⟨993, 2048, 543, 4000, 10447, 10000⟩,
    ⟨1, 1, 1, 2, 58737, 50000⟩
  ]

theorem botGridOk_20_c138 : checkBotGridOk 20 69 50 18451 12500 botGrid_20_c138 = true := by
  decide +kernel

def botGrid_20_c150 : List GridPt := [
    ⟨83, 4096, 1, 2000, 50011, 50000⟩,
    ⟨123, 4096, 1, 1000, 50021, 50000⟩,
    ⟨147, 4096, 1, 800, 25013, 25000⟩,
    ⟨41, 1024, 3, 2000, 50031, 50000⟩,
    ⟨11, 256, 7, 4000, 12509, 12500⟩,
    ⟨185, 4096, 1, 500, 50041, 50000⟩,
    ⟨193, 4096, 9, 4000, 25023, 25000⟩,
    ⟨199, 4096, 9, 4000, 25023, 25000⟩,
    ⟨51, 1024, 1, 400, 50051, 50000⟩,
    ⟨209, 4096, 1, 400, 50051, 50000⟩,
    ⟨213, 4096, 1, 400, 50051, 50000⟩,
    ⟨27, 512, 11, 4000, 6257, 6250⟩,
    ⟨219, 4096, 11, 4000, 6257, 6250⟩,
    ⟨111, 2048, 11, 4000, 6257, 6250⟩,
    ⟨225, 4096, 11, 4000, 6257, 6250⟩,
    ⟨227, 4096, 3, 1000, 50061, 50000⟩,
    ⟨229, 4096, 3, 1000, 50061, 50000⟩,
    ⟨231, 4096, 3, 1000, 50061, 50000⟩,
    ⟨233, 4096, 3, 1000, 50061, 50000⟩,
    ⟨235, 4096, 3, 1000, 50061, 50000⟩,
    ⟨237, 4096, 13, 4000, 25033, 25000⟩,
    ⟨239, 4096, 13, 4000, 25033, 25000⟩,
    ⟨15, 256, 13, 4000, 25033, 25000⟩,
    ⟨121, 2048, 13, 4000, 25033, 25000⟩,
    ⟨61, 1024, 13, 4000, 25033, 25000⟩,
    ⟨245, 4096, 13, 4000, 25033, 25000⟩,
    ⟨247, 4096, 7, 2000, 6259, 6250⟩,
    ⟨31, 512, 7, 2000, 6259, 6250⟩,
    ⟨125, 2048, 7, 2000, 6259, 6250⟩,
    ⟨251, 4096, 7, 2000, 6259, 6250⟩,
    ⟨253, 4096, 7, 2000, 6259, 6250⟩,
    ⟨127, 2048, 7, 2000, 6259, 6250⟩,
    ⟨1, 16, 7, 2000, 6259, 6250⟩,
    ⟨257, 4096, 3, 800, 50077, 50000⟩,
    ⟨259, 4096, 3, 800, 50077, 50000⟩,
    ⟨261, 4096, 3, 800, 50077, 50000⟩,
    ⟨263, 4096, 3, 800, 50077, 50000⟩,
    ⟨33, 512, 3, 800, 50077, 50000⟩,
    ⟨133, 2048, 3, 800, 50077, 50000⟩,
    ⟨67, 1024, 1, 250, 25041, 25000⟩,
    ⟨135, 2048, 1, 250, 25041, 25000⟩,
    ⟨273, 4096, 1, 250, 25041, 25000⟩,
    ⟨275, 4096, 1, 250, 25041, 25000⟩,
    ⟨139, 2048, 17, 4000, 50087, 50000⟩,
    ⟨281, 4096, 17, 4000, 50087, 50000⟩,
    ⟨71, 1024, 17, 4000, 50087, 50000⟩,
    ⟨9, 128, 9, 2000, 12523, 12500⟩,
    ⟨73, 1024, 9, 2000, 12523, 12500⟩,
    ⟨37, 512, 19, 4000, 50097, 50000⟩,
    ⟨301, 4096, 19, 4000, 50097, 50000⟩,
    ⟨307, 4096, 1, 200, 25051, 25000⟩,
    ⟨157, 2048, 21, 4000, 50107, 50000⟩,
    ⟨323, 4096, 11, 2000, 3132, 3125⟩,
    ⟨167, 2048, 23, 4000, 50117, 50000⟩,
    ⟨347, 4096, 1, 160, 50127, 50000⟩,
    ⟨365, 4096, 7, 1000, 50143, 50000⟩,
    ⟨389, 4096, 31, 4000, 25079, 25000⟩,
    ⟨53, 512, 9, 1000, 50183, 50000⟩,
    ⟨239, 2048, 9, 800, 50229, 50000⟩,
    ⟨571, 4096, 31, 2000, 12579, 12500⟩,
    ⟨377, 2048, 51, 2000, 1263, 1250⟩,
    ⟨297, 1024, 9, 160, 25577, 25000⟩,
    ⟨2301, 4096, 699, 4000, 6709, 6250⟩,
    ⟨1, 1, 1, 2, 30619, 25000⟩
  ]

theorem botGridOk_20_c150 : checkBotGridOk 20 3 2 18447 12500 botGrid_20_c150 = true := by
  decide +kernel

def botGrid_20_c200 : List GridPt := [
    ⟨127, 4096, 1, 1000, 10007, 10000⟩,
    ⟨227, 4096, 3, 1000, 10021, 10000⟩,
    ⟨171, 2048, 1, 160, 25109, 25000⟩,
    ⟨517, 4096, 13, 1000, 50453, 50000⟩,
    ⟨857, 4096, 4, 125, 25561, 25000⟩,
    ⟨1605, 4096, 377, 4000, 3336, 3125⟩,
    ⟨2867, 4096, 1027, 4000, 2987, 2500⟩,
    ⟨1925, 2048, 1771, 4000, 1699, 1250⟩,
    ⟨4087, 4096, 249, 500, 70613, 50000⟩,
    ⟨4095, 4096, 1, 2, 70711, 50000⟩,
    ⟨1, 1, 1, 2, 70711, 50000⟩
  ]

theorem botGridOk_20_c200 : checkBotGridOk 20 2 1 7069 5000 botGrid_20_c200 = true := by
  decide +kernel

def botGrid_20_c225 : List GridPt := [
    ⟨113, 2048, 11, 4000, 3132, 3125⟩,
    ⟨565, 4096, 61, 4000, 50623, 50000⟩,
    ⟨329, 1024, 269, 4000, 52803, 50000⟩,
    ⟨2689, 4096, 917, 4000, 7527, 6250⟩,
    ⟨3811, 4096, 217, 500, 17773, 12500⟩,
    ⟨4085, 4096, 199, 400, 74849, 50000⟩,
    ⟨4095, 4096, 1, 2, 75001, 50000⟩,
    ⟨1, 1, 1, 2, 75001, 50000⟩
  ]

theorem botGridOk_20_c225 : checkBotGridOk 20 9 4 66653 50000 botGrid_20_c225 = true := by
  decide +kernel

def botGrid_20_c260 : List GridPt := [
    ⟨435, 4096, 19, 2000, 6307, 6250⟩,
    ⟨89, 256, 77, 1000, 26909, 25000⟩,
    ⟨755, 1024, 1127, 4000, 65447, 50000⟩,
    ⟨3957, 4096, 467, 1000, 78121, 50000⟩,
    ⟨2047, 2048, 1999, 4000, 20151, 12500⟩,
    ⟨4095, 4096, 1, 2, 80623, 50000⟩,
    ⟨1, 1, 1, 2, 80623, 50000⟩
  ]

theorem botGridOk_20_c260 : checkBotGridOk 20 13 5 30999 25000 botGrid_20_c260 = true := by
  decide +kernel

def botGrid_20_c300 : List GridPt := [
    ⟨741, 4096, 99, 4000, 51379, 50000⟩,
    ⟨2337, 4096, 359, 2000, 609, 500⟩,
    ⟨3747, 4096, 21, 50, 79317, 50000⟩,
    ⟨1021, 1024, 1989, 4000, 43171, 25000⟩,
    ⟨4095, 4096, 1, 2, 86603, 50000⟩,
    ⟨1, 1, 1, 2, 86603, 50000⟩
  ]

theorem botGridOk_20_c300 : checkBotGridOk 20 3 1 57709 50000 botGrid_20_c300 = true := by
  decide +kernel

def botGrid_20_c350 : List GridPt := [
    ⟨279, 1024, 101, 2000, 26633, 25000⟩,
    ⟨3007, 4096, 559, 2000, 17741, 12500⟩,
    ⟨3985, 4096, 947, 2000, 11311, 6250⟩,
    ⟨2047, 2048, 1999, 4000, 93513, 50000⟩,
    ⟨4095, 4096, 1, 2, 46771, 25000⟩,
    ⟨1, 1, 1, 2, 46771, 25000⟩
  ]

theorem botGridOk_20_c350 : checkBotGridOk 20 7 2 53437 50000 botGrid_20_c350 = true := by
  decide +kernel

def botGrid_20_c400 : List GridPt := [
    ⟨355, 1024, 153, 2000, 27797, 25000⟩,
    ⟨839, 1024, 273, 800, 40123, 25000⟩,
    ⟨2025, 2048, 489, 1000, 98487, 50000⟩,
    ⟨4095, 4096, 1, 2, 2, 1⟩,
    ⟨1, 1, 1, 2, 2, 1⟩
  ]

theorem botGridOk_20_c400 : checkBotGridOk 20 4 1 24997 25000 botGrid_20_c400 = true := by
  decide +kernel

end Grids

/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/

section CertTheorems

theorem schurWJensen_20_r4_w3_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43413 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (43413 / 50 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w25_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45291 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (45291 / 50 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 6469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w13_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23602 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (23602 / 25 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 26969) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w27_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((19651 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (19651 / 20 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7017) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20429 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (20429 / 20 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w29_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4243 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (4243 / 4 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 30303) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4401 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (4401 / 4 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w31_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5702 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (5702 / 5 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 32577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((5903 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (5903 / 5 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w33_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12213 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (12213 / 10 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 4361) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((25243 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (25243 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w35_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((26067 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (26067 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 37233) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r4_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6724 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 15, shapeQ (u ⟨4 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (6724 / 5 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w37_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((27913 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (27913 / 20 : ℚ))
    (R_lo_num := 29901) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29771 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (29771 / 20 : ℚ))
    (R_lo_num := 7763) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w39_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3173 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (3173 / 2 : ℚ))
    (R_lo_num := 32247) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33797 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (33797 / 20 : ℚ))
    (R_lo_num := 33489) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w41_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8994 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (8994 / 5 : ℚ))
    (R_lo_num := 17389) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((38271 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (38271 / 20 : ℚ))
    (R_lo_num := 9029) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4069 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (4069 / 2 : ℚ))
    (R_lo_num := 18753) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2162 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (2162 : ℚ))
    (R_lo_num := 779) (R_lo_den := 200)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11481 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (11481 / 5 : ℚ))
    (R_lo_num := 40449) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12188 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (12188 / 5 : ℚ))
    (R_lo_num := 21003) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((51729 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (51729 / 20 : ℚ))
    (R_lo_num := 43623) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((13716 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (13716 / 5 : ℚ))
    (R_lo_num := 45303) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29081 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (29081 / 10 : ℚ))
    (R_lo_num := 23523) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30817 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (30817 / 10 : ℚ))
    (R_lo_num := 48857) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((65287 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (65287 / 20 : ℚ))
    (R_lo_num := 25369) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6913 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6913 / 2 : ℚ))
    (R_lo_num := 52691) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((73171 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (73171 / 20 : ℚ))
    (R_lo_num := 54719) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((77421 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (77421 / 20 : ℚ))
    (R_lo_num := 2273) (R_lo_den := 400)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((81891 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (81891 / 20 : ℚ))
    (R_lo_num := 59013) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((21647 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (21647 / 5 : ℚ))
    (R_lo_num := 15321) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((91527 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (91527 / 20 : ℚ))
    (R_lo_num := 63643) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48359 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (48359 / 10 : ℚ))
    (R_lo_num := 66093) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((102173 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (102173 / 20 : ℚ))
    (R_lo_num := 68637) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26976 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (26976 / 5 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56963 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (56963 / 10 : ℚ))
    (R_lo_num := 74023) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12025 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (12025 / 2 : ℚ))
    (R_lo_num := 9609) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((126893 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (126893 / 20 : ℚ))
    (R_lo_num := 79831) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((133869 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (133869 / 20 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((70597 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (70597 / 10 : ℚ))
    (R_lo_num := 17219) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29777 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (29777 / 4 : ℚ))
    (R_lo_num := 89409) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((156959 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (156959 / 20 : ℚ))
    (R_lo_num := 92851) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((82717 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (82717 / 10 : ℚ))
    (R_lo_num := 3857) (R_lo_den := 400)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((174329 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (174329 / 20 : ℚ))
    (R_lo_num := 100137) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((91831 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (91831 / 10 : ℚ))
    (R_lo_num := 103991) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((193457 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (193457 / 20 : ℚ))
    (R_lo_num := 53997) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((203733 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (203733 / 20 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((107257 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (107257 / 10 : ℚ))
    (R_lo_num := 29117) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((112911 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (112911 / 10 : ℚ))
    (R_lo_num := 120951) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((47537 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (47537 / 4 : ℚ))
    (R_lo_num := 125607) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((250123 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (250123 / 20 : ℚ))
    (R_lo_num := 130441) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((263169 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (263169 / 20 : ℚ))
    (R_lo_num := 67731) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((276849 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (276849 / 20 : ℚ))
    (R_lo_num := 140677) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((72798 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (72798 / 5 : ℚ))
    (R_lo_num := 36523) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((76557 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (76557 / 5 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((321991 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (321991 / 20 : ℚ))
    (R_lo_num := 31511) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((84628 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (84628 / 5 : ℚ))
    (R_lo_num := 163619) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((355831 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (355831 / 20 : ℚ))
    (R_lo_num := 84959) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((373979 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (373979 / 20 : ℚ))
    (R_lo_num := 88229) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((392997 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (392997 / 20 : ℚ))
    (R_lo_num := 733) (R_lo_den := 40)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((206463 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (206463 / 10 : ℚ))
    (R_lo_num := 11894) (R_lo_den := 625)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((433807 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (433807 / 20 : ℚ))
    (R_lo_num := 197629) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((455683 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (455683 / 20 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((336239 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (336239 / 10 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((985521 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (985521 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((71787 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (71787 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1040483 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (1040483 / 10 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1501377 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1501377 / 10 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1078982 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (1078982 / 5 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((3090961 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (3090961 / 10 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r4_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2206836 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 16, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 4) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (2206836 / 5 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w27_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16622 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (16622 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7017) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3456 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (3456 / 5 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w29_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((71783 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (71783 / 100 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 30303) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14891 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (14891 / 20 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w31_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((77169 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (77169 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 32577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((79891 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (79891 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w33_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20661 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (20661 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 4361) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21352 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (21352 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w35_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((88199 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (88199 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 37233) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((91003 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (91003 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w37_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((93827 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (93827 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 39609) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9667 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (9667 / 10 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w39_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((99527 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (99527 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 8403) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1024 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (1024 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w41_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10529 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (10529 / 10 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 44449) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21639 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (21639 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22223 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (22223 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 46907) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22809 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (22809 / 20 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r5_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11699 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨5 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (11699 / 10 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 12347) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1222 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (1222 : ℚ))
    (R_lo_num := 21003) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6483 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (6483 / 5 : ℚ))
    (R_lo_num := 43623) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((6876 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (6876 / 5 : ℚ))
    (R_lo_num := 45303) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29157 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (29157 / 20 : ℚ))
    (R_lo_num := 23523) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30897 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (30897 / 20 : ℚ))
    (R_lo_num := 48857) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32729 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (32729 / 20 : ℚ))
    (R_lo_num := 25369) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6931 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (6931 / 4 : ℚ))
    (R_lo_num := 52691) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36681 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (36681 / 20 : ℚ))
    (R_lo_num := 54719) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9703 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (9703 / 5 : ℚ))
    (R_lo_num := 2273) (R_lo_den := 400)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10263 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (10263 / 5 : ℚ))
    (R_lo_num := 59013) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((43407 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (43407 / 20 : ℚ))
    (R_lo_num := 15321) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45883 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (45883 / 20 : ℚ))
    (R_lo_num := 63643) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((24243 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (24243 / 10 : ℚ))
    (R_lo_num := 66093) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2561 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (2561 : ℚ))
    (R_lo_num := 68637) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((54093 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (54093 / 20 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14278 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (14278 / 5 : ℚ))
    (R_lo_num := 74023) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((30141 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (30141 / 10 : ℚ))
    (R_lo_num := 9609) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15903 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (15903 / 5 : ℚ))
    (R_lo_num := 79831) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((6711 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (6711 / 2 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35391 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (35391 / 10 : ℚ))
    (R_lo_num := 17219) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((74637 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (74637 / 20 : ℚ))
    (R_lo_num := 89409) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15737 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (15737 / 4 : ℚ))
    (R_lo_num := 92851) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((82933 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (82933 / 20 : ℚ))
    (R_lo_num := 3857) (R_lo_den := 400)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21848 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (21848 / 5 : ℚ))
    (R_lo_num := 100137) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((92071 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (92071 / 20 : ℚ))
    (R_lo_num := 103991) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((96981 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (96981 / 20 : ℚ))
    (R_lo_num := 53997) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((102133 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (102133 / 20 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53769 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (53769 / 10 : ℚ))
    (R_lo_num := 29117) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((113207 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (113207 / 20 : ℚ))
    (R_lo_num := 120951) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((119153 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (119153 / 20 : ℚ))
    (R_lo_num := 125607) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((125389 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (125389 / 20 : ℚ))
    (R_lo_num := 130441) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((131929 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (131929 / 20 : ℚ))
    (R_lo_num := 67731) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((138787 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (138787 / 20 : ℚ))
    (R_lo_num := 140677) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((145977 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (145977 / 20 : ℚ))
    (R_lo_num := 36523) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((30703 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (30703 / 4 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((161417 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (161417 / 20 : ℚ))
    (R_lo_num := 31511) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((169699 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (169699 / 20 : ℚ))
    (R_lo_num := 163619) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((178381 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (178381 / 20 : ℚ))
    (R_lo_num := 84959) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((187479 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (187479 / 20 : ℚ))
    (R_lo_num := 88229) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((197013 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (197013 / 20 : ℚ))
    (R_lo_num := 733) (R_lo_den := 40)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((51751 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (51751 / 5 : ℚ))
    (R_lo_num := 11894) (R_lo_den := 625)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((217471 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (217471 / 20 : ℚ))
    (R_lo_num := 197629) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((114219 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (114219 / 10 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((16856 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (16856 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((494051 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (494051 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((71975 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (71975 / 2 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((260802 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (260802 / 5 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((1505309 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (1505309 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((540904 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (540904 / 5 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((3099057 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (3099057 / 20 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r5_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((4425233 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 15, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 5) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (4425233 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((54061 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (54061 / 100 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w33_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13981 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (13981 / 25 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 4361) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11559 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (11559 / 20 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w35_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((59683 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (59683 / 100 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 37233) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((61581 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (61581 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w37_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15873 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (15873 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 39609) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13083 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (13083 / 20 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w39_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((67349 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (67349 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 8403) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((13859 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (13859 / 20 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w41_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1425 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (1425 / 2 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 44449) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((14643 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (14643 / 20 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7519 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (7519 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 46907) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((77173 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (77173 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((79167 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (79167 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 12347) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40583 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (40583 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 10127) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4159 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (4159 / 5 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 51891) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((85193 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (85193 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 53147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((43611 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (43611 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 54413) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22313 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (22313 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 55679) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45647 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (45647 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56953) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((93339 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (93339 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 58229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((95389 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (95389 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 14877) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r6_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((97451 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨6 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (97451 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 30397) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1029 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (1029 : ℚ))
    (R_lo_num := 59013) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1088 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (1088 : ℚ))
    (R_lo_num := 15321) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23001 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (23001 / 20 : ℚ))
    (R_lo_num := 63643) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12153 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (12153 / 10 : ℚ))
    (R_lo_num := 66093) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((25677 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (25677 / 20 : ℚ))
    (R_lo_num := 68637) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((27117 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (27117 / 20 : ℚ))
    (R_lo_num := 71279) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2863 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (2863 / 2 : ℚ))
    (R_lo_num := 74023) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1511 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1511 : ℚ))
    (R_lo_num := 9609) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31889 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (31889 / 20 : ℚ))
    (R_lo_num := 79831) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((16821 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (16821 / 10 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((35483 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (35483 / 20 : ℚ))
    (R_lo_num := 17219) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9354 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (9354 / 5 : ℚ))
    (R_lo_num := 89409) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7889 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (7889 / 4 : ℚ))
    (R_lo_num := 92851) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8315 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (8315 / 4 : ℚ))
    (R_lo_num := 3857) (R_lo_den := 400)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4381 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (4381 / 2 : ℚ))
    (R_lo_num := 100137) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11539 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (11539 / 5 : ℚ))
    (R_lo_num := 103991) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((48617 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (48617 / 20 : ℚ))
    (R_lo_num := 53997) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2560 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (2560 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53909 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (53909 / 20 : ℚ))
    (R_lo_num := 29117) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((56751 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (56751 / 20 : ℚ))
    (R_lo_num := 120951) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14933 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (14933 / 5 : ℚ))
    (R_lo_num := 125607) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((31429 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (31429 / 10 : ℚ))
    (R_lo_num := 130441) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((66137 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (66137 / 20 : ℚ))
    (R_lo_num := 67731) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13915 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (13915 / 4 : ℚ))
    (R_lo_num := 140677) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3659 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (3659 : ℚ))
    (R_lo_num := 36523) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((38479 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (38479 / 10 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4046 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (4046 : ℚ))
    (R_lo_num := 31511) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((85071 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (85071 / 20 : ℚ))
    (R_lo_num := 163619) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22356 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (22356 / 5 : ℚ))
    (R_lo_num := 84959) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((18797 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (18797 / 4 : ℚ))
    (R_lo_num := 88229) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24691 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (24691 / 5 : ℚ))
    (R_lo_num := 733) (R_lo_den := 40)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((103773 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (103773 / 20 : ℚ))
    (R_lo_num := 11894) (R_lo_den := 625)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5451 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (5451 : ℚ))
    (R_lo_num := 197629) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((57259 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (57259 / 10 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((169001 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (169001 / 20 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((61918 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (61918 / 5 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((180409 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (180409 / 10 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((52297 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (52297 / 2 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((377313 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (377313 / 10 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((542321 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (542321 / 10 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((1553587 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (1553587 / 20 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r6_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((554603 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 14, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 6) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (554603 / 5 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w37_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10741 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (10741 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 39609) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22133 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (22133 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w39_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22787 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (22787 / 50 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 8403) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46891 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (46891 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w41_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24107 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (24107 / 50 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 44449) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12386 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (12386 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2544 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2544 / 5 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 46907) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((26111 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (26111 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13393 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (13393 / 25 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 12347) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13731 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (13731 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 10127) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((56287 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (56287 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 51891) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((57649 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (57649 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 53147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29511 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (29511 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 54413) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15099 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (15099 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 55679) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((30889 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (30889 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56953) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((31581 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (31581 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 58229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((64549 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (64549 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 14877) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((16486 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (16486 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 30397) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33669 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (33669 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 62079) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((68741 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (68741 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 63373) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17536 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (17536 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 32333) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((71553 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (71553 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 13193) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18241 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (18241 / 25 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 33633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((74377 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (74377 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8571) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15159 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15159 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r7_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15443 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨7 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (15443 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14237) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((79933 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (79933 / 100 : ℚ))
    (R_lo_num := 79831) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((84327 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (84327 / 100 : ℚ))
    (R_lo_num := 10363) (R_lo_den := 1250)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((88941 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (88941 / 100 : ℚ))
    (R_lo_num := 17219) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((46893 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (46893 / 50 : ℚ))
    (R_lo_num := 89409) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24718 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (24718 / 25 : ℚ))
    (R_lo_num := 92851) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((10421 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (10421 / 10 : ℚ))
    (R_lo_num := 3857) (R_lo_den := 400)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10981 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (10981 / 10 : ℚ))
    (R_lo_num := 100137) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11569 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (11569 / 10 : ℚ))
    (R_lo_num := 103991) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6093 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (6093 / 5 : ℚ))
    (R_lo_num := 53997) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25667 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (25667 / 20 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5405 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (5405 / 4 : ℚ))
    (R_lo_num := 29117) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2845 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (2845 / 2 : ℚ))
    (R_lo_num := 120951) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7486 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (7486 / 5 : ℚ))
    (R_lo_num := 125607) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((31511 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (31511 / 20 : ℚ))
    (R_lo_num := 130441) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6631 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (6631 / 4 : ℚ))
    (R_lo_num := 67731) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17439 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (17439 / 10 : ℚ))
    (R_lo_num := 140677) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7337 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (7337 / 4 : ℚ))
    (R_lo_num := 36523) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((1929 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (1929 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20283 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (20283 / 10 : ℚ))
    (R_lo_num := 31511) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((42647 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (42647 / 20 : ℚ))
    (R_lo_num := 163619) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((44829 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (44829 / 20 : ℚ))
    (R_lo_num := 84959) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9423 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (9423 / 4 : ℚ))
    (R_lo_num := 88229) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((49511 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (49511 / 20 : ℚ))
    (R_lo_num := 733) (R_lo_den := 40)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26011 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (26011 / 10 : ℚ))
    (R_lo_num := 11894) (R_lo_den := 625)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((54653 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (54653 / 20 : ℚ))
    (R_lo_num := 197629) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((57409 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (57409 / 20 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((42361 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (42361 / 10 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((6208 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (6208 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((180881 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (180881 / 20 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((26217 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (26217 / 2 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((378301 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (378301 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((543741 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (543741 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((194707 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (194707 / 5 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r7_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1112111 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 13, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 7) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (1112111 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3443 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (3443 / 10 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 46907) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17669 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (17669 / 50 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36251 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (36251 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 12347) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37167 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (37167 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 10127) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38089 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (38089 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 51891) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3901 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3901 / 10 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 53147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1997 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (1997 / 5 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 54413) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((40869 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (40869 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 55679) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10451 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (10451 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56953) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((42741 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (42741 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 58229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2184 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (2184 / 5 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 14877) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((44623 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (44623 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 30397) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45567 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (45567 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 62079) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((46517 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (46517 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 63373) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23733 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (23733 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 32333) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((48419 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (48419 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 13193) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((24687 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (24687 / 50 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 33633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((5033 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (5033 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8571) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5129 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (5129 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((52251 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (52251 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14237) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((53211 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (53211 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 72493) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((13543 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (13543 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36901) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13783 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (13783 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7511) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((56093 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (56093 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76419) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((57053 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (57053 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 77727) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((58013 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (58013 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15807) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29487 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (29487 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10043) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r8_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29967 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨8 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (29967 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20413) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((61091 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (61091 / 100 : ℚ))
    (R_lo_num := 53997) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((16084 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (16084 / 25 : ℚ))
    (R_lo_num := 112151) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3387 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (3387 / 5 : ℚ))
    (R_lo_num := 29117) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((71311 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (71311 / 100 : ℚ))
    (R_lo_num := 120951) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((75057 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (75057 / 100 : ℚ))
    (R_lo_num := 125607) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((15797 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (15797 / 20 : ℚ))
    (R_lo_num := 130441) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16621 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (16621 / 20 : ℚ))
    (R_lo_num := 67731) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3497 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (3497 / 4 : ℚ))
    (R_lo_num := 140677) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((45977 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (45977 / 50 : ℚ))
    (R_lo_num := 36523) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((48351 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (48351 / 50 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5084 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (5084 / 5 : ℚ))
    (R_lo_num := 31511) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((21379 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (21379 / 20 : ℚ))
    (R_lo_num := 163619) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22473 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (22473 / 20 : ℚ))
    (R_lo_num := 84959) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((23619 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (23619 / 20 : ℚ))
    (R_lo_num := 88229) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1241 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (1241 : ℚ))
    (R_lo_num := 733) (R_lo_den := 40)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((26079 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (26079 / 20 : ℚ))
    (R_lo_num := 11894) (R_lo_den := 625)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13699 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (13699 / 10 : ℚ))
    (R_lo_num := 197629) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((28779 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (28779 / 20 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((10618 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (10618 / 5 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((62243 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (62243 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((90677 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (90677 / 20 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32857 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (32857 / 5 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((94823 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (94823 / 10 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((136291 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (136291 / 10 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((195217 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (195217 / 10 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r8_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((139378 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 12, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 8) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (139378 / 5 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5531 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (5531 / 20 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 55679) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7072 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (7072 / 25 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56953) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((14461 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (14461 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 58229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29557 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (29557 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 14877) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((7549 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (7549 / 25 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 30397) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15417 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (15417 / 50 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 62079) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31477 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (31477 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 63373) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((32119 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (32119 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 32333) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6553 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (6553 / 20 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 13193) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33411 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (33411 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 33633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((17029 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (17029 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8571) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34707 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (34707 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((35357 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (35357 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14237) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((36007 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (36007 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 72493) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((36657 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (36657 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36901) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((37307 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (37307 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7511) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((37957 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (37957 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76419) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((38607 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (38607 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 77727) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((39257 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (39257 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15807) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((39907 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (39907 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10043) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10139 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (10139 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20413) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((41207 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (41207 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82961) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((10464 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (10464 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 84269) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21253 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (21253 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 85577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((10789 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (10789 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43443) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21903 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (21903 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 44097) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11114 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (11114 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89503) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22553 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (22553 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90811) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9151 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (9151 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 92119) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r9_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((23203 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨9 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (23203 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 23357) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((24239 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (24239 / 50 : ℚ))
    (R_lo_num := 30343) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((50973 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (50973 / 100 : ℚ))
    (R_lo_num := 31511) (R_lo_den := 2000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13397 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (13397 / 25 : ℚ))
    (R_lo_num := 163619) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5633 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (5633 / 10 : ℚ))
    (R_lo_num := 84959) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((59203 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (59203 / 100 : ℚ))
    (R_lo_num := 88229) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((31107 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (31107 / 50 : ℚ))
    (R_lo_num := 733) (R_lo_den := 40)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((65369 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (65369 / 100 : ℚ))
    (R_lo_num := 11894) (R_lo_den := 625)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34337 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (34337 / 50 : ℚ))
    (R_lo_num := 197629) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((72137 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (72137 / 100 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((21291 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (21291 / 20 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((31203 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (31203 / 20 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((45457 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (45457 / 20 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((32943 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (32943 / 10 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((95071 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (95071 / 20 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34162 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (34162 / 5 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((48932 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (48932 / 5 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r9_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((139743 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 11, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 9) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (139743 / 10 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w5_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3851 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (3851 / 100 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 5729) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w3_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((2201 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (2201 / 50 : ℚ))
    (u0Num := 1) (u0Den := 8)
    (s2_lo_num := 13097) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w7_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((4991 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (4991 / 100 : ℚ))
    (u0Num := 5) (u0Den := 32)
    (s2_lo_num := 3713) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w1_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((5613 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (5613 / 100 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 16701) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w9_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6261 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (6261 / 100 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 4657) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w5_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6933 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (6933 / 100 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 20627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w11_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1906 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (1906 / 25 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 5671) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w3_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2084 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (2084 / 25 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w25_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8697 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (8697 / 100 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 6469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w13_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2266 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (2266 / 25 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 26969) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w27_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4717 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (4717 / 50 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7017) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((9807 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (9807 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w29_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2037 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (2037 / 20 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 30303) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2641 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (2641 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w31_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10949 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (10949 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 32577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((2267 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (2267 / 20 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w33_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5863 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (5863 / 50 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 4361) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6059 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (6059 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w35_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6257 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (6257 / 50 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 37233) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3228 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (3228 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w37_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((13313 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (13313 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 39609) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3429 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (3429 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w39_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14121 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (14121 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 8403) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14529 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (14529 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w41_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14939 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (14939 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 44449) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((3838 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (3838 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7883 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (7883 / 50 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 46907) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((16181 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (16181 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((166 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (166 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 12347) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17019 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (17019 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 10127) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17441 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (17441 / 100 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 51891) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((17863 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (17863 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 53147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18289 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (18289 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 54413) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9357 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (9357 / 50 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 55679) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((9571 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (9571 / 50 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56953) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((19571 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (19571 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 58229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20001 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (20001 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 14877) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((20433 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (20433 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 30397) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4173 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (4173 / 20 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 62079) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((213 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (213 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 63373) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4347 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (4347 / 20 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 32333) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((22171 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (22171 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 13193) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((22609 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (22609 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 33633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((11523 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (11523 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8571) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11743 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (11743 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11963 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (11963 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14237) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4873 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (4873 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 72493) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((4961 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (4961 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36901) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5049 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (5049 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7511) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5137 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (5137 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76419) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1045 / 4 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (1045 / 4 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 77727) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((6641 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (6641 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15807) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6751 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (6751 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10043) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6861 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (6861 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20413) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6971 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (6971 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82961) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((7081 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (7081 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 84269) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((28763 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (28763 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 85577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((29203 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (29203 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43443) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((29643 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (29643 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 44097) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((30083 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (30083 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89503) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15261 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (15261 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90811) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15481 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (15481 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 92119) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15701 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (15701 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 23357) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((15921 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (15921 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5921) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((16141 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (16141 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19209) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((32721 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (32721 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 97353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((33161 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (33161 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 98661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((33601 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (33601 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 9997) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((34041 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (34041 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 50639) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((34481 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (34481 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 102587) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r10_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1746 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (1746 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20779) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((36163 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (36163 / 100 : ℚ))
    (R_lo_num := 51309) (R_lo_den := 2500)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((13342 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (13342 / 25 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((78211 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (78211 / 100 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((5697 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (5697 / 5 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((33029 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (33029 / 20 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((2383 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (2383 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((68503 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (68503 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((4906 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (4906 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r10_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((140109 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 10, shapeQ (u ⟨10 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (140109 / 20 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w5_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1303 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 8 : ℚ)) (H_val := (1303 / 50 : ℚ))
    (u0Num := 3) (u0Den := 32)
    (s2_lo_num := 5729) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w3_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1489 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 4 : ℚ)) (H_val := (1489 / 50 : ℚ))
    (u0Num := 1) (u0Den := 8)
    (s2_lo_num := 13097) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w7_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1689 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 8 : ℚ)) (H_val := (1689 / 50 : ℚ))
    (u0Num := 5) (u0Den := 32)
    (s2_lo_num := 3713) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w1_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 : ℚ) : ℝ) ≤ totalW u →
      ((1899 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 : ℚ)) (H_val := (1899 / 50 : ℚ))
    (u0Num := 3) (u0Den := 16)
    (s2_lo_num := 16701) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w9_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1059 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 8 : ℚ)) (H_val := (1059 / 25 : ℚ))
    (u0Num := 7) (u0Den := 32)
    (s2_lo_num := 4657) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w5_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4691 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 4 : ℚ)) (H_val := (4691 / 100 : ℚ))
    (u0Num := 15) (u0Den := 64)
    (s2_lo_num := 20627) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w11_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5159 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 8 : ℚ)) (H_val := (5159 / 100 : ℚ))
    (u0Num := 17) (u0Den := 64)
    (s2_lo_num := 5671) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w3_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5641 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 / 2 : ℚ)) (H_val := (5641 / 100 : ℚ))
    (u0Num := 9) (u0Den := 32)
    (s2_lo_num := 24803) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w25_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1177 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 16 : ℚ)) (H_val := (1177 / 20 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 6469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w13_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((6133 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 8 : ℚ)) (H_val := (6133 / 100 : ℚ))
    (u0Num := 19) (u0Den := 64)
    (s2_lo_num := 26969) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w27_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6383 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 16 : ℚ)) (H_val := (6383 / 100 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 7017) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w7_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((1659 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 4 : ℚ)) (H_val := (1659 / 25 : ℚ))
    (u0Num := 5) (u0Den := 16)
    (s2_lo_num := 29179) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w29_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1723 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 16 : ℚ)) (H_val := (1723 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 30303) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w15_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1787 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 8 : ℚ)) (H_val := (1787 / 25 : ℚ))
    (u0Num := 21) (u0Den := 64)
    (s2_lo_num := 31431) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w31_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((7409 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 16 : ℚ)) (H_val := (7409 / 100 : ℚ))
    (u0Num := 11) (u0Den := 32)
    (s2_lo_num := 32577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w2_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((2 : ℚ) : ℝ) ≤ totalW u →
      ((767 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (2 : ℚ)) (H_val := (767 / 10 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 16863) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w33_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1587 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 16 : ℚ)) (H_val := (1587 / 20 : ℚ))
    (u0Num := 23) (u0Den := 64)
    (s2_lo_num := 4361) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w17_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((82 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 8 : ℚ)) (H_val := (82 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 7211) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w35_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2117 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 16 : ℚ)) (H_val := (2117 / 25 : ℚ))
    (u0Num := 3) (u0Den := 8)
    (s2_lo_num := 37233) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w9_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((8737 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 4 : ℚ)) (H_val := (8737 / 100 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 38417) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w37_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2252 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 16 : ℚ)) (H_val := (2252 / 25 : ℚ))
    (u0Num := 25) (u0Den := 64)
    (s2_lo_num := 39609) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w19_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((9281 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 8 : ℚ)) (H_val := (9281 / 100 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 40809) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w39_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2389 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 16 : ℚ)) (H_val := (2389 / 25 : ℚ))
    (u0Num := 13) (u0Den := 32)
    (s2_lo_num := 8403) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w5_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((2458 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 / 2 : ℚ)) (H_val := (2458 / 25 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 43229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w41_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10109 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 16 : ℚ)) (H_val := (10109 / 100 : ℚ))
    (u0Num := 27) (u0Den := 64)
    (s2_lo_num := 44449) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w21_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2597 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 8 : ℚ)) (H_val := (2597 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 1827) (s2_lo_den := 400)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w43_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2667 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 16 : ℚ)) (H_val := (2667 / 25 : ℚ))
    (u0Num := 7) (u0Den := 16)
    (s2_lo_num := 46907) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w11_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((219 / 2 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 4 : ℚ)) (H_val := (219 / 2 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 3009) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w45_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((45 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((11233 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (45 / 16 : ℚ)) (H_val := (11233 / 100 : ℚ))
    (u0Num := 29) (u0Den := 64)
    (s2_lo_num := 12347) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w23_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((23 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((2879 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (23 / 8 : ℚ)) (H_val := (2879 / 25 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 10127) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w47_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((47 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((5901 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (47 / 16 : ℚ)) (H_val := (5901 / 50 : ℚ))
    (u0Num := 15) (u0Den := 32)
    (s2_lo_num := 51891) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w3_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((3 : ℚ) : ℝ) ≤ totalW u →
      ((3022 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (3 : ℚ)) (H_val := (3022 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 53147) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w49_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((49 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3094 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (49 / 16 : ℚ)) (H_val := (3094 / 25 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 54413) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w25_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((25 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((12663 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (25 / 8 : ℚ)) (H_val := (12663 / 100 : ℚ))
    (u0Num := 31) (u0Den := 64)
    (s2_lo_num := 55679) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w51_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((51 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((12953 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (51 / 16 : ℚ)) (H_val := (12953 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 56953) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w13_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((13243 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 4 : ℚ)) (H_val := (13243 / 100 : ℚ))
    (u0Num := 1) (u0Den := 2)
    (s2_lo_num := 58229) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w53_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((53 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((6767 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (53 / 16 : ℚ)) (H_val := (6767 / 50 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 14877) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w27_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((27 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((13827 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (27 / 8 : ℚ)) (H_val := (13827 / 100 : ℚ))
    (u0Num := 33) (u0Den := 64)
    (s2_lo_num := 30397) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w55_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((55 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((14119 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (55 / 16 : ℚ)) (H_val := (14119 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 62079) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w7_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((14413 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 / 2 : ℚ)) (H_val := (14413 / 100 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 63373) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w57_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((57 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((3677 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (57 / 16 : ℚ)) (H_val := (3677 / 25 : ℚ))
    (u0Num := 17) (u0Den := 32)
    (s2_lo_num := 32333) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w29_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((29 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((15003 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (29 / 8 : ℚ)) (H_val := (15003 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 13193) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w59_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((59 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15299 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (59 / 16 : ℚ)) (H_val := (15299 / 100 : ℚ))
    (u0Num := 35) (u0Den := 64)
    (s2_lo_num := 33633) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w15_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((3119 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 4 : ℚ)) (H_val := (3119 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 8571) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w61_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((61 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((15893 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (61 / 16 : ℚ)) (H_val := (15893 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 17469) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w31_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((31 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((1619 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (31 / 8 : ℚ)) (H_val := (1619 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 14237) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w63_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((63 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4122 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (63 / 16 : ℚ)) (H_val := (4122 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 72493) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w4_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((4 : ℚ) : ℝ) ≤ totalW u →
      ((3357 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (4 : ℚ)) (H_val := (3357 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 36901) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w65_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((65 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((17083 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (65 / 16 : ℚ)) (H_val := (17083 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 7511) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w33_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((33 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((17381 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (33 / 8 : ℚ)) (H_val := (17381 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 76419) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w67_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((67 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((8839 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (67 / 16 : ℚ)) (H_val := (8839 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 77727) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w17_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((4494 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 4 : ℚ)) (H_val := (4494 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 15807) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w69_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((69 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18273 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (69 / 16 : ℚ)) (H_val := (18273 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 10043) (s2_lo_den := 1250)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w35_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((35 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((18571 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (35 / 8 : ℚ)) (H_val := (18571 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20413) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w71_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((71 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((18869 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (71 / 16 : ℚ)) (H_val := (18869 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 82961) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w9_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9583 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 / 2 : ℚ)) (H_val := (9583 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 84269) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w73_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((73 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4866 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (73 / 16 : ℚ)) (H_val := (4866 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 85577) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w37_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((37 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((19761 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (37 / 8 : ℚ)) (H_val := (19761 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 43443) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w75_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((75 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((20059 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (75 / 16 : ℚ)) (H_val := (20059 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 44097) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w19_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((20357 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 4 : ℚ)) (H_val := (20357 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 89503) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w77_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((77 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((10327 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (77 / 16 : ℚ)) (H_val := (10327 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 90811) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w39_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((39 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((5238 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (39 / 8 : ℚ)) (H_val := (5238 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 92119) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w79_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((79 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((21249 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (79 / 16 : ℚ)) (H_val := (21249 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 23357) (s2_lo_den := 2500)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w5_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((5 : ℚ) : ℝ) ≤ totalW u →
      ((21547 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (5 : ℚ)) (H_val := (21547 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 5921) (s2_lo_den := 625)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w81_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((81 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4369 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (81 / 16 : ℚ)) (H_val := (4369 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 19209) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w41_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((41 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((11071 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (41 / 8 : ℚ)) (H_val := (11071 / 50 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 97353) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w83_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((83 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((1122 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (83 / 16 : ℚ)) (H_val := (1122 / 5 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 98661) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w21_4 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((21 / 4 : ℚ) : ℝ) ≤ totalW u →
      ((22737 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (21 / 4 : ℚ)) (H_val := (22737 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 9997) (s2_lo_den := 1000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w85_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((85 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((4607 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (85 / 16 : ℚ)) (H_val := (4607 / 20 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 50639) (s2_lo_den := 5000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w43_8 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((43 / 8 : ℚ) : ℝ) ≤ totalW u →
      ((23333 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (43 / 8 : ℚ)) (H_val := (23333 / 100 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 102587) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w87_16 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((87 / 16 : ℚ) : ℝ) ≤ totalW u →
      ((2363 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (87 / 16 : ℚ)) (H_val := (2363 / 10 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 20779) (s2_lo_den := 2000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem schurWJensen_20_r11_w11_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((11 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((5982 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (11 / 2 : ℚ)) (H_val := (5982 / 25 : ℚ))
    (u0Num := 9) (u0Den := 16)
    (s2_lo_num := 105203) (s2_lo_den := 10000)
    (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w6_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((6 : ℚ) : ℝ) ≤ totalW u →
      ((13377 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (6 : ℚ)) (H_val := (13377 / 50 : ℚ))
    (R_lo_num := 277639) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w13_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((13 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((9802 / 25 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (13 / 2 : ℚ)) (H_val := (9802 / 25 : ℚ))
    (R_lo_num := 375583) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w7_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((7 : ℚ) : ℝ) ≤ totalW u →
      ((2856 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (7 : ℚ)) (H_val := (2856 / 5 : ℚ))
    (R_lo_num := 508079) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w15_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((15 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((8279 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (15 / 2 : ℚ)) (H_val := (8279 / 10 : ℚ))
    (R_lo_num := 687317) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w8_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((8 : ℚ) : ℝ) ≤ totalW u →
      ((5973 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (8 : ℚ)) (H_val := (5973 / 5 : ℚ))
    (R_lo_num := 464893) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w17_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((17 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((34341 / 20 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (17 / 2 : ℚ)) (H_val := (34341 / 20 : ℚ))
    (R_lo_num := 1257791) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w9_1 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((9 : ℚ) : ℝ) ≤ totalW u →
      ((12297 / 5 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (9 : ℚ)) (H_val := (12297 / 5 : ℚ))
    (R_lo_num := 1701509) (R_lo_den := 10000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

theorem directW_20_r11_w19_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((19 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((35119 / 10 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        totalW u * ∏ j : Fin 9, shapeQ (u ⟨11 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact direct_W_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (19 / 2 : ℚ)) (H_val := (35119 / 10 : ℚ))
    (R_lo_num := 1150879) (R_lo_den := 5000)
    botGridOk_20_copt (by decide +kernel) u hu0 hu hW

end CertTheorems

/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/

section LookupInterface

def schurWTable_20 : List SchurWEntry := [
    ⟨20, 4, (3 / 2 : ℚ), (43413 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (25 / 16 : ℚ), (45291 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (13 / 8 : ℚ), (23602 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (27 / 16 : ℚ), (19651 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (7 / 4 : ℚ), (20429 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (29 / 16 : ℚ), (4243 / 4 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (15 / 8 : ℚ), (4401 / 4 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (31 / 16 : ℚ), (5702 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (2 : ℚ), (5903 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (33 / 16 : ℚ), (12213 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (17 / 8 : ℚ), (25243 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (35 / 16 : ℚ), (26067 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (9 / 4 : ℚ), (6724 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 4, (37 / 16 : ℚ), (27913 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (19 / 8 : ℚ), (29771 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (39 / 16 : ℚ), (3173 / 2 : ℚ), .directW⟩,
    ⟨20, 4, (5 / 2 : ℚ), (33797 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (41 / 16 : ℚ), (8994 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (21 / 8 : ℚ), (38271 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (43 / 16 : ℚ), (4069 / 2 : ℚ), .directW⟩,
    ⟨20, 4, (11 / 4 : ℚ), (2162 : ℚ), .directW⟩,
    ⟨20, 4, (45 / 16 : ℚ), (11481 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (23 / 8 : ℚ), (12188 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (47 / 16 : ℚ), (51729 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (3 : ℚ), (13716 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (49 / 16 : ℚ), (29081 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (25 / 8 : ℚ), (30817 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (51 / 16 : ℚ), (65287 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (13 / 4 : ℚ), (6913 / 2 : ℚ), .directW⟩,
    ⟨20, 4, (53 / 16 : ℚ), (73171 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (27 / 8 : ℚ), (77421 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (55 / 16 : ℚ), (81891 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (7 / 2 : ℚ), (21647 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (57 / 16 : ℚ), (91527 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (29 / 8 : ℚ), (48359 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (59 / 16 : ℚ), (102173 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (15 / 4 : ℚ), (26976 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (61 / 16 : ℚ), (56963 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (31 / 8 : ℚ), (12025 / 2 : ℚ), .directW⟩,
    ⟨20, 4, (63 / 16 : ℚ), (126893 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (4 : ℚ), (133869 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (65 / 16 : ℚ), (70597 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (33 / 8 : ℚ), (29777 / 4 : ℚ), .directW⟩,
    ⟨20, 4, (67 / 16 : ℚ), (156959 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (17 / 4 : ℚ), (82717 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (69 / 16 : ℚ), (174329 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (35 / 8 : ℚ), (91831 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (71 / 16 : ℚ), (193457 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (9 / 2 : ℚ), (203733 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (73 / 16 : ℚ), (107257 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (37 / 8 : ℚ), (112911 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (75 / 16 : ℚ), (47537 / 4 : ℚ), .directW⟩,
    ⟨20, 4, (19 / 4 : ℚ), (250123 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (77 / 16 : ℚ), (263169 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (39 / 8 : ℚ), (276849 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (79 / 16 : ℚ), (72798 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (5 : ℚ), (76557 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (81 / 16 : ℚ), (321991 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (41 / 8 : ℚ), (84628 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (83 / 16 : ℚ), (355831 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (21 / 4 : ℚ), (373979 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (85 / 16 : ℚ), (392997 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (43 / 8 : ℚ), (206463 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (87 / 16 : ℚ), (433807 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (11 / 2 : ℚ), (455683 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (6 : ℚ), (336239 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (13 / 2 : ℚ), (985521 / 20 : ℚ), .directW⟩,
    ⟨20, 4, (7 : ℚ), (71787 : ℚ), .directW⟩,
    ⟨20, 4, (15 / 2 : ℚ), (1040483 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (8 : ℚ), (1501377 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (17 / 2 : ℚ), (1078982 / 5 : ℚ), .directW⟩,
    ⟨20, 4, (9 : ℚ), (3090961 / 10 : ℚ), .directW⟩,
    ⟨20, 4, (19 / 2 : ℚ), (2206836 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (27 / 16 : ℚ), (16622 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (7 / 4 : ℚ), (3456 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (29 / 16 : ℚ), (71783 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (15 / 8 : ℚ), (14891 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (31 / 16 : ℚ), (77169 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (2 : ℚ), (79891 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (33 / 16 : ℚ), (20661 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (17 / 8 : ℚ), (21352 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (35 / 16 : ℚ), (88199 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (9 / 4 : ℚ), (91003 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (37 / 16 : ℚ), (93827 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (19 / 8 : ℚ), (9667 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (39 / 16 : ℚ), (99527 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (5 / 2 : ℚ), (1024 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (41 / 16 : ℚ), (10529 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (21 / 8 : ℚ), (21639 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (43 / 16 : ℚ), (22223 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (11 / 4 : ℚ), (22809 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (45 / 16 : ℚ), (11699 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 5, (23 / 8 : ℚ), (1222 : ℚ), .directW⟩,
    ⟨20, 5, (47 / 16 : ℚ), (6483 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (3 : ℚ), (6876 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (49 / 16 : ℚ), (29157 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (25 / 8 : ℚ), (30897 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (51 / 16 : ℚ), (32729 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (13 / 4 : ℚ), (6931 / 4 : ℚ), .directW⟩,
    ⟨20, 5, (53 / 16 : ℚ), (36681 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (27 / 8 : ℚ), (9703 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (55 / 16 : ℚ), (10263 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (7 / 2 : ℚ), (43407 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (57 / 16 : ℚ), (45883 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (29 / 8 : ℚ), (24243 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (59 / 16 : ℚ), (2561 : ℚ), .directW⟩,
    ⟨20, 5, (15 / 4 : ℚ), (54093 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (61 / 16 : ℚ), (14278 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (31 / 8 : ℚ), (30141 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (63 / 16 : ℚ), (15903 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (4 : ℚ), (6711 / 2 : ℚ), .directW⟩,
    ⟨20, 5, (65 / 16 : ℚ), (35391 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (33 / 8 : ℚ), (74637 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (67 / 16 : ℚ), (15737 / 4 : ℚ), .directW⟩,
    ⟨20, 5, (17 / 4 : ℚ), (82933 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (69 / 16 : ℚ), (21848 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (35 / 8 : ℚ), (92071 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (71 / 16 : ℚ), (96981 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (9 / 2 : ℚ), (102133 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (73 / 16 : ℚ), (53769 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (37 / 8 : ℚ), (113207 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (75 / 16 : ℚ), (119153 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (19 / 4 : ℚ), (125389 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (77 / 16 : ℚ), (131929 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (39 / 8 : ℚ), (138787 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (79 / 16 : ℚ), (145977 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (5 : ℚ), (30703 / 4 : ℚ), .directW⟩,
    ⟨20, 5, (81 / 16 : ℚ), (161417 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (41 / 8 : ℚ), (169699 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (83 / 16 : ℚ), (178381 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (21 / 4 : ℚ), (187479 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (85 / 16 : ℚ), (197013 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (43 / 8 : ℚ), (51751 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (87 / 16 : ℚ), (217471 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (11 / 2 : ℚ), (114219 / 10 : ℚ), .directW⟩,
    ⟨20, 5, (6 : ℚ), (16856 : ℚ), .directW⟩,
    ⟨20, 5, (13 / 2 : ℚ), (494051 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (7 : ℚ), (71975 / 2 : ℚ), .directW⟩,
    ⟨20, 5, (15 / 2 : ℚ), (260802 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (8 : ℚ), (1505309 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (17 / 2 : ℚ), (540904 / 5 : ℚ), .directW⟩,
    ⟨20, 5, (9 : ℚ), (3099057 / 20 : ℚ), .directW⟩,
    ⟨20, 5, (19 / 2 : ℚ), (4425233 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (2 : ℚ), (54061 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (33 / 16 : ℚ), (13981 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (17 / 8 : ℚ), (11559 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (35 / 16 : ℚ), (59683 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (9 / 4 : ℚ), (61581 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (37 / 16 : ℚ), (15873 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (19 / 8 : ℚ), (13083 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (39 / 16 : ℚ), (67349 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (5 / 2 : ℚ), (13859 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (41 / 16 : ℚ), (1425 / 2 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (21 / 8 : ℚ), (14643 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (43 / 16 : ℚ), (7519 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (11 / 4 : ℚ), (77173 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (45 / 16 : ℚ), (79167 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (23 / 8 : ℚ), (40583 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (47 / 16 : ℚ), (4159 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (3 : ℚ), (85193 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (49 / 16 : ℚ), (43611 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (25 / 8 : ℚ), (22313 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (51 / 16 : ℚ), (45647 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (13 / 4 : ℚ), (93339 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (53 / 16 : ℚ), (95389 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (27 / 8 : ℚ), (97451 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 6, (55 / 16 : ℚ), (1029 : ℚ), .directW⟩,
    ⟨20, 6, (7 / 2 : ℚ), (1088 : ℚ), .directW⟩,
    ⟨20, 6, (57 / 16 : ℚ), (23001 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (29 / 8 : ℚ), (12153 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (59 / 16 : ℚ), (25677 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (15 / 4 : ℚ), (27117 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (61 / 16 : ℚ), (2863 / 2 : ℚ), .directW⟩,
    ⟨20, 6, (31 / 8 : ℚ), (1511 : ℚ), .directW⟩,
    ⟨20, 6, (63 / 16 : ℚ), (31889 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (4 : ℚ), (16821 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (65 / 16 : ℚ), (35483 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (33 / 8 : ℚ), (9354 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (67 / 16 : ℚ), (7889 / 4 : ℚ), .directW⟩,
    ⟨20, 6, (17 / 4 : ℚ), (8315 / 4 : ℚ), .directW⟩,
    ⟨20, 6, (69 / 16 : ℚ), (4381 / 2 : ℚ), .directW⟩,
    ⟨20, 6, (35 / 8 : ℚ), (11539 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (71 / 16 : ℚ), (48617 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (9 / 2 : ℚ), (2560 : ℚ), .directW⟩,
    ⟨20, 6, (73 / 16 : ℚ), (53909 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (37 / 8 : ℚ), (56751 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (75 / 16 : ℚ), (14933 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (19 / 4 : ℚ), (31429 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (77 / 16 : ℚ), (66137 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (39 / 8 : ℚ), (13915 / 4 : ℚ), .directW⟩,
    ⟨20, 6, (79 / 16 : ℚ), (3659 : ℚ), .directW⟩,
    ⟨20, 6, (5 : ℚ), (38479 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (81 / 16 : ℚ), (4046 : ℚ), .directW⟩,
    ⟨20, 6, (41 / 8 : ℚ), (85071 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (83 / 16 : ℚ), (22356 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (21 / 4 : ℚ), (18797 / 4 : ℚ), .directW⟩,
    ⟨20, 6, (85 / 16 : ℚ), (24691 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (43 / 8 : ℚ), (103773 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (87 / 16 : ℚ), (5451 : ℚ), .directW⟩,
    ⟨20, 6, (11 / 2 : ℚ), (57259 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (6 : ℚ), (169001 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (13 / 2 : ℚ), (61918 / 5 : ℚ), .directW⟩,
    ⟨20, 6, (7 : ℚ), (180409 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (15 / 2 : ℚ), (52297 / 2 : ℚ), .directW⟩,
    ⟨20, 6, (8 : ℚ), (377313 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (17 / 2 : ℚ), (542321 / 10 : ℚ), .directW⟩,
    ⟨20, 6, (9 : ℚ), (1553587 / 20 : ℚ), .directW⟩,
    ⟨20, 6, (19 / 2 : ℚ), (554603 / 5 : ℚ), .directW⟩,
    ⟨20, 7, (37 / 16 : ℚ), (10741 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (19 / 8 : ℚ), (22133 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (39 / 16 : ℚ), (22787 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (5 / 2 : ℚ), (46891 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (41 / 16 : ℚ), (24107 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (21 / 8 : ℚ), (12386 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (43 / 16 : ℚ), (2544 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (11 / 4 : ℚ), (26111 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (45 / 16 : ℚ), (13393 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (23 / 8 : ℚ), (13731 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (47 / 16 : ℚ), (56287 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (3 : ℚ), (57649 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (49 / 16 : ℚ), (29511 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (25 / 8 : ℚ), (15099 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (51 / 16 : ℚ), (30889 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (13 / 4 : ℚ), (31581 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (53 / 16 : ℚ), (64549 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (27 / 8 : ℚ), (16486 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (55 / 16 : ℚ), (33669 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (7 / 2 : ℚ), (68741 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (57 / 16 : ℚ), (17536 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (29 / 8 : ℚ), (71553 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (59 / 16 : ℚ), (18241 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (15 / 4 : ℚ), (74377 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (61 / 16 : ℚ), (15159 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (31 / 8 : ℚ), (15443 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 7, (63 / 16 : ℚ), (79933 / 100 : ℚ), .directW⟩,
    ⟨20, 7, (4 : ℚ), (84327 / 100 : ℚ), .directW⟩,
    ⟨20, 7, (65 / 16 : ℚ), (88941 / 100 : ℚ), .directW⟩,
    ⟨20, 7, (33 / 8 : ℚ), (46893 / 50 : ℚ), .directW⟩,
    ⟨20, 7, (67 / 16 : ℚ), (24718 / 25 : ℚ), .directW⟩,
    ⟨20, 7, (17 / 4 : ℚ), (10421 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (69 / 16 : ℚ), (10981 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (35 / 8 : ℚ), (11569 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (71 / 16 : ℚ), (6093 / 5 : ℚ), .directW⟩,
    ⟨20, 7, (9 / 2 : ℚ), (25667 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (73 / 16 : ℚ), (5405 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (37 / 8 : ℚ), (2845 / 2 : ℚ), .directW⟩,
    ⟨20, 7, (75 / 16 : ℚ), (7486 / 5 : ℚ), .directW⟩,
    ⟨20, 7, (19 / 4 : ℚ), (31511 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (77 / 16 : ℚ), (6631 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (39 / 8 : ℚ), (17439 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (79 / 16 : ℚ), (7337 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (5 : ℚ), (1929 : ℚ), .directW⟩,
    ⟨20, 7, (81 / 16 : ℚ), (20283 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (41 / 8 : ℚ), (42647 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (83 / 16 : ℚ), (44829 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (21 / 4 : ℚ), (9423 / 4 : ℚ), .directW⟩,
    ⟨20, 7, (85 / 16 : ℚ), (49511 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (43 / 8 : ℚ), (26011 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (87 / 16 : ℚ), (54653 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (11 / 2 : ℚ), (57409 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (6 : ℚ), (42361 / 10 : ℚ), .directW⟩,
    ⟨20, 7, (13 / 2 : ℚ), (6208 : ℚ), .directW⟩,
    ⟨20, 7, (7 : ℚ), (180881 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (15 / 2 : ℚ), (26217 / 2 : ℚ), .directW⟩,
    ⟨20, 7, (8 : ℚ), (378301 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (17 / 2 : ℚ), (543741 / 20 : ℚ), .directW⟩,
    ⟨20, 7, (9 : ℚ), (194707 / 5 : ℚ), .directW⟩,
    ⟨20, 7, (19 / 2 : ℚ), (1112111 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (43 / 16 : ℚ), (3443 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (11 / 4 : ℚ), (17669 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (45 / 16 : ℚ), (36251 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (23 / 8 : ℚ), (37167 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (47 / 16 : ℚ), (38089 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (3 : ℚ), (3901 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (49 / 16 : ℚ), (1997 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (25 / 8 : ℚ), (40869 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (51 / 16 : ℚ), (10451 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (13 / 4 : ℚ), (42741 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (53 / 16 : ℚ), (2184 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (27 / 8 : ℚ), (44623 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (55 / 16 : ℚ), (45567 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (7 / 2 : ℚ), (46517 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (57 / 16 : ℚ), (23733 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (29 / 8 : ℚ), (48419 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (59 / 16 : ℚ), (24687 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (15 / 4 : ℚ), (5033 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (61 / 16 : ℚ), (5129 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (31 / 8 : ℚ), (52251 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (63 / 16 : ℚ), (53211 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (4 : ℚ), (13543 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (65 / 16 : ℚ), (13783 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (33 / 8 : ℚ), (56093 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (67 / 16 : ℚ), (57053 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (17 / 4 : ℚ), (58013 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (69 / 16 : ℚ), (29487 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (35 / 8 : ℚ), (29967 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 8, (71 / 16 : ℚ), (61091 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (9 / 2 : ℚ), (16084 / 25 : ℚ), .directW⟩,
    ⟨20, 8, (73 / 16 : ℚ), (3387 / 5 : ℚ), .directW⟩,
    ⟨20, 8, (37 / 8 : ℚ), (71311 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (75 / 16 : ℚ), (75057 / 100 : ℚ), .directW⟩,
    ⟨20, 8, (19 / 4 : ℚ), (15797 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (77 / 16 : ℚ), (16621 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (39 / 8 : ℚ), (3497 / 4 : ℚ), .directW⟩,
    ⟨20, 8, (79 / 16 : ℚ), (45977 / 50 : ℚ), .directW⟩,
    ⟨20, 8, (5 : ℚ), (48351 / 50 : ℚ), .directW⟩,
    ⟨20, 8, (81 / 16 : ℚ), (5084 / 5 : ℚ), .directW⟩,
    ⟨20, 8, (41 / 8 : ℚ), (21379 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (83 / 16 : ℚ), (22473 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (21 / 4 : ℚ), (23619 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (85 / 16 : ℚ), (1241 : ℚ), .directW⟩,
    ⟨20, 8, (43 / 8 : ℚ), (26079 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (87 / 16 : ℚ), (13699 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (11 / 2 : ℚ), (28779 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (6 : ℚ), (10618 / 5 : ℚ), .directW⟩,
    ⟨20, 8, (13 / 2 : ℚ), (62243 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (7 : ℚ), (90677 / 20 : ℚ), .directW⟩,
    ⟨20, 8, (15 / 2 : ℚ), (32857 / 5 : ℚ), .directW⟩,
    ⟨20, 8, (8 : ℚ), (94823 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (17 / 2 : ℚ), (136291 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (9 : ℚ), (195217 / 10 : ℚ), .directW⟩,
    ⟨20, 8, (19 / 2 : ℚ), (139378 / 5 : ℚ), .directW⟩,
    ⟨20, 9, (25 / 8 : ℚ), (5531 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (51 / 16 : ℚ), (7072 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (13 / 4 : ℚ), (14461 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (53 / 16 : ℚ), (29557 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (27 / 8 : ℚ), (7549 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (55 / 16 : ℚ), (15417 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (7 / 2 : ℚ), (31477 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (57 / 16 : ℚ), (32119 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (29 / 8 : ℚ), (6553 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (59 / 16 : ℚ), (33411 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (15 / 4 : ℚ), (17029 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (61 / 16 : ℚ), (34707 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (31 / 8 : ℚ), (35357 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (63 / 16 : ℚ), (36007 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (4 : ℚ), (36657 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (65 / 16 : ℚ), (37307 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (33 / 8 : ℚ), (37957 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (67 / 16 : ℚ), (38607 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (17 / 4 : ℚ), (39257 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (69 / 16 : ℚ), (39907 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (35 / 8 : ℚ), (10139 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (71 / 16 : ℚ), (41207 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (9 / 2 : ℚ), (10464 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (73 / 16 : ℚ), (21253 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (37 / 8 : ℚ), (10789 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (75 / 16 : ℚ), (21903 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (19 / 4 : ℚ), (11114 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (77 / 16 : ℚ), (22553 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (39 / 8 : ℚ), (9151 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (79 / 16 : ℚ), (23203 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 9, (5 : ℚ), (24239 / 50 : ℚ), .directW⟩,
    ⟨20, 9, (81 / 16 : ℚ), (50973 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (41 / 8 : ℚ), (13397 / 25 : ℚ), .directW⟩,
    ⟨20, 9, (83 / 16 : ℚ), (5633 / 10 : ℚ), .directW⟩,
    ⟨20, 9, (21 / 4 : ℚ), (59203 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (85 / 16 : ℚ), (31107 / 50 : ℚ), .directW⟩,
    ⟨20, 9, (43 / 8 : ℚ), (65369 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (87 / 16 : ℚ), (34337 / 50 : ℚ), .directW⟩,
    ⟨20, 9, (11 / 2 : ℚ), (72137 / 100 : ℚ), .directW⟩,
    ⟨20, 9, (6 : ℚ), (21291 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (13 / 2 : ℚ), (31203 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (7 : ℚ), (45457 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (15 / 2 : ℚ), (32943 / 10 : ℚ), .directW⟩,
    ⟨20, 9, (8 : ℚ), (95071 / 20 : ℚ), .directW⟩,
    ⟨20, 9, (17 / 2 : ℚ), (34162 / 5 : ℚ), .directW⟩,
    ⟨20, 9, (9 : ℚ), (48932 / 5 : ℚ), .directW⟩,
    ⟨20, 9, (19 / 2 : ℚ), (139743 / 10 : ℚ), .directW⟩,
    ⟨20, 10, (5 / 8 : ℚ), (3851 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (3 / 4 : ℚ), (2201 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (7 / 8 : ℚ), (4991 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (1 : ℚ), (5613 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (9 / 8 : ℚ), (6261 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (5 / 4 : ℚ), (6933 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (11 / 8 : ℚ), (1906 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (3 / 2 : ℚ), (2084 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (25 / 16 : ℚ), (8697 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (13 / 8 : ℚ), (2266 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (27 / 16 : ℚ), (4717 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (7 / 4 : ℚ), (9807 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (29 / 16 : ℚ), (2037 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (15 / 8 : ℚ), (2641 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (31 / 16 : ℚ), (10949 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (2 : ℚ), (2267 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (33 / 16 : ℚ), (5863 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (17 / 8 : ℚ), (6059 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (35 / 16 : ℚ), (6257 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (9 / 4 : ℚ), (3228 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (37 / 16 : ℚ), (13313 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (19 / 8 : ℚ), (3429 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (39 / 16 : ℚ), (14121 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (5 / 2 : ℚ), (14529 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (41 / 16 : ℚ), (14939 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (21 / 8 : ℚ), (3838 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (43 / 16 : ℚ), (7883 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (11 / 4 : ℚ), (16181 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (45 / 16 : ℚ), (166 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (23 / 8 : ℚ), (17019 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (47 / 16 : ℚ), (17441 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (3 : ℚ), (17863 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (49 / 16 : ℚ), (18289 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (25 / 8 : ℚ), (9357 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (51 / 16 : ℚ), (9571 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (13 / 4 : ℚ), (19571 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (53 / 16 : ℚ), (20001 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (27 / 8 : ℚ), (20433 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (55 / 16 : ℚ), (4173 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (7 / 2 : ℚ), (213 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (57 / 16 : ℚ), (4347 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (29 / 8 : ℚ), (22171 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (59 / 16 : ℚ), (22609 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (15 / 4 : ℚ), (11523 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (61 / 16 : ℚ), (11743 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (31 / 8 : ℚ), (11963 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (63 / 16 : ℚ), (4873 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (4 : ℚ), (4961 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (65 / 16 : ℚ), (5049 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (33 / 8 : ℚ), (5137 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (67 / 16 : ℚ), (1045 / 4 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (17 / 4 : ℚ), (6641 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (69 / 16 : ℚ), (6751 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (35 / 8 : ℚ), (6861 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (71 / 16 : ℚ), (6971 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (9 / 2 : ℚ), (7081 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (73 / 16 : ℚ), (28763 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (37 / 8 : ℚ), (29203 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (75 / 16 : ℚ), (29643 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (19 / 4 : ℚ), (30083 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (77 / 16 : ℚ), (15261 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (39 / 8 : ℚ), (15481 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (79 / 16 : ℚ), (15701 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (5 : ℚ), (15921 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (81 / 16 : ℚ), (16141 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (41 / 8 : ℚ), (32721 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (83 / 16 : ℚ), (33161 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (21 / 4 : ℚ), (33601 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (85 / 16 : ℚ), (34041 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (43 / 8 : ℚ), (34481 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (87 / 16 : ℚ), (1746 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 10, (11 / 2 : ℚ), (36163 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (6 : ℚ), (13342 / 25 : ℚ), .directW⟩,
    ⟨20, 10, (13 / 2 : ℚ), (78211 / 100 : ℚ), .directW⟩,
    ⟨20, 10, (7 : ℚ), (5697 / 5 : ℚ), .directW⟩,
    ⟨20, 10, (15 / 2 : ℚ), (33029 / 20 : ℚ), .directW⟩,
    ⟨20, 10, (8 : ℚ), (2383 : ℚ), .directW⟩,
    ⟨20, 10, (17 / 2 : ℚ), (68503 / 20 : ℚ), .directW⟩,
    ⟨20, 10, (9 : ℚ), (4906 : ℚ), .directW⟩,
    ⟨20, 10, (19 / 2 : ℚ), (140109 / 20 : ℚ), .directW⟩,
    ⟨20, 11, (5 / 8 : ℚ), (1303 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (3 / 4 : ℚ), (1489 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (7 / 8 : ℚ), (1689 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (1 : ℚ), (1899 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (9 / 8 : ℚ), (1059 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (5 / 4 : ℚ), (4691 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (11 / 8 : ℚ), (5159 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (3 / 2 : ℚ), (5641 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (25 / 16 : ℚ), (1177 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (13 / 8 : ℚ), (6133 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (27 / 16 : ℚ), (6383 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (7 / 4 : ℚ), (1659 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (29 / 16 : ℚ), (1723 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (15 / 8 : ℚ), (1787 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (31 / 16 : ℚ), (7409 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (2 : ℚ), (767 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (33 / 16 : ℚ), (1587 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (17 / 8 : ℚ), (82 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (35 / 16 : ℚ), (2117 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (9 / 4 : ℚ), (8737 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (37 / 16 : ℚ), (2252 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (19 / 8 : ℚ), (9281 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (39 / 16 : ℚ), (2389 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (5 / 2 : ℚ), (2458 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (41 / 16 : ℚ), (10109 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (21 / 8 : ℚ), (2597 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (43 / 16 : ℚ), (2667 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (11 / 4 : ℚ), (219 / 2 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (45 / 16 : ℚ), (11233 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (23 / 8 : ℚ), (2879 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (47 / 16 : ℚ), (5901 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (3 : ℚ), (3022 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (49 / 16 : ℚ), (3094 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (25 / 8 : ℚ), (12663 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (51 / 16 : ℚ), (12953 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (13 / 4 : ℚ), (13243 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (53 / 16 : ℚ), (6767 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (27 / 8 : ℚ), (13827 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (55 / 16 : ℚ), (14119 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (7 / 2 : ℚ), (14413 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (57 / 16 : ℚ), (3677 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (29 / 8 : ℚ), (15003 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (59 / 16 : ℚ), (15299 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (15 / 4 : ℚ), (3119 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (61 / 16 : ℚ), (15893 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (31 / 8 : ℚ), (1619 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (63 / 16 : ℚ), (4122 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (4 : ℚ), (3357 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (65 / 16 : ℚ), (17083 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (33 / 8 : ℚ), (17381 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (67 / 16 : ℚ), (8839 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (17 / 4 : ℚ), (4494 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (69 / 16 : ℚ), (18273 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (35 / 8 : ℚ), (18571 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (71 / 16 : ℚ), (18869 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (9 / 2 : ℚ), (9583 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (73 / 16 : ℚ), (4866 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (37 / 8 : ℚ), (19761 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (75 / 16 : ℚ), (20059 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (19 / 4 : ℚ), (20357 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (77 / 16 : ℚ), (10327 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (39 / 8 : ℚ), (5238 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (79 / 16 : ℚ), (21249 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (5 : ℚ), (21547 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (81 / 16 : ℚ), (4369 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (41 / 8 : ℚ), (11071 / 50 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (83 / 16 : ℚ), (1122 / 5 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (21 / 4 : ℚ), (22737 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (85 / 16 : ℚ), (4607 / 20 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (43 / 8 : ℚ), (23333 / 100 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (87 / 16 : ℚ), (2363 / 10 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (11 / 2 : ℚ), (5982 / 25 : ℚ), .schurWJensen⟩,
    ⟨20, 11, (6 : ℚ), (13377 / 50 : ℚ), .directW⟩,
    ⟨20, 11, (13 / 2 : ℚ), (9802 / 25 : ℚ), .directW⟩,
    ⟨20, 11, (7 : ℚ), (2856 / 5 : ℚ), .directW⟩,
    ⟨20, 11, (15 / 2 : ℚ), (8279 / 10 : ℚ), .directW⟩,
    ⟨20, 11, (8 : ℚ), (5973 / 5 : ℚ), .directW⟩,
    ⟨20, 11, (17 / 2 : ℚ), (34341 / 20 : ℚ), .directW⟩,
    ⟨20, 11, (9 : ℚ), (12297 / 5 : ℚ), .directW⟩,
    ⟨20, 11, (19 / 2 : ℚ), (35119 / 10 : ℚ), .directW⟩
  ]



end LookupInterface

end LonelyRunner.SchurShapeWCerts
