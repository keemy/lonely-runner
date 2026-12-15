module

public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard13_Head

@[expose] public section

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def cell_r3_s13_0_l0_i0_c8 : QuarticCellChainN2Cert := ⟨.vor2D, 13, 14, 396067447082177, 4, 8, ⟨(160577 / 274), ⟨13, 4, 396067447082177, (150971591593676880 : ℚ) / 53, [(20 : ℚ) / 789507, (320 : ℚ) / 2816883, (5 : ℚ) / 17328, (256 : ℚ) / 438615], [2533, 11360, 28855, 58365], [2533, 22358791, 391167048545, 11543339602562950], (160577 : ℚ) / 274, ⟨1172, 18, (13 : ℚ) / 137⟩⟩⟩, [], [⟨⟨(80877 / 160), ⟨13, 4, 396067447082177, (150971591593676880 : ℚ) / 53, [(7569 : ℚ) / 25000000, (81 : ℚ) / 62500, (77841 : ℚ) / 25000000, (1 : ℚ) / 211], [30276, 129600, 301766, 473933], [30276, 3007133424, 517726133076384, 89135355153361804128], (80877 : ℚ) / 160, ⟨1010, 18, (77 : ℚ) / 80⟩⟩⟩, [⟨0, 0, [(15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(10, .ign (.rhoT3wPdd 16 ⟨89, 587, 4, 47, 200⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(9, .ign (.rhoT3wPdd 16 ⟨155, 587, 8, 119, 1000⟩)), (10, .ign (.rhoT3wPdd 64 ⟨89, 587, 4, 47, 200⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem cell_r3_s13_0_l0_i0_c8_ok : checkQuarticCellChainN2 18 4 9 (some 592) (5719 / 10) 572 none [] pddCtx_n2_18 hw_r3_s13_0_l0_i0 rpp_r3_s13_0_l0_i0 cell_r3_s13_0_l0_i0_c8 = true := by decide +kernel
def ov_r3_s13_0_l0_i0 : QuarticCellChainN2Cert := ⟨.vor2D, 13, 14, 9904578032905937, 4, 8, ⟨(30751 / 50), ⟨13, 4, 9904578032905937, (3775392097248851280 : ℚ) / 53, [(20 : ℚ) / 789507, (320 : ℚ) / 2816883, (5 : ℚ) / 17328, (256 : ℚ) / 438615], [2533, 11360, 28855, 58365], [2533, 22358791, 391167048545, 11543339602562950], (30751 : ℚ) / 50, ⟨1230, 18, (1 : ℚ) / 25⟩⟩⟩, [], [⟨⟨(46033 / 86), ⟨13, 4, 9904578032905937, (3775392097248851280 : ℚ) / 53, [(7569 : ℚ) / 25000000, (81 : ℚ) / 62500, (77841 : ℚ) / 25000000, (1 : ℚ) / 218], [30276, 129600, 294157, 458715], [30276, 3007133424, 494844854853168, 81430679624927619744], (46033 : ℚ) / 86, ⟨1070, 18, (23 : ℚ) / 43⟩⟩⟩, [⟨0, 0, [(15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(10, .ign (.rhoT3wPdd 16 ⟨171, 592, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(9, .ign (.rhoT3wPdd 16 ⟨325, 592, 0, 0, 1⟩)), (10, .ign (.rhoT3wPdd 256 ⟨171, 592, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem ov_r3_s13_0_l0_i0_ok : checkQuarticCellChainN2 18 4 9 (some 592) (5719 / 10) 572 none [] pddCtx_n2_18 hw_r3_s13_0_l0_i0 rpp_r3_s13_0_l0_i0 ov_r3_s13_0_l0_i0 = true := by decide +kernel

end LonelyRunner.StagedCellsN2Delta19
