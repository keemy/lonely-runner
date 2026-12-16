
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard27_Head


namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def ov_r4_s27_2_l0_i0 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(92975 / 133), ⟨14, 4, 799006685782884121, (1442207067838105838405 : ℚ) / 234, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (92975 : ℚ) / 133, ⟨1398, 18, (16 : ℚ) / 133⟩⟩⟩, [], [⟨⟨(51491 / 82), ⟨14, 4, 799006685782884121, (1442207067838105838405 : ℚ) / 234, [(43681 : ℚ) / 156250000, (117649 : ℚ) / 100000000, (1 : ℚ) / 550, (1 : ℚ) / 437], [27955, 94914, 161873, 228832], [27955, 1871838845, 125336457222355, 8392403839151668445], (51491 : ℚ) / 82, ⟨1255, 18, (36 : ℚ) / 41⟩⟩⟩, [⟨0, 0, [(16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16)), (18, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(12, .ign (.rhoT3wPdd 64 ⟨859, 700, 36, 26, 1000⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(11, .ign (.rhoT3wDmax 16)), (12, .ign (.rhoT3wPdd 64 ⟨859, 700, 36, 26, 1000⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem ov_r4_s27_2_l0_i0_ok : checkQuarticCellChainBoost 19 (31 / 10) (19 / 5) (some 710) (6799 / 10) 680 pddCtx_n2_19 hw_r4_s27_2_l0_i0 rpp_r4_s27_2_l0_i0 ov_r4_s27_2_l0_i0 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
