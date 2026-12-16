
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard150_Head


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

def cell_r10_s150_0_l0_i0_c56 : QuarticCellChainN2Cert := ⟨.vor2D, 14, 16, 72057594037927936, 3, 9, ⟨(33134 / 49), ⟨14, 4, 72057594037927936, (65031978619229962240 : ℚ) / 117, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (33134 : ℚ) / 49, ⟨1352, 18, (20 : ℚ) / 49⟩⟩⟩, [], [⟨⟨(59357 / 99), ⟨14, 4, 72057594037927936, (65031978619229962240 : ℚ) / 117, [(43681 : ℚ) / 156250000, (117649 : ℚ) / 100000000, (1 : ℚ) / 396, (1 : ℚ) / 368], [27955, 109216, 190478, 271739], [27955, 2271651255, 184598924283810, 15000693186226684410], (59357 : ℚ) / 99, ⟨1199, 18, (13 : ℚ) / 99⟩⟩⟩, [⟨0, 0, [(16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16)), (18, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(11, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (12, .ign (.rhoT3wPdd 64 ⟨3, 635, 0, 0, 1⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(11, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (12, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem cell_r10_s150_0_l0_i0_c56_ok : checkQuarticCellChainN2 19 (31 / 10) (19 / 5) (some 635) (62799 / 100) 628 none [] pddCtx_n2_19 hw_r10_s150_0_l0_i0 rpp_r10_s150_0_l0_i0 cell_r10_s150_0_l0_i0_c56 = true := by native_decide
def cell_r10_s150_0_l0_i0_c57 : QuarticCellChainN2Cert := ⟨.vor2D, 14, 15, 29192926025390625, 4, 9, ⟨(72103 / 108), ⟨14, 4, 29192926025390625, (5854803497314453125 : ℚ) / 26, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (72103 : ℚ) / 108, ⟨1335, 18, (13 : ℚ) / 54⟩⟩⟩, [], [⟨⟨(65599 / 111), ⟨14, 4, 29192926025390625, (5854803497314453125 : ℚ) / 26, [(43681 : ℚ) / 156250000, (117649 : ℚ) / 100000000, (1 : ℚ) / 396, (1 : ℚ) / 368], [27955, 109216, 190478, 271739], [27955, 2271651255, 184598924283810, 15000693186226684410], (65599 : ℚ) / 111, ⟨1181, 18, (107 : ℚ) / 111⟩⟩⟩, [⟨0, 0, [(16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16)), (18, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(11, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (12, .ign (.rhoT3wPdd 64 ⟨3, 635, 0, 0, 1⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(11, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (12, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem cell_r10_s150_0_l0_i0_c57_ok : checkQuarticCellChainN2 19 (31 / 10) (19 / 5) (some 635) (62799 / 100) 628 none [] pddCtx_n2_19 hw_r10_s150_0_l0_i0 rpp_r10_s150_0_l0_i0 cell_r10_s150_0_l0_i0_c57 = true := by native_decide
def ov_r10_s150_0_l0_i0 : QuarticCellChainN2Cert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(92975 / 133), ⟨14, 4, 799006685782884121, (1442207067838105838405 : ℚ) / 234, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (92975 : ℚ) / 133, ⟨1398, 18, (16 : ℚ) / 133⟩⟩⟩, [], [⟨⟨(51661 / 83), ⟨14, 4, 799006685782884121, (1442207067838105838405 : ℚ) / 234, [(43681 : ℚ) / 156250000, (117649 : ℚ) / 100000000, (1 : ℚ) / 396, (1 : ℚ) / 368], [27955, 109216, 190478, 271739], [27955, 2271651255, 184598924283810, 15000693186226684410], (51661 : ℚ) / 83, ⟨1244, 18, (70 : ℚ) / 83⟩⟩⟩, [⟨0, 0, [(16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16)), (18, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(11, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (12, .ign (.rhoT3wPdd 64 ⟨3, 635, 0, 0, 1⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(11, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (12, .ign (.rhoT3wPdd 16 ⟨3, 635, 0, 0, 1⟩)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem ov_r10_s150_0_l0_i0_ok : checkQuarticCellChainN2 19 (31 / 10) (19 / 5) (some 635) (62799 / 100) 628 none [] pddCtx_n2_19 hw_r10_s150_0_l0_i0 rpp_r10_s150_0_l0_i0 ov_r10_s150_0_l0_i0 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
