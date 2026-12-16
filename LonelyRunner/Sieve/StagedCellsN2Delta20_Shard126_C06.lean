
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard126_Head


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

def cell_r9_s126_0_l0_i0_c48 : QuarticCellChainN2Cert := ⟨.vor2D, 14, 15, 29192926025390625, 4, 9, ⟨(49311 / 74), ⟨14, 4, 29192926025390625, (843091703613281250000 : ℚ) / 4273, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (49311 : ℚ) / 74, ⟨1332, 18, (27 : ℚ) / 37⟩⟩⟩, [], [⟨⟨(236413 / 412), ⟨14, 4, 29192926025390625, (843091703613281250000 : ℚ) / 4273, [(6561 : ℚ) / 25000000, (27889 : ℚ) / 25000000, (66049 : ℚ) / 25000000, (124609 : ℚ) / 25000000], [26244, 111556, 264196, 498436], [26244, 2238928128, 341749989457920, 80051517530623180800], (236413 : ℚ) / 412, ⟨1147, 18, (131 : ℚ) / 206⟩⟩⟩, [⟨0, 0, [(16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16)), (18, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(11, .ign (.wComplPdd 16 ⟨14, 651, 0, 0, 1⟩)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(10, .ign (.wComplPdd 16 ⟨19, 651, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem cell_r9_s126_0_l0_i0_c48_ok : checkQuarticCellChainN2 19 7 (41 / 5) (some 651) (63499 / 100) 635 none [] pddCtx_n2_19 hw_r9_s126_0_l0_i0 rpp_r9_s126_0_l0_i0 cell_r9_s126_0_l0_i0_c48 = true := by native_decide
def ov_r9_s126_0_l0_i0 : QuarticCellChainN2Cert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(60709 / 87), ⟨14, 4, 799006685782884121, (23075313085409693414480 : ℚ) / 4273, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (60709 : ℚ) / 87, ⟨1395, 18, (53 : ℚ) / 87⟩⟩⟩, [], [⟨⟨(58710 / 97), ⟨14, 4, 799006685782884121, (23075313085409693414480 : ℚ) / 4273, [(6561 : ℚ) / 25000000, (27889 : ℚ) / 25000000, (66049 : ℚ) / 25000000, (124609 : ℚ) / 25000000], [26244, 111556, 264196, 498436], [26244, 2238928128, 341749989457920, 80051517530623180800], (58710 : ℚ) / 97, ⟨1210, 18, (50 : ℚ) / 97⟩⟩⟩, [⟨0, 0, [(16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16)), (18, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16)), (17, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(11, .ign (.wComplPdd 16 ⟨14, 651, 0, 0, 1⟩)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(10, .ign (.wComplPdd 16 ⟨19, 651, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem ov_r9_s126_0_l0_i0_ok : checkQuarticCellChainN2 19 7 (41 / 5) (some 651) (63499 / 100) 635 none [] pddCtx_n2_19 hw_r9_s126_0_l0_i0 rpp_r9_s126_0_l0_i0 ov_r9_s126_0_l0_i0 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
