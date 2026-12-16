
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard18_Head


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

def cell_r3_s18_0_l0_i0_c34 : QuarticCellChainBoostCert := ⟨.vor2D, 12, 17, 23298085122481, 2, 7, ⟨(138596 / 189), ⟨12, 6, 23298085122481, (42053043646078205 : ℚ) / 958, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215, (1 : ℚ) / 735], [2051, 9144, 23068, 46296, 82304, 136054], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368, 9106446085553056317280000], (138596 : ℚ) / 189, ⟨1466, 18, (118 : ℚ) / 189⟩⟩⟩, [], [⟨⟨(105687 / 151), ⟨12, 6, 23298085122481, (42053043646078205 : ℚ) / 958, [(1 : ℚ) / 46297, (1 : ℚ) / 9175, (1 : ℚ) / 1749, (1 : ℚ) / 953, (1 : ℚ) / 562, (1 : ℚ) / 359], [2159, 10899, 57175, 104931, 177935, 278551], [2159, 18869660, 873212386160, 41701130713456960, 3044349346605211907840, 306310253858030001319229440], (105687 : ℚ) / 151, ⟨1399, 18, (125 : ℚ) / 151⟩⟩⟩, [⟨0, 0, [(18, .ign (.rhoT3wDmax 64))]⟩, ⟨1, 1, [(17, .ign (.rhoT3wDmax 16))]⟩, ⟨2, 2, [(14, .ign (.rhoT3wDmax 16)), (15, .ign (.rhoT3wDmax 256))]⟩, ⟨3, 42, [(13, .ign (.rhoT3wDmax 16)), (14, .ign (.rhoT3wDmax 256))]⟩, ⟨4, 43, [(12, .ign (.rhoT3wDmax 16)), (13, .ign (.rhoT3wDmax 256))]⟩, ⟨5, 44, [(11, .ign (.rhoT3wDmax 16)), (12, .ign (.rhoT3wDmax 256))]⟩]⟩]⟩
theorem cell_r3_s18_0_l0_i0_c34_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c34 = true := by native_decide
def cell_r3_s18_0_l0_i0_c35 : QuarticCellChainBoostCert := ⟨.vor2D, 12, 15, 5835920535225, 4, 7, ⟨(84979 / 118), ⟨12, 6, 5835920535225, (10533836566081125 : ℚ) / 958, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215, (1 : ℚ) / 735], [2051, 9144, 23068, 46296, 82304, 136054], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368, 9106446085553056317280000], (84979 : ℚ) / 118, ⟨1440, 18, (19 : ℚ) / 59⟩⟩⟩, [], [⟨⟨(176529 / 254), ⟨12, 6, 5835920535225, (10533836566081125 : ℚ) / 958, [(1 : ℚ) / 46297, (1 : ℚ) / 9175, (1 : ℚ) / 3413, (1 : ℚ) / 1653, (1 : ℚ) / 565, (1 : ℚ) / 359], [2159, 10899, 29299, 60496, 169523, 278551], [2159, 18869660, 347201744000, 10831652807568000, 1180942610650716336000, 128755810954026300681408000], (176529 : ℚ) / 254, ⟨1389, 18, (126 : ℚ) / 127⟩⟩⟩, [⟨0, 0, [(18, .ign (.rhoT3wDmax 64))]⟩, ⟨1, 1, [(17, .ign (.rhoT3wDmax 16))]⟩, ⟨2, 2, [(16, .ign (.rhoT3wDmax 16))]⟩, ⟨3, 3, [(14, .ign (.rhoT3wDmax 16)), (15, .ign (.rhoT3wDmax 64))]⟩, ⟨4, 4, [(12, .ign (.rhoT3wDmax 16)), (13, .ign (.rhoT3wDmax 64))]⟩, ⟨5, 29, [(11, .ign (.rhoT3wDmax 16)), (12, .ign (.rhoT3wDmax 256))]⟩]⟩]⟩
theorem cell_r3_s18_0_l0_i0_c35_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c35 = true := by native_decide
def cell_r3_s18_0_l0_i0_c36 : QuarticCellChainBoostCert := ⟨.vor2D, 12, 14, 1229457398481, 5, 7, ⟨(81117 / 115), ⟨12, 6, 1229457398481, (2219170604258205 : ℚ) / 958, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215, (1 : ℚ) / 735], [2051, 9144, 23068, 46296, 82304, 136054], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368, 9106446085553056317280000], (81117 : ℚ) / 115, ⟨1410, 18, (84 : ℚ) / 115⟩⟩⟩, [], []⟩
theorem cell_r3_s18_0_l0_i0_c36_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c36 = true := by native_decide
def cell_r3_s18_0_l0_i0_c37 : QuarticCellChainBoostCert := ⟨.vor2D, 12, 13, 744837413463, 6, 7, ⟨(33629 / 48), ⟨12, 6, 744837413463, (1344431531300715 : ℚ) / 958, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215, (1 : ℚ) / 735], [2051, 9144, 23068, 46296, 82304, 136054], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368, 9106446085553056317280000], (33629 : ℚ) / 48, ⟨1401, 18, (5 : ℚ) / 24⟩⟩⟩, [], []⟩
theorem cell_r3_s18_0_l0_i0_c37_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c37 = true := by native_decide
def cell_r3_s18_0_l0_i0_c38 : QuarticCellChainBoostCert := ⟨.vor2D, 13, 17, 442663617327139, 2, 8, ⟨(96505 / 139), ⟨13, 5, 442663617327139, (12784125268407774320 : ℚ) / 9527, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215], [2051, 9144, 23068, 46296, 82304], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368], (96505 : ℚ) / 139, ⟨1388, 18, (78 : ℚ) / 139⟩⟩⟩, [], []⟩
theorem cell_r3_s18_0_l0_i0_c38_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c38 = true := by native_decide
def cell_r3_s18_0_l0_i0_c39 : QuarticCellChainBoostCert := ⟨.vor2D, 13, 15, 87538808028375, 4, 8, ⟨(29192 / 43), ⟨13, 5, 87538808028375, (2528120775859470000 : ℚ) / 9527, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215], [2051, 9144, 23068, 46296, 82304], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368], (29192 : ℚ) / 43, ⟨1357, 18, (33 : ℚ) / 43⟩⟩⟩, [], []⟩
theorem cell_r3_s18_0_l0_i0_c39_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c39 = true := by native_decide
def cell_r3_s18_0_l0_i0_c40 : QuarticCellChainBoostCert := ⟨.vor2D, 13, 14, 15982946180253, 5, 8, ⟨(53681 / 81), ⟨13, 5, 15982946180253, (461587485685706640 : ℚ) / 9527, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160, (1 : ℚ) / 1215], [2051, 9144, 23068, 46296, 82304], [2051, 14547743, 202562773532, 4705128103601296, 169422252754475466368], (53681 : ℚ) / 81, ⟨1325, 18, (37 : ℚ) / 81⟩⟩⟩, [], []⟩
theorem cell_r3_s18_0_l0_i0_c40_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c40 = true := by native_decide
def cell_r3_s18_0_l0_i0_c41 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 19, 799006685782884121, 0, 9, ⟨(49324 / 71), ⟨14, 4, 799006685782884121, (11537656542704846707240 : ℚ) / 2961, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (49324 : ℚ) / 71, ⟨1389, 18, (29 : ℚ) / 71⟩⟩⟩, [], []⟩
theorem cell_r3_s18_0_l0_i0_c41_ok : checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s18_0_l0_i0 rpp_r3_s18_0_l0_i0 cell_r3_s18_0_l0_i0_c41 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
