
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard15_Head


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

def cell_r2_s15_2_l0_i1_c44 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 16, 72057594037927936, 3, 9, ⟨(46648 / 69), ⟨14, 4, 72057594037927936, (1040511657907679395840 : ℚ) / 1901, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (46648 : ℚ) / 69, ⟨1352, 18, (8 : ℚ) / 69⟩⟩⟩, [], []⟩
theorem cell_r2_s15_2_l0_i1_c44_ok : checkQuarticCellChainBoost 19 (69 / 20) (19 / 5) (some 775) (7449 / 10) 745 pddCtx_n2_19 hw_r2_s15_2_l0_i1 rpp_r2_s15_2_l0_i1 cell_r2_s15_2_l0_i1_c44 = true := by native_decide
def cell_r2_s15_2_l0_i1_c45 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 29192926025390625, 4, 9, ⟨(52063 / 78), ⟨14, 4, 29192926025390625, (421545851806640625000 : ℚ) / 1901, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (52063 : ℚ) / 78, ⟨1334, 18, (37 : ℚ) / 39⟩⟩⟩, [], []⟩
theorem cell_r2_s15_2_l0_i1_c45_ok : checkQuarticCellChainBoost 19 (69 / 20) (19 / 5) (some 775) (7449 / 10) 745 pddCtx_n2_19 hw_r2_s15_2_l0_i1 rpp_r2_s15_2_l0_i1 cell_r2_s15_2_l0_i1_c45 = true := by native_decide
def ov_r2_s15_2_l0_i1 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(89461 / 128), ⟨14, 4, 799006685782884121, (11537656542704846707240 : ℚ) / 1901, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (89461 : ℚ) / 128, ⟨1397, 18, (53 : ℚ) / 64⟩⟩⟩, [], []⟩
theorem ov_r2_s15_2_l0_i1_ok : checkQuarticCellChainBoost 19 (69 / 20) (19 / 5) (some 775) (7449 / 10) 745 pddCtx_n2_19 hw_r2_s15_2_l0_i1 rpp_r2_s15_2_l0_i1 ov_r2_s15_2_l0_i1 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
