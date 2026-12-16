
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard20_Head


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

def cell_r3_s20_2_l0_i0_c45 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 29192926025390625, 4, 9, ⟨(128912 / 193), ⟨14, 4, 29192926025390625, (281030567871093750000 : ℚ) / 1207, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (128912 : ℚ) / 193, ⟨1335, 18, (169 : ℚ) / 193⟩⟩⟩, [], []⟩
theorem cell_r3_s20_2_l0_i0_c45_ok : checkQuarticCellChainBoost 19 (7 / 4) (21 / 10) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s20_2_l0_i0 rpp_r3_s20_2_l0_i0 cell_r3_s20_2_l0_i0_c45 = true := by native_decide
def ov_r3_s20_2_l0_i0 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(105606 / 151), ⟨14, 4, 799006685782884121, (23075313085409693414480 : ℚ) / 3621, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (105606 : ℚ) / 151, ⟨1398, 18, (114 : ℚ) / 151⟩⟩⟩, [], []⟩
theorem ov_r3_s20_2_l0_i0_ok : checkQuarticCellChainBoost 19 (7 / 4) (21 / 10) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s20_2_l0_i0 rpp_r3_s20_2_l0_i0 ov_r3_s20_2_l0_i0 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
