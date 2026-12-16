
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard19_Head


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

def cell_r3_s19_2_l0_i0_c44 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 16, 72057594037927936, 3, 9, ⟨(22981 / 34), ⟨14, 4, 72057594037927936, (2081023315815358791680 : ℚ) / 3861, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (22981 : ℚ) / 34, ⟨1351, 18, (14 : ℚ) / 17⟩⟩⟩, [], []⟩
theorem cell_r3_s19_2_l0_i0_c44_ok : checkQuarticCellChainBoost 19 (28 / 25) (63 / 50) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s19_2_l0_i0 rpp_r3_s19_2_l0_i0 cell_r3_s19_2_l0_i0_c44 = true := by native_decide
def cell_r3_s19_2_l0_i0_c45 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 29192926025390625, 4, 9, ⟨(42709 / 64), ⟨14, 4, 29192926025390625, (31225618652343750000 : ℚ) / 143, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (42709 : ℚ) / 64, ⟨1334, 18, (21 : ℚ) / 32⟩⟩⟩, [], []⟩
theorem cell_r3_s19_2_l0_i0_c45_ok : checkQuarticCellChainBoost 19 (28 / 25) (63 / 50) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s19_2_l0_i0 rpp_r3_s19_2_l0_i0 cell_r3_s19_2_l0_i0_c45 = true := by native_decide
def ov_r3_s19_2_l0_i0 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(39131 / 56), ⟨14, 4, 799006685782884121, (23075313085409693414480 : ℚ) / 3861, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (39131 : ℚ) / 56, ⟨1397, 18, (15 : ℚ) / 28⟩⟩⟩, [], []⟩
theorem ov_r3_s19_2_l0_i0_ok : checkQuarticCellChainBoost 19 (28 / 25) (63 / 50) (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s19_2_l0_i0 rpp_r3_s19_2_l0_i0 ov_r3_s19_2_l0_i0 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
