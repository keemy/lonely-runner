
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

def ov_r3_s19_0_l0_i0 : QuarticCellChainBoostCert := ⟨.vor2D, 14, 15, 799006685782884121, 4, 9, ⟨(11865 / 17), ⟨14, 4, 799006685782884121, (5768828271352423353620 : ℚ) / 1053, [(1 : ℚ) / 48735, (1 : ℚ) / 10935, (1 : ℚ) / 4335, (1 : ℚ) / 2160], [2051, 9144, 23068, 46296], [2051, 14547743, 202562773532, 4705128103601296], (11865 : ℚ) / 17, ⟨1395, 18, (15 : ℚ) / 17⟩⟩⟩, [], []⟩
theorem ov_r3_s19_0_l0_i0_ok : checkQuarticCellChainBoost 19 (22 / 25) 1 (some 745) (7099 / 10) 710 pddCtx_n2_19 hw_r3_s19_0_l0_i0 rpp_r3_s19_0_l0_i0 ov_r3_s19_0_l0_i0 = true := by native_decide

end LonelyRunner.StagedCellsN2Delta20
