
import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard210_Head
import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard210_C00
import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard210_C01
import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard210_C02
import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard210_C03
import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard210_C04


namespace LonelyRunner.StagedCellsN2Delta19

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

def cells_r11_s210_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r11_s210_0_l0_i0_c0, cell_r11_s210_0_l0_i0_c1, cell_r11_s210_0_l0_i0_c2, cell_r11_s210_0_l0_i0_c3, cell_r11_s210_0_l0_i0_c4, cell_r11_s210_0_l0_i0_c5, cell_r11_s210_0_l0_i0_c6, cell_r11_s210_0_l0_i0_c7, cell_r11_s210_0_l0_i0_c8, cell_r11_s210_0_l0_i0_c9, cell_r11_s210_0_l0_i0_c10, cell_r11_s210_0_l0_i0_c11, cell_r11_s210_0_l0_i0_c12, cell_r11_s210_0_l0_i0_c13, cell_r11_s210_0_l0_i0_c14, cell_r11_s210_0_l0_i0_c15, cell_r11_s210_0_l0_i0_c16, cell_r11_s210_0_l0_i0_c17, cell_r11_s210_0_l0_i0_c18, cell_r11_s210_0_l0_i0_c19, cell_r11_s210_0_l0_i0_c20, cell_r11_s210_0_l0_i0_c21, cell_r11_s210_0_l0_i0_c22, cell_r11_s210_0_l0_i0_c23, cell_r11_s210_0_l0_i0_c24, cell_r11_s210_0_l0_i0_c25, cell_r11_s210_0_l0_i0_c26, cell_r11_s210_0_l0_i0_c27, cell_r11_s210_0_l0_i0_c28, cell_r11_s210_0_l0_i0_c29, cell_r11_s210_0_l0_i0_c30, cell_r11_s210_0_l0_i0_c31, cell_r11_s210_0_l0_i0_c32, cell_r11_s210_0_l0_i0_c33, cell_r11_s210_0_l0_i0_c34, cell_r11_s210_0_l0_i0_c35, cell_r11_s210_0_l0_i0_c36, cell_r11_s210_0_l0_i0_c37, cell_r11_s210_0_l0_i0_c38, cell_r11_s210_0_l0_i0_c39, cell_r11_s210_0_l0_i0_c40, cell_r11_s210_0_l0_i0_c41, cell_r11_s210_0_l0_i0_c42, cell_r11_s210_0_l0_i0_c43, cell_r11_s210_0_l0_i0_c44, cell_r11_s210_0_l0_i0_c45, cell_r11_s210_0_l0_i0_c46, cell_r11_s210_0_l0_i0_c47]
private theorem cells_r11_s210_0_l0_i0_ok : cells_r11_s210_0_l0_i0.all (checkQuarticCellChainN2 18 (13 / 20) (29 / 40) (some 548) (54199 / 100) 542 (some (2, (1 / 500))) [] pddCtx_n2_18 hw_r11_s210_0_l0_i0 rpp_r11_s210_0_l0_i0) = true := by
  simp only [cells_r11_s210_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r11_s210_0_l0_i0_c0_ok, cell_r11_s210_0_l0_i0_c1_ok, cell_r11_s210_0_l0_i0_c2_ok, cell_r11_s210_0_l0_i0_c3_ok, cell_r11_s210_0_l0_i0_c4_ok, cell_r11_s210_0_l0_i0_c5_ok, cell_r11_s210_0_l0_i0_c6_ok, cell_r11_s210_0_l0_i0_c7_ok, cell_r11_s210_0_l0_i0_c8_ok, cell_r11_s210_0_l0_i0_c9_ok, cell_r11_s210_0_l0_i0_c10_ok, cell_r11_s210_0_l0_i0_c11_ok, cell_r11_s210_0_l0_i0_c12_ok, cell_r11_s210_0_l0_i0_c13_ok, cell_r11_s210_0_l0_i0_c14_ok, cell_r11_s210_0_l0_i0_c15_ok, cell_r11_s210_0_l0_i0_c16_ok, cell_r11_s210_0_l0_i0_c17_ok, cell_r11_s210_0_l0_i0_c18_ok, cell_r11_s210_0_l0_i0_c19_ok, cell_r11_s210_0_l0_i0_c20_ok, cell_r11_s210_0_l0_i0_c21_ok, cell_r11_s210_0_l0_i0_c22_ok, cell_r11_s210_0_l0_i0_c23_ok, cell_r11_s210_0_l0_i0_c24_ok, cell_r11_s210_0_l0_i0_c25_ok, cell_r11_s210_0_l0_i0_c26_ok, cell_r11_s210_0_l0_i0_c27_ok, cell_r11_s210_0_l0_i0_c28_ok, cell_r11_s210_0_l0_i0_c29_ok, cell_r11_s210_0_l0_i0_c30_ok, cell_r11_s210_0_l0_i0_c31_ok, cell_r11_s210_0_l0_i0_c32_ok, cell_r11_s210_0_l0_i0_c33_ok, cell_r11_s210_0_l0_i0_c34_ok, cell_r11_s210_0_l0_i0_c35_ok, cell_r11_s210_0_l0_i0_c36_ok, cell_r11_s210_0_l0_i0_c37_ok, cell_r11_s210_0_l0_i0_c38_ok, cell_r11_s210_0_l0_i0_c39_ok, cell_r11_s210_0_l0_i0_c40_ok, cell_r11_s210_0_l0_i0_c41_ok, cell_r11_s210_0_l0_i0_c42_ok, cell_r11_s210_0_l0_i0_c43_ok, cell_r11_s210_0_l0_i0_c44_ok, cell_r11_s210_0_l0_i0_c45_ok, cell_r11_s210_0_l0_i0_c46_ok, cell_r11_s210_0_l0_i0_c47_ok]
def iv_r11_s210_0_l0_i0 : WIntervalChainN2 := ⟨(13 / 20), (29 / 40), hw_r11_s210_0_l0_i0, rpp_r11_s210_0_l0_i0, cells_r11_s210_0_l0_i0, ov_r11_s210_0_l0_i0⟩
private theorem cov_r11_s210_0_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r11_s210_0_l0_i0 = true := by native_decide
private theorem iv_r11_s210_0_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 548) (54199 / 100) 542 (some (2, (1 / 500))) [] pddCtx_n2_18 iv_r11_s210_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r11_s210_0_l0_i0_ok rpp_r11_s210_0_l0_i0_ok cov_r11_s210_0_l0_i0_ok cells_r11_s210_0_l0_i0_ok ov_r11_s210_0_l0_i0_ok
def lay_r11_s210_0_l0 : WTailLayerN2 := ⟨2, (1 / 500), true, [iv_r11_s210_0_l0_i0]⟩
private theorem sub_r11_s210_0_l0_ok : checkWSubCoverQ (13 / 20) (effRegHi (29 / 40) (some (2, (1 / 500)))) (lay_r11_s210_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_r11_s210_0_l0_ok : lay_r11_s210_0_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 548) (54199 / 100) 542 (some (2, (1 / 500))) [] pddCtx_n2_18) = true := by
  simp only [lay_r11_s210_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r11_s210_0_l0_i0_ok]
private theorem bnd_r11_s210_0_l0_ok : decide (1 ≤ lay_r11_s210_0_l0.s_cut ∧ lay_r11_s210_0_l0.s_cut ≤ 18 ∧ 0 ≤ lay_r11_s210_0_l0.w_cut ∧ lay_r11_s210_0_l0.w_cut ≤ 1 / 2) = true := by native_decide
def cells_r11_s210_0_l1_i0 : List QuarticCellChainN2Cert := [cell_r11_s210_0_l1_i0_c0, cell_r11_s210_0_l1_i0_c1, cell_r11_s210_0_l1_i0_c2, cell_r11_s210_0_l1_i0_c3, cell_r11_s210_0_l1_i0_c4, cell_r11_s210_0_l1_i0_c5, cell_r11_s210_0_l1_i0_c6, cell_r11_s210_0_l1_i0_c7, cell_r11_s210_0_l1_i0_c8, cell_r11_s210_0_l1_i0_c9, cell_r11_s210_0_l1_i0_c10, cell_r11_s210_0_l1_i0_c11, cell_r11_s210_0_l1_i0_c12, cell_r11_s210_0_l1_i0_c13, cell_r11_s210_0_l1_i0_c14, cell_r11_s210_0_l1_i0_c15, cell_r11_s210_0_l1_i0_c16, cell_r11_s210_0_l1_i0_c17, cell_r11_s210_0_l1_i0_c18, cell_r11_s210_0_l1_i0_c19, cell_r11_s210_0_l1_i0_c20, cell_r11_s210_0_l1_i0_c21, cell_r11_s210_0_l1_i0_c22, cell_r11_s210_0_l1_i0_c23, cell_r11_s210_0_l1_i0_c24, cell_r11_s210_0_l1_i0_c25, cell_r11_s210_0_l1_i0_c26, cell_r11_s210_0_l1_i0_c27, cell_r11_s210_0_l1_i0_c28, cell_r11_s210_0_l1_i0_c29, cell_r11_s210_0_l1_i0_c30, cell_r11_s210_0_l1_i0_c31, cell_r11_s210_0_l1_i0_c32, cell_r11_s210_0_l1_i0_c33, cell_r11_s210_0_l1_i0_c34, cell_r11_s210_0_l1_i0_c35, cell_r11_s210_0_l1_i0_c36, cell_r11_s210_0_l1_i0_c37, cell_r11_s210_0_l1_i0_c38, cell_r11_s210_0_l1_i0_c39, cell_r11_s210_0_l1_i0_c40, cell_r11_s210_0_l1_i0_c41, cell_r11_s210_0_l1_i0_c42, cell_r11_s210_0_l1_i0_c43, cell_r11_s210_0_l1_i0_c44, cell_r11_s210_0_l1_i0_c45, cell_r11_s210_0_l1_i0_c46, cell_r11_s210_0_l1_i0_c47, cell_r11_s210_0_l1_i0_c48, cell_r11_s210_0_l1_i0_c49, cell_r11_s210_0_l1_i0_c50, cell_r11_s210_0_l1_i0_c51, cell_r11_s210_0_l1_i0_c52, cell_r11_s210_0_l1_i0_c53]
private theorem cells_r11_s210_0_l1_i0_ok : cells_r11_s210_0_l1_i0.all (checkQuarticCellChainN2 18 (13 / 20) (29 / 40) (some 548) (54199 / 100) 542 none [(2, (1 / 500))] pddCtx_n2_18 hw_r11_s210_0_l1_i0 rpp_r11_s210_0_l1_i0) = true := by
  simp only [cells_r11_s210_0_l1_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r11_s210_0_l1_i0_c0_ok, cell_r11_s210_0_l1_i0_c1_ok, cell_r11_s210_0_l1_i0_c2_ok, cell_r11_s210_0_l1_i0_c3_ok, cell_r11_s210_0_l1_i0_c4_ok, cell_r11_s210_0_l1_i0_c5_ok, cell_r11_s210_0_l1_i0_c6_ok, cell_r11_s210_0_l1_i0_c7_ok, cell_r11_s210_0_l1_i0_c8_ok, cell_r11_s210_0_l1_i0_c9_ok, cell_r11_s210_0_l1_i0_c10_ok, cell_r11_s210_0_l1_i0_c11_ok, cell_r11_s210_0_l1_i0_c12_ok, cell_r11_s210_0_l1_i0_c13_ok, cell_r11_s210_0_l1_i0_c14_ok, cell_r11_s210_0_l1_i0_c15_ok, cell_r11_s210_0_l1_i0_c16_ok, cell_r11_s210_0_l1_i0_c17_ok, cell_r11_s210_0_l1_i0_c18_ok, cell_r11_s210_0_l1_i0_c19_ok, cell_r11_s210_0_l1_i0_c20_ok, cell_r11_s210_0_l1_i0_c21_ok, cell_r11_s210_0_l1_i0_c22_ok, cell_r11_s210_0_l1_i0_c23_ok, cell_r11_s210_0_l1_i0_c24_ok, cell_r11_s210_0_l1_i0_c25_ok, cell_r11_s210_0_l1_i0_c26_ok, cell_r11_s210_0_l1_i0_c27_ok, cell_r11_s210_0_l1_i0_c28_ok, cell_r11_s210_0_l1_i0_c29_ok, cell_r11_s210_0_l1_i0_c30_ok, cell_r11_s210_0_l1_i0_c31_ok, cell_r11_s210_0_l1_i0_c32_ok, cell_r11_s210_0_l1_i0_c33_ok, cell_r11_s210_0_l1_i0_c34_ok, cell_r11_s210_0_l1_i0_c35_ok, cell_r11_s210_0_l1_i0_c36_ok, cell_r11_s210_0_l1_i0_c37_ok, cell_r11_s210_0_l1_i0_c38_ok, cell_r11_s210_0_l1_i0_c39_ok, cell_r11_s210_0_l1_i0_c40_ok, cell_r11_s210_0_l1_i0_c41_ok, cell_r11_s210_0_l1_i0_c42_ok, cell_r11_s210_0_l1_i0_c43_ok, cell_r11_s210_0_l1_i0_c44_ok, cell_r11_s210_0_l1_i0_c45_ok, cell_r11_s210_0_l1_i0_c46_ok, cell_r11_s210_0_l1_i0_c47_ok, cell_r11_s210_0_l1_i0_c48_ok, cell_r11_s210_0_l1_i0_c49_ok, cell_r11_s210_0_l1_i0_c50_ok, cell_r11_s210_0_l1_i0_c51_ok, cell_r11_s210_0_l1_i0_c52_ok, cell_r11_s210_0_l1_i0_c53_ok]
def iv_r11_s210_0_l1_i0 : WIntervalChainN2 := ⟨(13 / 20), (29 / 40), hw_r11_s210_0_l1_i0, rpp_r11_s210_0_l1_i0, cells_r11_s210_0_l1_i0, ov_r11_s210_0_l1_i0⟩
private theorem cov_r11_s210_0_l1_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r11_s210_0_l1_i0 = true := by native_decide
private theorem iv_r11_s210_0_l1_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 548) (54199 / 100) 542 none [(2, (1 / 500))] pddCtx_n2_18 iv_r11_s210_0_l1_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r11_s210_0_l1_i0_ok rpp_r11_s210_0_l1_i0_ok cov_r11_s210_0_l1_i0_ok cells_r11_s210_0_l1_i0_ok ov_r11_s210_0_l1_i0_ok
def lay_r11_s210_0_l1 : WTailLayerN2 := ⟨0, 0, false, [iv_r11_s210_0_l1_i0]⟩
private theorem sub_r11_s210_0_l1_ok : checkWSubCoverQ (13 / 20) (effRegHi (29 / 40) none) (lay_r11_s210_0_l1.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_r11_s210_0_l1_ok : lay_r11_s210_0_l1.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 548) (54199 / 100) 542 none [(2, (1 / 500))] pddCtx_n2_18) = true := by
  simp only [lay_r11_s210_0_l1, List.all_cons, List.all_nil, Bool.and_true, iv_r11_s210_0_l1_i0_ok]
def reg_r11_s210_0 : WRegionN2 := ⟨(13 / 20), (29 / 40), [lay_r11_s210_0_l0, lay_r11_s210_0_l1]⟩
private theorem tail_reg_r11_s210_0_1_ok : checkWTailLayersN2 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 (13 / 20) (29 / 40) none [(2, (1 / 500))] [lay_r11_s210_0_l1] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r11_s210_0_l1_ok chs_r11_s210_0_l1_ok
private theorem tail_reg_r11_s210_0_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 (13 / 20) (29 / 40) none [] [lay_r11_s210_0_l0, lay_r11_s210_0_l1] = true :=
  checkWTailLayersN2_tailLe_of_parts (by decide) rfl bnd_r11_s210_0_l0_ok sub_r11_s210_0_l0_ok chs_r11_s210_0_l0_ok tail_reg_r11_s210_0_1_ok
private theorem reg_r11_s210_0_ok : checkWRegionN2 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 reg_r11_s210_0 = true := tail_reg_r11_s210_0_0_ok
def shard_r11_s210 : N2Shard := ⟨[reg_r11_s210_0]⟩
theorem shard_r11_s210_ok : shard_r11_s210.check 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 = true := by
  simp only [N2Shard.check, shard_r11_s210, List.all_cons, List.all_nil, Bool.and_true, reg_r11_s210_0_ok]

end LonelyRunner.StagedCellsN2Delta19
