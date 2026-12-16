
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_Head
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C00
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C01
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C02
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C03
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C04
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C05
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C06
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C07
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C08
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C09
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C10
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C11
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C12
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C13
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C14
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C15
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C16
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C17
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C18
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C19
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C20
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C21
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C22
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard108_C23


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

def cells_r9_s108_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r9_s108_0_l0_i0_c0, cell_r9_s108_0_l0_i0_c1, cell_r9_s108_0_l0_i0_c2, cell_r9_s108_0_l0_i0_c3, cell_r9_s108_0_l0_i0_c4, cell_r9_s108_0_l0_i0_c5, cell_r9_s108_0_l0_i0_c6, cell_r9_s108_0_l0_i0_c7, cell_r9_s108_0_l0_i0_c8, cell_r9_s108_0_l0_i0_c9, cell_r9_s108_0_l0_i0_c10, cell_r9_s108_0_l0_i0_c11, cell_r9_s108_0_l0_i0_c12, cell_r9_s108_0_l0_i0_c13, cell_r9_s108_0_l0_i0_c14, cell_r9_s108_0_l0_i0_c15, cell_r9_s108_0_l0_i0_c16, cell_r9_s108_0_l0_i0_c17, cell_r9_s108_0_l0_i0_c18, cell_r9_s108_0_l0_i0_c19, cell_r9_s108_0_l0_i0_c20, cell_r9_s108_0_l0_i0_c21, cell_r9_s108_0_l0_i0_c22, cell_r9_s108_0_l0_i0_c23, cell_r9_s108_0_l0_i0_c24, cell_r9_s108_0_l0_i0_c25, cell_r9_s108_0_l0_i0_c26, cell_r9_s108_0_l0_i0_c27, cell_r9_s108_0_l0_i0_c28, cell_r9_s108_0_l0_i0_c29, cell_r9_s108_0_l0_i0_c30, cell_r9_s108_0_l0_i0_c31, cell_r9_s108_0_l0_i0_c32, cell_r9_s108_0_l0_i0_c33, cell_r9_s108_0_l0_i0_c34, cell_r9_s108_0_l0_i0_c35, cell_r9_s108_0_l0_i0_c36, cell_r9_s108_0_l0_i0_c37, cell_r9_s108_0_l0_i0_c38, cell_r9_s108_0_l0_i0_c39, cell_r9_s108_0_l0_i0_c40, cell_r9_s108_0_l0_i0_c41, cell_r9_s108_0_l0_i0_c42, cell_r9_s108_0_l0_i0_c43, cell_r9_s108_0_l0_i0_c44, cell_r9_s108_0_l0_i0_c45, cell_r9_s108_0_l0_i0_c46]
private theorem cells_r9_s108_0_l0_i0_ok : cells_r9_s108_0_l0_i0.all (checkQuarticCellChainN2 19 (22 / 25) (183 / 200) (some 651) (63499 / 100) 635 (some (2, (1 / 500))) [] pddCtx_n2_19 hw_r9_s108_0_l0_i0 rpp_r9_s108_0_l0_i0) = true := by
  simp only [cells_r9_s108_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r9_s108_0_l0_i0_c0_ok, cell_r9_s108_0_l0_i0_c1_ok, cell_r9_s108_0_l0_i0_c2_ok, cell_r9_s108_0_l0_i0_c3_ok, cell_r9_s108_0_l0_i0_c4_ok, cell_r9_s108_0_l0_i0_c5_ok, cell_r9_s108_0_l0_i0_c6_ok, cell_r9_s108_0_l0_i0_c7_ok, cell_r9_s108_0_l0_i0_c8_ok, cell_r9_s108_0_l0_i0_c9_ok, cell_r9_s108_0_l0_i0_c10_ok, cell_r9_s108_0_l0_i0_c11_ok, cell_r9_s108_0_l0_i0_c12_ok, cell_r9_s108_0_l0_i0_c13_ok, cell_r9_s108_0_l0_i0_c14_ok, cell_r9_s108_0_l0_i0_c15_ok, cell_r9_s108_0_l0_i0_c16_ok, cell_r9_s108_0_l0_i0_c17_ok, cell_r9_s108_0_l0_i0_c18_ok, cell_r9_s108_0_l0_i0_c19_ok, cell_r9_s108_0_l0_i0_c20_ok, cell_r9_s108_0_l0_i0_c21_ok, cell_r9_s108_0_l0_i0_c22_ok, cell_r9_s108_0_l0_i0_c23_ok, cell_r9_s108_0_l0_i0_c24_ok, cell_r9_s108_0_l0_i0_c25_ok, cell_r9_s108_0_l0_i0_c26_ok, cell_r9_s108_0_l0_i0_c27_ok, cell_r9_s108_0_l0_i0_c28_ok, cell_r9_s108_0_l0_i0_c29_ok, cell_r9_s108_0_l0_i0_c30_ok, cell_r9_s108_0_l0_i0_c31_ok, cell_r9_s108_0_l0_i0_c32_ok, cell_r9_s108_0_l0_i0_c33_ok, cell_r9_s108_0_l0_i0_c34_ok, cell_r9_s108_0_l0_i0_c35_ok, cell_r9_s108_0_l0_i0_c36_ok, cell_r9_s108_0_l0_i0_c37_ok, cell_r9_s108_0_l0_i0_c38_ok, cell_r9_s108_0_l0_i0_c39_ok, cell_r9_s108_0_l0_i0_c40_ok, cell_r9_s108_0_l0_i0_c41_ok, cell_r9_s108_0_l0_i0_c42_ok, cell_r9_s108_0_l0_i0_c43_ok, cell_r9_s108_0_l0_i0_c44_ok, cell_r9_s108_0_l0_i0_c45_ok, cell_r9_s108_0_l0_i0_c46_ok]
def iv_r9_s108_0_l0_i0 : WIntervalChainN2 := ⟨(22 / 25), (183 / 200), hw_r9_s108_0_l0_i0, rpp_r9_s108_0_l0_i0, cells_r9_s108_0_l0_i0, ov_r9_s108_0_l0_i0⟩
private theorem cov_r9_s108_0_l0_i0_ok : checkCapCoverN2 19 14 capN2_19 iv_r9_s108_0_l0_i0 = true := by native_decide
private theorem iv_r9_s108_0_l0_i0_ok : checkWIntervalChainN2 19 14 capN2_19 (some 651) (63499 / 100) 635 (some (2, (1 / 500))) [] pddCtx_n2_19 iv_r9_s108_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r9_s108_0_l0_i0_ok rpp_r9_s108_0_l0_i0_ok cov_r9_s108_0_l0_i0_ok cells_r9_s108_0_l0_i0_ok ov_r9_s108_0_l0_i0_ok
def lay_r9_s108_0_l0 : WTailLayerN2 := ⟨2, (1 / 500), true, [iv_r9_s108_0_l0_i0]⟩
private theorem sub_r9_s108_0_l0_ok : checkWSubCoverQ (22 / 25) (effRegHi (183 / 200) (some (2, (1 / 500)))) (lay_r9_s108_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_r9_s108_0_l0_ok : lay_r9_s108_0_l0.chains.all (checkWIntervalChainN2 19 14 capN2_19 (some 651) (63499 / 100) 635 (some (2, (1 / 500))) [] pddCtx_n2_19) = true := by
  simp only [lay_r9_s108_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r9_s108_0_l0_i0_ok]
private theorem bnd_r9_s108_0_l0_ok : decide (1 ≤ lay_r9_s108_0_l0.s_cut ∧ lay_r9_s108_0_l0.s_cut ≤ 19 ∧ 0 ≤ lay_r9_s108_0_l0.w_cut ∧ lay_r9_s108_0_l0.w_cut ≤ 1 / 2) = true := by native_decide
def cells_r9_s108_0_l1_i0 : List QuarticCellChainN2Cert := [cell_r9_s108_0_l1_i0_c0, cell_r9_s108_0_l1_i0_c1, cell_r9_s108_0_l1_i0_c2, cell_r9_s108_0_l1_i0_c3, cell_r9_s108_0_l1_i0_c4, cell_r9_s108_0_l1_i0_c5, cell_r9_s108_0_l1_i0_c6, cell_r9_s108_0_l1_i0_c7, cell_r9_s108_0_l1_i0_c8, cell_r9_s108_0_l1_i0_c9, cell_r9_s108_0_l1_i0_c10, cell_r9_s108_0_l1_i0_c11, cell_r9_s108_0_l1_i0_c12, cell_r9_s108_0_l1_i0_c13, cell_r9_s108_0_l1_i0_c14, cell_r9_s108_0_l1_i0_c15, cell_r9_s108_0_l1_i0_c16, cell_r9_s108_0_l1_i0_c17, cell_r9_s108_0_l1_i0_c18, cell_r9_s108_0_l1_i0_c19, cell_r9_s108_0_l1_i0_c20, cell_r9_s108_0_l1_i0_c21, cell_r9_s108_0_l1_i0_c22, cell_r9_s108_0_l1_i0_c23, cell_r9_s108_0_l1_i0_c24, cell_r9_s108_0_l1_i0_c25, cell_r9_s108_0_l1_i0_c26, cell_r9_s108_0_l1_i0_c27, cell_r9_s108_0_l1_i0_c28, cell_r9_s108_0_l1_i0_c29, cell_r9_s108_0_l1_i0_c30, cell_r9_s108_0_l1_i0_c31, cell_r9_s108_0_l1_i0_c32, cell_r9_s108_0_l1_i0_c33, cell_r9_s108_0_l1_i0_c34, cell_r9_s108_0_l1_i0_c35, cell_r9_s108_0_l1_i0_c36, cell_r9_s108_0_l1_i0_c37, cell_r9_s108_0_l1_i0_c38, cell_r9_s108_0_l1_i0_c39, cell_r9_s108_0_l1_i0_c40, cell_r9_s108_0_l1_i0_c41, cell_r9_s108_0_l1_i0_c42, cell_r9_s108_0_l1_i0_c43, cell_r9_s108_0_l1_i0_c44, cell_r9_s108_0_l1_i0_c45, cell_r9_s108_0_l1_i0_c46, cell_r9_s108_0_l1_i0_c47, cell_r9_s108_0_l1_i0_c48, cell_r9_s108_0_l1_i0_c49, cell_r9_s108_0_l1_i0_c50, cell_r9_s108_0_l1_i0_c51, cell_r9_s108_0_l1_i0_c52, cell_r9_s108_0_l1_i0_c53, cell_r9_s108_0_l1_i0_c54, cell_r9_s108_0_l1_i0_c55]
private theorem cells_r9_s108_0_l1_i0_ok : cells_r9_s108_0_l1_i0.all (checkQuarticCellChainN2 19 (22 / 25) (183 / 200) (some 651) (63499 / 100) 635 none [(2, (1 / 500))] pddCtx_n2_19 hw_r9_s108_0_l1_i0 rpp_r9_s108_0_l1_i0) = true := by
  simp only [cells_r9_s108_0_l1_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r9_s108_0_l1_i0_c0_ok, cell_r9_s108_0_l1_i0_c1_ok, cell_r9_s108_0_l1_i0_c2_ok, cell_r9_s108_0_l1_i0_c3_ok, cell_r9_s108_0_l1_i0_c4_ok, cell_r9_s108_0_l1_i0_c5_ok, cell_r9_s108_0_l1_i0_c6_ok, cell_r9_s108_0_l1_i0_c7_ok, cell_r9_s108_0_l1_i0_c8_ok, cell_r9_s108_0_l1_i0_c9_ok, cell_r9_s108_0_l1_i0_c10_ok, cell_r9_s108_0_l1_i0_c11_ok, cell_r9_s108_0_l1_i0_c12_ok, cell_r9_s108_0_l1_i0_c13_ok, cell_r9_s108_0_l1_i0_c14_ok, cell_r9_s108_0_l1_i0_c15_ok, cell_r9_s108_0_l1_i0_c16_ok, cell_r9_s108_0_l1_i0_c17_ok, cell_r9_s108_0_l1_i0_c18_ok, cell_r9_s108_0_l1_i0_c19_ok, cell_r9_s108_0_l1_i0_c20_ok, cell_r9_s108_0_l1_i0_c21_ok, cell_r9_s108_0_l1_i0_c22_ok, cell_r9_s108_0_l1_i0_c23_ok, cell_r9_s108_0_l1_i0_c24_ok, cell_r9_s108_0_l1_i0_c25_ok, cell_r9_s108_0_l1_i0_c26_ok, cell_r9_s108_0_l1_i0_c27_ok, cell_r9_s108_0_l1_i0_c28_ok, cell_r9_s108_0_l1_i0_c29_ok, cell_r9_s108_0_l1_i0_c30_ok, cell_r9_s108_0_l1_i0_c31_ok, cell_r9_s108_0_l1_i0_c32_ok, cell_r9_s108_0_l1_i0_c33_ok, cell_r9_s108_0_l1_i0_c34_ok, cell_r9_s108_0_l1_i0_c35_ok, cell_r9_s108_0_l1_i0_c36_ok, cell_r9_s108_0_l1_i0_c37_ok, cell_r9_s108_0_l1_i0_c38_ok, cell_r9_s108_0_l1_i0_c39_ok, cell_r9_s108_0_l1_i0_c40_ok, cell_r9_s108_0_l1_i0_c41_ok, cell_r9_s108_0_l1_i0_c42_ok, cell_r9_s108_0_l1_i0_c43_ok, cell_r9_s108_0_l1_i0_c44_ok, cell_r9_s108_0_l1_i0_c45_ok, cell_r9_s108_0_l1_i0_c46_ok, cell_r9_s108_0_l1_i0_c47_ok, cell_r9_s108_0_l1_i0_c48_ok, cell_r9_s108_0_l1_i0_c49_ok, cell_r9_s108_0_l1_i0_c50_ok, cell_r9_s108_0_l1_i0_c51_ok, cell_r9_s108_0_l1_i0_c52_ok, cell_r9_s108_0_l1_i0_c53_ok, cell_r9_s108_0_l1_i0_c54_ok, cell_r9_s108_0_l1_i0_c55_ok]
def iv_r9_s108_0_l1_i0 : WIntervalChainN2 := ⟨(22 / 25), (183 / 200), hw_r9_s108_0_l1_i0, rpp_r9_s108_0_l1_i0, cells_r9_s108_0_l1_i0, ov_r9_s108_0_l1_i0⟩
private theorem cov_r9_s108_0_l1_i0_ok : checkCapCoverN2 19 14 capN2_19 iv_r9_s108_0_l1_i0 = true := by native_decide
private theorem iv_r9_s108_0_l1_i0_ok : checkWIntervalChainN2 19 14 capN2_19 (some 651) (63499 / 100) 635 none [(2, (1 / 500))] pddCtx_n2_19 iv_r9_s108_0_l1_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r9_s108_0_l1_i0_ok rpp_r9_s108_0_l1_i0_ok cov_r9_s108_0_l1_i0_ok cells_r9_s108_0_l1_i0_ok ov_r9_s108_0_l1_i0_ok
def lay_r9_s108_0_l1 : WTailLayerN2 := ⟨0, 0, false, [iv_r9_s108_0_l1_i0]⟩
private theorem sub_r9_s108_0_l1_ok : checkWSubCoverQ (22 / 25) (effRegHi (183 / 200) none) (lay_r9_s108_0_l1.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_r9_s108_0_l1_ok : lay_r9_s108_0_l1.chains.all (checkWIntervalChainN2 19 14 capN2_19 (some 651) (63499 / 100) 635 none [(2, (1 / 500))] pddCtx_n2_19) = true := by
  simp only [lay_r9_s108_0_l1, List.all_cons, List.all_nil, Bool.and_true, iv_r9_s108_0_l1_i0_ok]
def reg_r9_s108_0 : WRegionN2 := ⟨(22 / 25), (183 / 200), [lay_r9_s108_0_l0, lay_r9_s108_0_l1]⟩
private theorem tail_reg_r9_s108_0_1_ok : checkWTailLayersN2 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 (22 / 25) (183 / 200) none [(2, (1 / 500))] [lay_r9_s108_0_l1] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r9_s108_0_l1_ok chs_r9_s108_0_l1_ok
private theorem tail_reg_r9_s108_0_0_ok : checkWTailLayersN2 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 (22 / 25) (183 / 200) none [] [lay_r9_s108_0_l0, lay_r9_s108_0_l1] = true :=
  checkWTailLayersN2_tailLe_of_parts (by decide) rfl bnd_r9_s108_0_l0_ok sub_r9_s108_0_l0_ok chs_r9_s108_0_l0_ok tail_reg_r9_s108_0_1_ok
private theorem reg_r9_s108_0_ok : checkWRegionN2 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 reg_r9_s108_0 = true := tail_reg_r9_s108_0_0_ok
def shard_r9_s108 : N2Shard := ⟨[reg_r9_s108_0]⟩
theorem shard_r9_s108_ok : shard_r9_s108.check 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 = true := by
  simp only [N2Shard.check, shard_r9_s108, List.all_cons, List.all_nil, Bool.and_true, reg_r9_s108_0_ok]

end LonelyRunner.StagedCellsN2Delta20
