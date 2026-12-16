
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_Head
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C00
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C01
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C02
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C03
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C04
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C05
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C06
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C07
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C08
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C09
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C10
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C11
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C12
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C13
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C14
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C15
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C16
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard58_C17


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

def cells_r7_s58_0_l0_i0 : List QuarticCellChainBoostCert := [cell_r7_s58_0_l0_i0_c0, cell_r7_s58_0_l0_i0_c1, cell_r7_s58_0_l0_i0_c2, cell_r7_s58_0_l0_i0_c3, cell_r7_s58_0_l0_i0_c4, cell_r7_s58_0_l0_i0_c5, cell_r7_s58_0_l0_i0_c6, cell_r7_s58_0_l0_i0_c7, cell_r7_s58_0_l0_i0_c8, cell_r7_s58_0_l0_i0_c9, cell_r7_s58_0_l0_i0_c10, cell_r7_s58_0_l0_i0_c11, cell_r7_s58_0_l0_i0_c12, cell_r7_s58_0_l0_i0_c13, cell_r7_s58_0_l0_i0_c14, cell_r7_s58_0_l0_i0_c15, cell_r7_s58_0_l0_i0_c16, cell_r7_s58_0_l0_i0_c17, cell_r7_s58_0_l0_i0_c18, cell_r7_s58_0_l0_i0_c19, cell_r7_s58_0_l0_i0_c20, cell_r7_s58_0_l0_i0_c21, cell_r7_s58_0_l0_i0_c22, cell_r7_s58_0_l0_i0_c23, cell_r7_s58_0_l0_i0_c24, cell_r7_s58_0_l0_i0_c25, cell_r7_s58_0_l0_i0_c26, cell_r7_s58_0_l0_i0_c27, cell_r7_s58_0_l0_i0_c28, cell_r7_s58_0_l0_i0_c29, cell_r7_s58_0_l0_i0_c30, cell_r7_s58_0_l0_i0_c31, cell_r7_s58_0_l0_i0_c32, cell_r7_s58_0_l0_i0_c33, cell_r7_s58_0_l0_i0_c34, cell_r7_s58_0_l0_i0_c35, cell_r7_s58_0_l0_i0_c36, cell_r7_s58_0_l0_i0_c37, cell_r7_s58_0_l0_i0_c38, cell_r7_s58_0_l0_i0_c39, cell_r7_s58_0_l0_i0_c40, cell_r7_s58_0_l0_i0_c41, cell_r7_s58_0_l0_i0_c42, cell_r7_s58_0_l0_i0_c43, cell_r7_s58_0_l0_i0_c44, cell_r7_s58_0_l0_i0_c45]
private theorem cells_r7_s58_0_l0_i0_ok : cells_r7_s58_0_l0_i0.all (checkQuarticCellChainBoost 19 (1 / 2) (13 / 25) (some 668) (6669 / 10) 667 pddCtx_n2_19 hw_r7_s58_0_l0_i0 rpp_r7_s58_0_l0_i0) = true := by
  simp only [cells_r7_s58_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r7_s58_0_l0_i0_c0_ok, cell_r7_s58_0_l0_i0_c1_ok, cell_r7_s58_0_l0_i0_c2_ok, cell_r7_s58_0_l0_i0_c3_ok, cell_r7_s58_0_l0_i0_c4_ok, cell_r7_s58_0_l0_i0_c5_ok, cell_r7_s58_0_l0_i0_c6_ok, cell_r7_s58_0_l0_i0_c7_ok, cell_r7_s58_0_l0_i0_c8_ok, cell_r7_s58_0_l0_i0_c9_ok, cell_r7_s58_0_l0_i0_c10_ok, cell_r7_s58_0_l0_i0_c11_ok, cell_r7_s58_0_l0_i0_c12_ok, cell_r7_s58_0_l0_i0_c13_ok, cell_r7_s58_0_l0_i0_c14_ok, cell_r7_s58_0_l0_i0_c15_ok, cell_r7_s58_0_l0_i0_c16_ok, cell_r7_s58_0_l0_i0_c17_ok, cell_r7_s58_0_l0_i0_c18_ok, cell_r7_s58_0_l0_i0_c19_ok, cell_r7_s58_0_l0_i0_c20_ok, cell_r7_s58_0_l0_i0_c21_ok, cell_r7_s58_0_l0_i0_c22_ok, cell_r7_s58_0_l0_i0_c23_ok, cell_r7_s58_0_l0_i0_c24_ok, cell_r7_s58_0_l0_i0_c25_ok, cell_r7_s58_0_l0_i0_c26_ok, cell_r7_s58_0_l0_i0_c27_ok, cell_r7_s58_0_l0_i0_c28_ok, cell_r7_s58_0_l0_i0_c29_ok, cell_r7_s58_0_l0_i0_c30_ok, cell_r7_s58_0_l0_i0_c31_ok, cell_r7_s58_0_l0_i0_c32_ok, cell_r7_s58_0_l0_i0_c33_ok, cell_r7_s58_0_l0_i0_c34_ok, cell_r7_s58_0_l0_i0_c35_ok, cell_r7_s58_0_l0_i0_c36_ok, cell_r7_s58_0_l0_i0_c37_ok, cell_r7_s58_0_l0_i0_c38_ok, cell_r7_s58_0_l0_i0_c39_ok, cell_r7_s58_0_l0_i0_c40_ok, cell_r7_s58_0_l0_i0_c41_ok, cell_r7_s58_0_l0_i0_c42_ok, cell_r7_s58_0_l0_i0_c43_ok, cell_r7_s58_0_l0_i0_c44_ok, cell_r7_s58_0_l0_i0_c45_ok]
def iv_r7_s58_0_l0_i0 : WIntervalChainBoost := ⟨(1 / 2), (13 / 25), hw_r7_s58_0_l0_i0, rpp_r7_s58_0_l0_i0, cells_r7_s58_0_l0_i0, ov_r7_s58_0_l0_i0⟩
private theorem cov_r7_s58_0_l0_i0_ok : checkCapCoverBoost 19 14 capN2_19 iv_r7_s58_0_l0_i0 = true := by native_decide
private theorem iv_r7_s58_0_l0_i0_ok : checkWIntervalChainBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 none none pddCtx_n2_19 iv_r7_s58_0_l0_i0 = true :=
  checkWIntervalChainBoost_of_parts (by native_decide) hw_r7_s58_0_l0_i0_ok rpp_r7_s58_0_l0_i0_ok cov_r7_s58_0_l0_i0_ok cells_r7_s58_0_l0_i0_ok ov_r7_s58_0_l0_i0_ok
def cells_r7_s58_0_l0_i1 : List QuarticCellChainBoostCert := [cell_r7_s58_0_l0_i1_c0, cell_r7_s58_0_l0_i1_c1, cell_r7_s58_0_l0_i1_c2, cell_r7_s58_0_l0_i1_c3, cell_r7_s58_0_l0_i1_c4, cell_r7_s58_0_l0_i1_c5, cell_r7_s58_0_l0_i1_c6, cell_r7_s58_0_l0_i1_c7, cell_r7_s58_0_l0_i1_c8, cell_r7_s58_0_l0_i1_c9, cell_r7_s58_0_l0_i1_c10, cell_r7_s58_0_l0_i1_c11, cell_r7_s58_0_l0_i1_c12, cell_r7_s58_0_l0_i1_c13, cell_r7_s58_0_l0_i1_c14, cell_r7_s58_0_l0_i1_c15, cell_r7_s58_0_l0_i1_c16, cell_r7_s58_0_l0_i1_c17, cell_r7_s58_0_l0_i1_c18, cell_r7_s58_0_l0_i1_c19, cell_r7_s58_0_l0_i1_c20, cell_r7_s58_0_l0_i1_c21, cell_r7_s58_0_l0_i1_c22, cell_r7_s58_0_l0_i1_c23, cell_r7_s58_0_l0_i1_c24, cell_r7_s58_0_l0_i1_c25, cell_r7_s58_0_l0_i1_c26, cell_r7_s58_0_l0_i1_c27, cell_r7_s58_0_l0_i1_c28, cell_r7_s58_0_l0_i1_c29, cell_r7_s58_0_l0_i1_c30, cell_r7_s58_0_l0_i1_c31, cell_r7_s58_0_l0_i1_c32, cell_r7_s58_0_l0_i1_c33, cell_r7_s58_0_l0_i1_c34, cell_r7_s58_0_l0_i1_c35, cell_r7_s58_0_l0_i1_c36, cell_r7_s58_0_l0_i1_c37, cell_r7_s58_0_l0_i1_c38, cell_r7_s58_0_l0_i1_c39, cell_r7_s58_0_l0_i1_c40, cell_r7_s58_0_l0_i1_c41, cell_r7_s58_0_l0_i1_c42, cell_r7_s58_0_l0_i1_c43, cell_r7_s58_0_l0_i1_c44, cell_r7_s58_0_l0_i1_c45]
private theorem cells_r7_s58_0_l0_i1_ok : cells_r7_s58_0_l0_i1.all (checkQuarticCellChainBoost 19 (13 / 25) (27 / 50) (some 668) (6669 / 10) 667 pddCtx_n2_19 hw_r7_s58_0_l0_i1 rpp_r7_s58_0_l0_i1) = true := by
  simp only [cells_r7_s58_0_l0_i1, List.all_cons, List.all_nil, Bool.and_true, cell_r7_s58_0_l0_i1_c0_ok, cell_r7_s58_0_l0_i1_c1_ok, cell_r7_s58_0_l0_i1_c2_ok, cell_r7_s58_0_l0_i1_c3_ok, cell_r7_s58_0_l0_i1_c4_ok, cell_r7_s58_0_l0_i1_c5_ok, cell_r7_s58_0_l0_i1_c6_ok, cell_r7_s58_0_l0_i1_c7_ok, cell_r7_s58_0_l0_i1_c8_ok, cell_r7_s58_0_l0_i1_c9_ok, cell_r7_s58_0_l0_i1_c10_ok, cell_r7_s58_0_l0_i1_c11_ok, cell_r7_s58_0_l0_i1_c12_ok, cell_r7_s58_0_l0_i1_c13_ok, cell_r7_s58_0_l0_i1_c14_ok, cell_r7_s58_0_l0_i1_c15_ok, cell_r7_s58_0_l0_i1_c16_ok, cell_r7_s58_0_l0_i1_c17_ok, cell_r7_s58_0_l0_i1_c18_ok, cell_r7_s58_0_l0_i1_c19_ok, cell_r7_s58_0_l0_i1_c20_ok, cell_r7_s58_0_l0_i1_c21_ok, cell_r7_s58_0_l0_i1_c22_ok, cell_r7_s58_0_l0_i1_c23_ok, cell_r7_s58_0_l0_i1_c24_ok, cell_r7_s58_0_l0_i1_c25_ok, cell_r7_s58_0_l0_i1_c26_ok, cell_r7_s58_0_l0_i1_c27_ok, cell_r7_s58_0_l0_i1_c28_ok, cell_r7_s58_0_l0_i1_c29_ok, cell_r7_s58_0_l0_i1_c30_ok, cell_r7_s58_0_l0_i1_c31_ok, cell_r7_s58_0_l0_i1_c32_ok, cell_r7_s58_0_l0_i1_c33_ok, cell_r7_s58_0_l0_i1_c34_ok, cell_r7_s58_0_l0_i1_c35_ok, cell_r7_s58_0_l0_i1_c36_ok, cell_r7_s58_0_l0_i1_c37_ok, cell_r7_s58_0_l0_i1_c38_ok, cell_r7_s58_0_l0_i1_c39_ok, cell_r7_s58_0_l0_i1_c40_ok, cell_r7_s58_0_l0_i1_c41_ok, cell_r7_s58_0_l0_i1_c42_ok, cell_r7_s58_0_l0_i1_c43_ok, cell_r7_s58_0_l0_i1_c44_ok, cell_r7_s58_0_l0_i1_c45_ok]
def iv_r7_s58_0_l0_i1 : WIntervalChainBoost := ⟨(13 / 25), (27 / 50), hw_r7_s58_0_l0_i1, rpp_r7_s58_0_l0_i1, cells_r7_s58_0_l0_i1, ov_r7_s58_0_l0_i1⟩
private theorem cov_r7_s58_0_l0_i1_ok : checkCapCoverBoost 19 14 capN2_19 iv_r7_s58_0_l0_i1 = true := by native_decide
private theorem iv_r7_s58_0_l0_i1_ok : checkWIntervalChainBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 none none pddCtx_n2_19 iv_r7_s58_0_l0_i1 = true :=
  checkWIntervalChainBoost_of_parts (by native_decide) hw_r7_s58_0_l0_i1_ok rpp_r7_s58_0_l0_i1_ok cov_r7_s58_0_l0_i1_ok cells_r7_s58_0_l0_i1_ok ov_r7_s58_0_l0_i1_ok
def reg_r7_s58_0 : WRegionBoost := ⟨(1 / 2), (27 / 50), [iv_r7_s58_0_l0_i0, iv_r7_s58_0_l0_i1]⟩
private theorem sub_reg_r7_s58_0_ok : checkWSubCoverQ (1 / 2) (27 / 50) (reg_r7_s58_0.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_reg_r7_s58_0_ok : reg_r7_s58_0.chains.all (checkWIntervalChainBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 none none pddCtx_n2_19) = true := by
  simp only [reg_r7_s58_0, List.all_cons, List.all_nil, Bool.and_true, iv_r7_s58_0_l0_i0_ok, iv_r7_s58_0_l0_i1_ok]
private theorem reg_r7_s58_0_ok : checkWRegionBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 pddCtx_n2_19 reg_r7_s58_0 = true :=
  checkWRegionBoost_of_parts sub_reg_r7_s58_0_ok chs_reg_r7_s58_0_ok
def cells_r7_s58_1_l0_i0 : List QuarticCellChainBoostCert := [cell_r7_s58_1_l0_i0_c0, cell_r7_s58_1_l0_i0_c1, cell_r7_s58_1_l0_i0_c2, cell_r7_s58_1_l0_i0_c3, cell_r7_s58_1_l0_i0_c4, cell_r7_s58_1_l0_i0_c5, cell_r7_s58_1_l0_i0_c6, cell_r7_s58_1_l0_i0_c7, cell_r7_s58_1_l0_i0_c8, cell_r7_s58_1_l0_i0_c9, cell_r7_s58_1_l0_i0_c10, cell_r7_s58_1_l0_i0_c11, cell_r7_s58_1_l0_i0_c12, cell_r7_s58_1_l0_i0_c13, cell_r7_s58_1_l0_i0_c14, cell_r7_s58_1_l0_i0_c15, cell_r7_s58_1_l0_i0_c16, cell_r7_s58_1_l0_i0_c17, cell_r7_s58_1_l0_i0_c18, cell_r7_s58_1_l0_i0_c19, cell_r7_s58_1_l0_i0_c20, cell_r7_s58_1_l0_i0_c21, cell_r7_s58_1_l0_i0_c22, cell_r7_s58_1_l0_i0_c23, cell_r7_s58_1_l0_i0_c24, cell_r7_s58_1_l0_i0_c25, cell_r7_s58_1_l0_i0_c26, cell_r7_s58_1_l0_i0_c27, cell_r7_s58_1_l0_i0_c28, cell_r7_s58_1_l0_i0_c29, cell_r7_s58_1_l0_i0_c30, cell_r7_s58_1_l0_i0_c31, cell_r7_s58_1_l0_i0_c32, cell_r7_s58_1_l0_i0_c33, cell_r7_s58_1_l0_i0_c34, cell_r7_s58_1_l0_i0_c35, cell_r7_s58_1_l0_i0_c36, cell_r7_s58_1_l0_i0_c37, cell_r7_s58_1_l0_i0_c38, cell_r7_s58_1_l0_i0_c39, cell_r7_s58_1_l0_i0_c40, cell_r7_s58_1_l0_i0_c41, cell_r7_s58_1_l0_i0_c42, cell_r7_s58_1_l0_i0_c43, cell_r7_s58_1_l0_i0_c44, cell_r7_s58_1_l0_i0_c45]
private theorem cells_r7_s58_1_l0_i0_ok : cells_r7_s58_1_l0_i0.all (checkQuarticCellChainBoost 19 (27 / 50) (59 / 100) (some 668) (6669 / 10) 667 pddCtx_n2_19 hw_r7_s58_1_l0_i0 rpp_r7_s58_1_l0_i0) = true := by
  simp only [cells_r7_s58_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r7_s58_1_l0_i0_c0_ok, cell_r7_s58_1_l0_i0_c1_ok, cell_r7_s58_1_l0_i0_c2_ok, cell_r7_s58_1_l0_i0_c3_ok, cell_r7_s58_1_l0_i0_c4_ok, cell_r7_s58_1_l0_i0_c5_ok, cell_r7_s58_1_l0_i0_c6_ok, cell_r7_s58_1_l0_i0_c7_ok, cell_r7_s58_1_l0_i0_c8_ok, cell_r7_s58_1_l0_i0_c9_ok, cell_r7_s58_1_l0_i0_c10_ok, cell_r7_s58_1_l0_i0_c11_ok, cell_r7_s58_1_l0_i0_c12_ok, cell_r7_s58_1_l0_i0_c13_ok, cell_r7_s58_1_l0_i0_c14_ok, cell_r7_s58_1_l0_i0_c15_ok, cell_r7_s58_1_l0_i0_c16_ok, cell_r7_s58_1_l0_i0_c17_ok, cell_r7_s58_1_l0_i0_c18_ok, cell_r7_s58_1_l0_i0_c19_ok, cell_r7_s58_1_l0_i0_c20_ok, cell_r7_s58_1_l0_i0_c21_ok, cell_r7_s58_1_l0_i0_c22_ok, cell_r7_s58_1_l0_i0_c23_ok, cell_r7_s58_1_l0_i0_c24_ok, cell_r7_s58_1_l0_i0_c25_ok, cell_r7_s58_1_l0_i0_c26_ok, cell_r7_s58_1_l0_i0_c27_ok, cell_r7_s58_1_l0_i0_c28_ok, cell_r7_s58_1_l0_i0_c29_ok, cell_r7_s58_1_l0_i0_c30_ok, cell_r7_s58_1_l0_i0_c31_ok, cell_r7_s58_1_l0_i0_c32_ok, cell_r7_s58_1_l0_i0_c33_ok, cell_r7_s58_1_l0_i0_c34_ok, cell_r7_s58_1_l0_i0_c35_ok, cell_r7_s58_1_l0_i0_c36_ok, cell_r7_s58_1_l0_i0_c37_ok, cell_r7_s58_1_l0_i0_c38_ok, cell_r7_s58_1_l0_i0_c39_ok, cell_r7_s58_1_l0_i0_c40_ok, cell_r7_s58_1_l0_i0_c41_ok, cell_r7_s58_1_l0_i0_c42_ok, cell_r7_s58_1_l0_i0_c43_ok, cell_r7_s58_1_l0_i0_c44_ok, cell_r7_s58_1_l0_i0_c45_ok]
def iv_r7_s58_1_l0_i0 : WIntervalChainBoost := ⟨(27 / 50), (59 / 100), hw_r7_s58_1_l0_i0, rpp_r7_s58_1_l0_i0, cells_r7_s58_1_l0_i0, ov_r7_s58_1_l0_i0⟩
private theorem cov_r7_s58_1_l0_i0_ok : checkCapCoverBoost 19 14 capN2_19 iv_r7_s58_1_l0_i0 = true := by native_decide
private theorem iv_r7_s58_1_l0_i0_ok : checkWIntervalChainBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 none none pddCtx_n2_19 iv_r7_s58_1_l0_i0 = true :=
  checkWIntervalChainBoost_of_parts (by native_decide) hw_r7_s58_1_l0_i0_ok rpp_r7_s58_1_l0_i0_ok cov_r7_s58_1_l0_i0_ok cells_r7_s58_1_l0_i0_ok ov_r7_s58_1_l0_i0_ok
def reg_r7_s58_1 : WRegionBoost := ⟨(27 / 50), (59 / 100), [iv_r7_s58_1_l0_i0]⟩
private theorem sub_reg_r7_s58_1_ok : checkWSubCoverQ (27 / 50) (59 / 100) (reg_r7_s58_1.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_reg_r7_s58_1_ok : reg_r7_s58_1.chains.all (checkWIntervalChainBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 none none pddCtx_n2_19) = true := by
  simp only [reg_r7_s58_1, List.all_cons, List.all_nil, Bool.and_true, iv_r7_s58_1_l0_i0_ok]
private theorem reg_r7_s58_1_ok : checkWRegionBoost 19 14 capN2_19 (some 668) (6669 / 10) 667 pddCtx_n2_19 reg_r7_s58_1 = true :=
  checkWRegionBoost_of_parts sub_reg_r7_s58_1_ok chs_reg_r7_s58_1_ok
def shard_r7_s58 : BoostedShard := ⟨[reg_r7_s58_0, reg_r7_s58_1]⟩
theorem shard_r7_s58_ok : shard_r7_s58.check 19 14 capN2_19 (some 668) (6669 / 10) 667 pddCtx_n2_19 = true := by
  simp only [BoostedShard.check, shard_r7_s58, List.all_cons, List.all_nil, Bool.and_true, reg_r7_s58_0_ok, reg_r7_s58_1_ok]

end LonelyRunner.StagedCellsN2Delta20
