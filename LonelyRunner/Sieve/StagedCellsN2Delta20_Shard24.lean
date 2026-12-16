
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_Head
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C00
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C01
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C02
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C03
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C04
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C05
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C06
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C07
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C08
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C09
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C10
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C11
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C12
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C13
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C14
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C15
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C16
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C17
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C18
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C19
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C20
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C21
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C22
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C23
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C24
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C25
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C26
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C27
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C28
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C29
import LonelyRunner.Sieve.StagedCellsN2Delta20_Shard24_C30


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

def cells_r4_s24_0_l0_i0 : List QuarticCellChainBoostCert := [cell_r4_s24_0_l0_i0_c0, cell_r4_s24_0_l0_i0_c1, cell_r4_s24_0_l0_i0_c2, cell_r4_s24_0_l0_i0_c3, cell_r4_s24_0_l0_i0_c4, cell_r4_s24_0_l0_i0_c5, cell_r4_s24_0_l0_i0_c6, cell_r4_s24_0_l0_i0_c7, cell_r4_s24_0_l0_i0_c8, cell_r4_s24_0_l0_i0_c9, cell_r4_s24_0_l0_i0_c10, cell_r4_s24_0_l0_i0_c11, cell_r4_s24_0_l0_i0_c12, cell_r4_s24_0_l0_i0_c13, cell_r4_s24_0_l0_i0_c14, cell_r4_s24_0_l0_i0_c15, cell_r4_s24_0_l0_i0_c16, cell_r4_s24_0_l0_i0_c17, cell_r4_s24_0_l0_i0_c18, cell_r4_s24_0_l0_i0_c19, cell_r4_s24_0_l0_i0_c20, cell_r4_s24_0_l0_i0_c21, cell_r4_s24_0_l0_i0_c22, cell_r4_s24_0_l0_i0_c23, cell_r4_s24_0_l0_i0_c24, cell_r4_s24_0_l0_i0_c25, cell_r4_s24_0_l0_i0_c26, cell_r4_s24_0_l0_i0_c27, cell_r4_s24_0_l0_i0_c28, cell_r4_s24_0_l0_i0_c29, cell_r4_s24_0_l0_i0_c30, cell_r4_s24_0_l0_i0_c31, cell_r4_s24_0_l0_i0_c32, cell_r4_s24_0_l0_i0_c33, cell_r4_s24_0_l0_i0_c34, cell_r4_s24_0_l0_i0_c35, cell_r4_s24_0_l0_i0_c36, cell_r4_s24_0_l0_i0_c37, cell_r4_s24_0_l0_i0_c38, cell_r4_s24_0_l0_i0_c39, cell_r4_s24_0_l0_i0_c40, cell_r4_s24_0_l0_i0_c41, cell_r4_s24_0_l0_i0_c42, cell_r4_s24_0_l0_i0_c43, cell_r4_s24_0_l0_i0_c44, cell_r4_s24_0_l0_i0_c45]
private theorem cells_r4_s24_0_l0_i0_ok : cells_r4_s24_0_l0_i0.all (checkQuarticCellChainBoost 19 (1 / 2) (5 / 8) (some 710) (6799 / 10) 680 pddCtx_n2_19 hw_r4_s24_0_l0_i0 rpp_r4_s24_0_l0_i0) = true := by
  simp only [cells_r4_s24_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r4_s24_0_l0_i0_c0_ok, cell_r4_s24_0_l0_i0_c1_ok, cell_r4_s24_0_l0_i0_c2_ok, cell_r4_s24_0_l0_i0_c3_ok, cell_r4_s24_0_l0_i0_c4_ok, cell_r4_s24_0_l0_i0_c5_ok, cell_r4_s24_0_l0_i0_c6_ok, cell_r4_s24_0_l0_i0_c7_ok, cell_r4_s24_0_l0_i0_c8_ok, cell_r4_s24_0_l0_i0_c9_ok, cell_r4_s24_0_l0_i0_c10_ok, cell_r4_s24_0_l0_i0_c11_ok, cell_r4_s24_0_l0_i0_c12_ok, cell_r4_s24_0_l0_i0_c13_ok, cell_r4_s24_0_l0_i0_c14_ok, cell_r4_s24_0_l0_i0_c15_ok, cell_r4_s24_0_l0_i0_c16_ok, cell_r4_s24_0_l0_i0_c17_ok, cell_r4_s24_0_l0_i0_c18_ok, cell_r4_s24_0_l0_i0_c19_ok, cell_r4_s24_0_l0_i0_c20_ok, cell_r4_s24_0_l0_i0_c21_ok, cell_r4_s24_0_l0_i0_c22_ok, cell_r4_s24_0_l0_i0_c23_ok, cell_r4_s24_0_l0_i0_c24_ok, cell_r4_s24_0_l0_i0_c25_ok, cell_r4_s24_0_l0_i0_c26_ok, cell_r4_s24_0_l0_i0_c27_ok, cell_r4_s24_0_l0_i0_c28_ok, cell_r4_s24_0_l0_i0_c29_ok, cell_r4_s24_0_l0_i0_c30_ok, cell_r4_s24_0_l0_i0_c31_ok, cell_r4_s24_0_l0_i0_c32_ok, cell_r4_s24_0_l0_i0_c33_ok, cell_r4_s24_0_l0_i0_c34_ok, cell_r4_s24_0_l0_i0_c35_ok, cell_r4_s24_0_l0_i0_c36_ok, cell_r4_s24_0_l0_i0_c37_ok, cell_r4_s24_0_l0_i0_c38_ok, cell_r4_s24_0_l0_i0_c39_ok, cell_r4_s24_0_l0_i0_c40_ok, cell_r4_s24_0_l0_i0_c41_ok, cell_r4_s24_0_l0_i0_c42_ok, cell_r4_s24_0_l0_i0_c43_ok, cell_r4_s24_0_l0_i0_c44_ok, cell_r4_s24_0_l0_i0_c45_ok]
def iv_r4_s24_0_l0_i0 : WIntervalChainBoost := ⟨(1 / 2), (5 / 8), hw_r4_s24_0_l0_i0, rpp_r4_s24_0_l0_i0, cells_r4_s24_0_l0_i0, ov_r4_s24_0_l0_i0⟩
private theorem cov_r4_s24_0_l0_i0_ok : checkCapCoverBoost 19 14 capN2_19 iv_r4_s24_0_l0_i0 = true := by native_decide
private theorem iv_r4_s24_0_l0_i0_ok : checkWIntervalChainBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 none none pddCtx_n2_19 iv_r4_s24_0_l0_i0 = true :=
  checkWIntervalChainBoost_of_parts (by native_decide) hw_r4_s24_0_l0_i0_ok rpp_r4_s24_0_l0_i0_ok cov_r4_s24_0_l0_i0_ok cells_r4_s24_0_l0_i0_ok ov_r4_s24_0_l0_i0_ok
def reg_r4_s24_0 : WRegionBoost := ⟨(1 / 2), (5 / 8), [iv_r4_s24_0_l0_i0]⟩
private theorem sub_reg_r4_s24_0_ok : checkWSubCoverQ (1 / 2) (5 / 8) (reg_r4_s24_0.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_reg_r4_s24_0_ok : reg_r4_s24_0.chains.all (checkWIntervalChainBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 none none pddCtx_n2_19) = true := by
  simp only [reg_r4_s24_0, List.all_cons, List.all_nil, Bool.and_true, iv_r4_s24_0_l0_i0_ok]
private theorem reg_r4_s24_0_ok : checkWRegionBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 pddCtx_n2_19 reg_r4_s24_0 = true :=
  checkWRegionBoost_of_parts sub_reg_r4_s24_0_ok chs_reg_r4_s24_0_ok
def cells_r4_s24_1_l0_i0 : List QuarticCellChainBoostCert := [cell_r4_s24_1_l0_i0_c0, cell_r4_s24_1_l0_i0_c1, cell_r4_s24_1_l0_i0_c2, cell_r4_s24_1_l0_i0_c3, cell_r4_s24_1_l0_i0_c4, cell_r4_s24_1_l0_i0_c5, cell_r4_s24_1_l0_i0_c6, cell_r4_s24_1_l0_i0_c7, cell_r4_s24_1_l0_i0_c8, cell_r4_s24_1_l0_i0_c9, cell_r4_s24_1_l0_i0_c10, cell_r4_s24_1_l0_i0_c11, cell_r4_s24_1_l0_i0_c12, cell_r4_s24_1_l0_i0_c13, cell_r4_s24_1_l0_i0_c14, cell_r4_s24_1_l0_i0_c15, cell_r4_s24_1_l0_i0_c16, cell_r4_s24_1_l0_i0_c17, cell_r4_s24_1_l0_i0_c18, cell_r4_s24_1_l0_i0_c19, cell_r4_s24_1_l0_i0_c20, cell_r4_s24_1_l0_i0_c21, cell_r4_s24_1_l0_i0_c22, cell_r4_s24_1_l0_i0_c23, cell_r4_s24_1_l0_i0_c24, cell_r4_s24_1_l0_i0_c25, cell_r4_s24_1_l0_i0_c26, cell_r4_s24_1_l0_i0_c27, cell_r4_s24_1_l0_i0_c28, cell_r4_s24_1_l0_i0_c29, cell_r4_s24_1_l0_i0_c30, cell_r4_s24_1_l0_i0_c31, cell_r4_s24_1_l0_i0_c32, cell_r4_s24_1_l0_i0_c33, cell_r4_s24_1_l0_i0_c34, cell_r4_s24_1_l0_i0_c35, cell_r4_s24_1_l0_i0_c36, cell_r4_s24_1_l0_i0_c37, cell_r4_s24_1_l0_i0_c38, cell_r4_s24_1_l0_i0_c39, cell_r4_s24_1_l0_i0_c40, cell_r4_s24_1_l0_i0_c41, cell_r4_s24_1_l0_i0_c42, cell_r4_s24_1_l0_i0_c43, cell_r4_s24_1_l0_i0_c44, cell_r4_s24_1_l0_i0_c45]
private theorem cells_r4_s24_1_l0_i0_ok : cells_r4_s24_1_l0_i0.all (checkQuarticCellChainBoost 19 (5 / 8) (3 / 4) (some 710) (6799 / 10) 680 pddCtx_n2_19 hw_r4_s24_1_l0_i0 rpp_r4_s24_1_l0_i0) = true := by
  simp only [cells_r4_s24_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r4_s24_1_l0_i0_c0_ok, cell_r4_s24_1_l0_i0_c1_ok, cell_r4_s24_1_l0_i0_c2_ok, cell_r4_s24_1_l0_i0_c3_ok, cell_r4_s24_1_l0_i0_c4_ok, cell_r4_s24_1_l0_i0_c5_ok, cell_r4_s24_1_l0_i0_c6_ok, cell_r4_s24_1_l0_i0_c7_ok, cell_r4_s24_1_l0_i0_c8_ok, cell_r4_s24_1_l0_i0_c9_ok, cell_r4_s24_1_l0_i0_c10_ok, cell_r4_s24_1_l0_i0_c11_ok, cell_r4_s24_1_l0_i0_c12_ok, cell_r4_s24_1_l0_i0_c13_ok, cell_r4_s24_1_l0_i0_c14_ok, cell_r4_s24_1_l0_i0_c15_ok, cell_r4_s24_1_l0_i0_c16_ok, cell_r4_s24_1_l0_i0_c17_ok, cell_r4_s24_1_l0_i0_c18_ok, cell_r4_s24_1_l0_i0_c19_ok, cell_r4_s24_1_l0_i0_c20_ok, cell_r4_s24_1_l0_i0_c21_ok, cell_r4_s24_1_l0_i0_c22_ok, cell_r4_s24_1_l0_i0_c23_ok, cell_r4_s24_1_l0_i0_c24_ok, cell_r4_s24_1_l0_i0_c25_ok, cell_r4_s24_1_l0_i0_c26_ok, cell_r4_s24_1_l0_i0_c27_ok, cell_r4_s24_1_l0_i0_c28_ok, cell_r4_s24_1_l0_i0_c29_ok, cell_r4_s24_1_l0_i0_c30_ok, cell_r4_s24_1_l0_i0_c31_ok, cell_r4_s24_1_l0_i0_c32_ok, cell_r4_s24_1_l0_i0_c33_ok, cell_r4_s24_1_l0_i0_c34_ok, cell_r4_s24_1_l0_i0_c35_ok, cell_r4_s24_1_l0_i0_c36_ok, cell_r4_s24_1_l0_i0_c37_ok, cell_r4_s24_1_l0_i0_c38_ok, cell_r4_s24_1_l0_i0_c39_ok, cell_r4_s24_1_l0_i0_c40_ok, cell_r4_s24_1_l0_i0_c41_ok, cell_r4_s24_1_l0_i0_c42_ok, cell_r4_s24_1_l0_i0_c43_ok, cell_r4_s24_1_l0_i0_c44_ok, cell_r4_s24_1_l0_i0_c45_ok]
def iv_r4_s24_1_l0_i0 : WIntervalChainBoost := ⟨(5 / 8), (3 / 4), hw_r4_s24_1_l0_i0, rpp_r4_s24_1_l0_i0, cells_r4_s24_1_l0_i0, ov_r4_s24_1_l0_i0⟩
private theorem cov_r4_s24_1_l0_i0_ok : checkCapCoverBoost 19 14 capN2_19 iv_r4_s24_1_l0_i0 = true := by native_decide
private theorem iv_r4_s24_1_l0_i0_ok : checkWIntervalChainBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 none none pddCtx_n2_19 iv_r4_s24_1_l0_i0 = true :=
  checkWIntervalChainBoost_of_parts (by native_decide) hw_r4_s24_1_l0_i0_ok rpp_r4_s24_1_l0_i0_ok cov_r4_s24_1_l0_i0_ok cells_r4_s24_1_l0_i0_ok ov_r4_s24_1_l0_i0_ok
def reg_r4_s24_1 : WRegionBoost := ⟨(5 / 8), (3 / 4), [iv_r4_s24_1_l0_i0]⟩
private theorem sub_reg_r4_s24_1_ok : checkWSubCoverQ (5 / 8) (3 / 4) (reg_r4_s24_1.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_reg_r4_s24_1_ok : reg_r4_s24_1.chains.all (checkWIntervalChainBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 none none pddCtx_n2_19) = true := by
  simp only [reg_r4_s24_1, List.all_cons, List.all_nil, Bool.and_true, iv_r4_s24_1_l0_i0_ok]
private theorem reg_r4_s24_1_ok : checkWRegionBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 pddCtx_n2_19 reg_r4_s24_1 = true :=
  checkWRegionBoost_of_parts sub_reg_r4_s24_1_ok chs_reg_r4_s24_1_ok
def cells_r4_s24_2_l0_i0 : List QuarticCellChainBoostCert := [cell_r4_s24_2_l0_i0_c0, cell_r4_s24_2_l0_i0_c1, cell_r4_s24_2_l0_i0_c2, cell_r4_s24_2_l0_i0_c3, cell_r4_s24_2_l0_i0_c4, cell_r4_s24_2_l0_i0_c5, cell_r4_s24_2_l0_i0_c6, cell_r4_s24_2_l0_i0_c7, cell_r4_s24_2_l0_i0_c8, cell_r4_s24_2_l0_i0_c9, cell_r4_s24_2_l0_i0_c10, cell_r4_s24_2_l0_i0_c11, cell_r4_s24_2_l0_i0_c12, cell_r4_s24_2_l0_i0_c13, cell_r4_s24_2_l0_i0_c14, cell_r4_s24_2_l0_i0_c15, cell_r4_s24_2_l0_i0_c16, cell_r4_s24_2_l0_i0_c17, cell_r4_s24_2_l0_i0_c18, cell_r4_s24_2_l0_i0_c19, cell_r4_s24_2_l0_i0_c20, cell_r4_s24_2_l0_i0_c21, cell_r4_s24_2_l0_i0_c22, cell_r4_s24_2_l0_i0_c23, cell_r4_s24_2_l0_i0_c24, cell_r4_s24_2_l0_i0_c25, cell_r4_s24_2_l0_i0_c26, cell_r4_s24_2_l0_i0_c27, cell_r4_s24_2_l0_i0_c28, cell_r4_s24_2_l0_i0_c29, cell_r4_s24_2_l0_i0_c30, cell_r4_s24_2_l0_i0_c31, cell_r4_s24_2_l0_i0_c32, cell_r4_s24_2_l0_i0_c33, cell_r4_s24_2_l0_i0_c34, cell_r4_s24_2_l0_i0_c35, cell_r4_s24_2_l0_i0_c36, cell_r4_s24_2_l0_i0_c37, cell_r4_s24_2_l0_i0_c38, cell_r4_s24_2_l0_i0_c39, cell_r4_s24_2_l0_i0_c40, cell_r4_s24_2_l0_i0_c41, cell_r4_s24_2_l0_i0_c42, cell_r4_s24_2_l0_i0_c43, cell_r4_s24_2_l0_i0_c44, cell_r4_s24_2_l0_i0_c45]
private theorem cells_r4_s24_2_l0_i0_ok : cells_r4_s24_2_l0_i0.all (checkQuarticCellChainBoost 19 (3 / 4) (22 / 25) (some 710) (6799 / 10) 680 pddCtx_n2_19 hw_r4_s24_2_l0_i0 rpp_r4_s24_2_l0_i0) = true := by
  simp only [cells_r4_s24_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r4_s24_2_l0_i0_c0_ok, cell_r4_s24_2_l0_i0_c1_ok, cell_r4_s24_2_l0_i0_c2_ok, cell_r4_s24_2_l0_i0_c3_ok, cell_r4_s24_2_l0_i0_c4_ok, cell_r4_s24_2_l0_i0_c5_ok, cell_r4_s24_2_l0_i0_c6_ok, cell_r4_s24_2_l0_i0_c7_ok, cell_r4_s24_2_l0_i0_c8_ok, cell_r4_s24_2_l0_i0_c9_ok, cell_r4_s24_2_l0_i0_c10_ok, cell_r4_s24_2_l0_i0_c11_ok, cell_r4_s24_2_l0_i0_c12_ok, cell_r4_s24_2_l0_i0_c13_ok, cell_r4_s24_2_l0_i0_c14_ok, cell_r4_s24_2_l0_i0_c15_ok, cell_r4_s24_2_l0_i0_c16_ok, cell_r4_s24_2_l0_i0_c17_ok, cell_r4_s24_2_l0_i0_c18_ok, cell_r4_s24_2_l0_i0_c19_ok, cell_r4_s24_2_l0_i0_c20_ok, cell_r4_s24_2_l0_i0_c21_ok, cell_r4_s24_2_l0_i0_c22_ok, cell_r4_s24_2_l0_i0_c23_ok, cell_r4_s24_2_l0_i0_c24_ok, cell_r4_s24_2_l0_i0_c25_ok, cell_r4_s24_2_l0_i0_c26_ok, cell_r4_s24_2_l0_i0_c27_ok, cell_r4_s24_2_l0_i0_c28_ok, cell_r4_s24_2_l0_i0_c29_ok, cell_r4_s24_2_l0_i0_c30_ok, cell_r4_s24_2_l0_i0_c31_ok, cell_r4_s24_2_l0_i0_c32_ok, cell_r4_s24_2_l0_i0_c33_ok, cell_r4_s24_2_l0_i0_c34_ok, cell_r4_s24_2_l0_i0_c35_ok, cell_r4_s24_2_l0_i0_c36_ok, cell_r4_s24_2_l0_i0_c37_ok, cell_r4_s24_2_l0_i0_c38_ok, cell_r4_s24_2_l0_i0_c39_ok, cell_r4_s24_2_l0_i0_c40_ok, cell_r4_s24_2_l0_i0_c41_ok, cell_r4_s24_2_l0_i0_c42_ok, cell_r4_s24_2_l0_i0_c43_ok, cell_r4_s24_2_l0_i0_c44_ok, cell_r4_s24_2_l0_i0_c45_ok]
def iv_r4_s24_2_l0_i0 : WIntervalChainBoost := ⟨(3 / 4), (22 / 25), hw_r4_s24_2_l0_i0, rpp_r4_s24_2_l0_i0, cells_r4_s24_2_l0_i0, ov_r4_s24_2_l0_i0⟩
private theorem cov_r4_s24_2_l0_i0_ok : checkCapCoverBoost 19 14 capN2_19 iv_r4_s24_2_l0_i0 = true := by native_decide
private theorem iv_r4_s24_2_l0_i0_ok : checkWIntervalChainBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 none none pddCtx_n2_19 iv_r4_s24_2_l0_i0 = true :=
  checkWIntervalChainBoost_of_parts (by native_decide) hw_r4_s24_2_l0_i0_ok rpp_r4_s24_2_l0_i0_ok cov_r4_s24_2_l0_i0_ok cells_r4_s24_2_l0_i0_ok ov_r4_s24_2_l0_i0_ok
def reg_r4_s24_2 : WRegionBoost := ⟨(3 / 4), (22 / 25), [iv_r4_s24_2_l0_i0]⟩
private theorem sub_reg_r4_s24_2_ok : checkWSubCoverQ (3 / 4) (22 / 25) (reg_r4_s24_2.chains.map fun iv => (iv.lo, iv.hi)) = true := by native_decide
private theorem chs_reg_r4_s24_2_ok : reg_r4_s24_2.chains.all (checkWIntervalChainBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 none none pddCtx_n2_19) = true := by
  simp only [reg_r4_s24_2, List.all_cons, List.all_nil, Bool.and_true, iv_r4_s24_2_l0_i0_ok]
private theorem reg_r4_s24_2_ok : checkWRegionBoost 19 14 capN2_19 (some 710) (6799 / 10) 680 pddCtx_n2_19 reg_r4_s24_2 = true :=
  checkWRegionBoost_of_parts sub_reg_r4_s24_2_ok chs_reg_r4_s24_2_ok
def shard_r4_s24 : BoostedShard := ⟨[reg_r4_s24_0, reg_r4_s24_1, reg_r4_s24_2]⟩
theorem shard_r4_s24_ok : shard_r4_s24.check 19 14 capN2_19 (some 710) (6799 / 10) 680 pddCtx_n2_19 = true := by
  simp only [BoostedShard.check, shard_r4_s24, List.all_cons, List.all_nil, Bool.and_true, reg_r4_s24_0_ok, reg_r4_s24_1_ok, reg_r4_s24_2_ok]

end LonelyRunner.StagedCellsN2Delta20
