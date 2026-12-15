module

public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16_Head
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16_C00
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16_C01
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16_C02
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16_C03
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16_C04

@[expose] public section

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def cells_r3_s16_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r3_s16_0_l0_i0_c0, cell_r3_s16_0_l0_i0_c1, cell_r3_s16_0_l0_i0_c2, cell_r3_s16_0_l0_i0_c3, cell_r3_s16_0_l0_i0_c4, cell_r3_s16_0_l0_i0_c5, cell_r3_s16_0_l0_i0_c6, cell_r3_s16_0_l0_i0_c7, cell_r3_s16_0_l0_i0_c8, cell_r3_s16_0_l0_i0_c9, cell_r3_s16_0_l0_i0_c10, cell_r3_s16_0_l0_i0_c11, cell_r3_s16_0_l0_i0_c12, cell_r3_s16_0_l0_i0_c13, cell_r3_s16_0_l0_i0_c14, cell_r3_s16_0_l0_i0_c15, cell_r3_s16_0_l0_i0_c16, cell_r3_s16_0_l0_i0_c17, cell_r3_s16_0_l0_i0_c18]
private theorem cells_r3_s16_0_l0_i0_ok : cells_r3_s16_0_l0_i0.all (checkQuarticCellChainN2 17 (19 / 20) 1 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s16_0_l0_i0 rpp_r3_s16_0_l0_i0) = true := by
  simp only [cells_r3_s16_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s16_0_l0_i0_c0_ok, cell_r3_s16_0_l0_i0_c1_ok, cell_r3_s16_0_l0_i0_c2_ok, cell_r3_s16_0_l0_i0_c3_ok, cell_r3_s16_0_l0_i0_c4_ok, cell_r3_s16_0_l0_i0_c5_ok, cell_r3_s16_0_l0_i0_c6_ok, cell_r3_s16_0_l0_i0_c7_ok, cell_r3_s16_0_l0_i0_c8_ok, cell_r3_s16_0_l0_i0_c9_ok, cell_r3_s16_0_l0_i0_c10_ok, cell_r3_s16_0_l0_i0_c11_ok, cell_r3_s16_0_l0_i0_c12_ok, cell_r3_s16_0_l0_i0_c13_ok, cell_r3_s16_0_l0_i0_c14_ok, cell_r3_s16_0_l0_i0_c15_ok, cell_r3_s16_0_l0_i0_c16_ok, cell_r3_s16_0_l0_i0_c17_ok, cell_r3_s16_0_l0_i0_c18_ok]
def iv_r3_s16_0_l0_i0 : WIntervalChainN2 := ⟨(19 / 20), 1, hw_r3_s16_0_l0_i0, rpp_r3_s16_0_l0_i0, cells_r3_s16_0_l0_i0, ov_r3_s16_0_l0_i0⟩
private theorem cov_r3_s16_0_l0_i0_ok : checkCapCoverN2 17 13 capN2_17 iv_r3_s16_0_l0_i0 = true := by decide +kernel
private theorem iv_r3_s16_0_l0_i0_ok : checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 iv_r3_s16_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s16_0_l0_i0_ok rpp_r3_s16_0_l0_i0_ok cov_r3_s16_0_l0_i0_ok cells_r3_s16_0_l0_i0_ok ov_r3_s16_0_l0_i0_ok
def lay_r3_s16_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r3_s16_0_l0_i0]⟩
private theorem sub_r3_s16_0_l0_ok : checkWSubCoverQ (19 / 20) (effRegHi 1 none) (lay_r3_s16_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r3_s16_0_l0_ok : lay_r3_s16_0_l0.chains.all (checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17) = true := by
  simp only [lay_r3_s16_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r3_s16_0_l0_i0_ok]
def reg_r3_s16_0 : WRegionN2 := ⟨(19 / 20), 1, [lay_r3_s16_0_l0]⟩
private theorem tail_reg_r3_s16_0_0_ok : checkWTailLayersN2 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 (19 / 20) 1 none [] [lay_r3_s16_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r3_s16_0_l0_ok chs_r3_s16_0_l0_ok
private theorem reg_r3_s16_0_ok : checkWRegionN2 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 reg_r3_s16_0 = true := tail_reg_r3_s16_0_0_ok
def cells_r3_s16_1_l0_i0 : List QuarticCellChainN2Cert := [cell_r3_s16_1_l0_i0_c0, cell_r3_s16_1_l0_i0_c1, cell_r3_s16_1_l0_i0_c2, cell_r3_s16_1_l0_i0_c3, cell_r3_s16_1_l0_i0_c4, cell_r3_s16_1_l0_i0_c5, cell_r3_s16_1_l0_i0_c6, cell_r3_s16_1_l0_i0_c7, cell_r3_s16_1_l0_i0_c8, cell_r3_s16_1_l0_i0_c9, cell_r3_s16_1_l0_i0_c10, cell_r3_s16_1_l0_i0_c11, cell_r3_s16_1_l0_i0_c12, cell_r3_s16_1_l0_i0_c13, cell_r3_s16_1_l0_i0_c14, cell_r3_s16_1_l0_i0_c15, cell_r3_s16_1_l0_i0_c16, cell_r3_s16_1_l0_i0_c17, cell_r3_s16_1_l0_i0_c18, cell_r3_s16_1_l0_i0_c19, cell_r3_s16_1_l0_i0_c20, cell_r3_s16_1_l0_i0_c21, cell_r3_s16_1_l0_i0_c22]
private theorem cells_r3_s16_1_l0_i0_ok : cells_r3_s16_1_l0_i0.all (checkQuarticCellChainN2 17 1 (21 / 20) (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s16_1_l0_i0 rpp_r3_s16_1_l0_i0) = true := by
  simp only [cells_r3_s16_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s16_1_l0_i0_c0_ok, cell_r3_s16_1_l0_i0_c1_ok, cell_r3_s16_1_l0_i0_c2_ok, cell_r3_s16_1_l0_i0_c3_ok, cell_r3_s16_1_l0_i0_c4_ok, cell_r3_s16_1_l0_i0_c5_ok, cell_r3_s16_1_l0_i0_c6_ok, cell_r3_s16_1_l0_i0_c7_ok, cell_r3_s16_1_l0_i0_c8_ok, cell_r3_s16_1_l0_i0_c9_ok, cell_r3_s16_1_l0_i0_c10_ok, cell_r3_s16_1_l0_i0_c11_ok, cell_r3_s16_1_l0_i0_c12_ok, cell_r3_s16_1_l0_i0_c13_ok, cell_r3_s16_1_l0_i0_c14_ok, cell_r3_s16_1_l0_i0_c15_ok, cell_r3_s16_1_l0_i0_c16_ok, cell_r3_s16_1_l0_i0_c17_ok, cell_r3_s16_1_l0_i0_c18_ok, cell_r3_s16_1_l0_i0_c19_ok, cell_r3_s16_1_l0_i0_c20_ok, cell_r3_s16_1_l0_i0_c21_ok, cell_r3_s16_1_l0_i0_c22_ok]
def iv_r3_s16_1_l0_i0 : WIntervalChainN2 := ⟨1, (21 / 20), hw_r3_s16_1_l0_i0, rpp_r3_s16_1_l0_i0, cells_r3_s16_1_l0_i0, ov_r3_s16_1_l0_i0⟩
private theorem cov_r3_s16_1_l0_i0_ok : checkCapCoverN2 17 13 capN2_17 iv_r3_s16_1_l0_i0 = true := by decide +kernel
private theorem iv_r3_s16_1_l0_i0_ok : checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 iv_r3_s16_1_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s16_1_l0_i0_ok rpp_r3_s16_1_l0_i0_ok cov_r3_s16_1_l0_i0_ok cells_r3_s16_1_l0_i0_ok ov_r3_s16_1_l0_i0_ok
def lay_r3_s16_1_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r3_s16_1_l0_i0]⟩
private theorem sub_r3_s16_1_l0_ok : checkWSubCoverQ 1 (effRegHi (21 / 20) none) (lay_r3_s16_1_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r3_s16_1_l0_ok : lay_r3_s16_1_l0.chains.all (checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17) = true := by
  simp only [lay_r3_s16_1_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r3_s16_1_l0_i0_ok]
def reg_r3_s16_1 : WRegionN2 := ⟨1, (21 / 20), [lay_r3_s16_1_l0]⟩
private theorem tail_reg_r3_s16_1_0_ok : checkWTailLayersN2 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 1 (21 / 20) none [] [lay_r3_s16_1_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r3_s16_1_l0_ok chs_r3_s16_1_l0_ok
private theorem reg_r3_s16_1_ok : checkWRegionN2 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 reg_r3_s16_1 = true := tail_reg_r3_s16_1_0_ok
def shard_r3_s16 : N2Shard := ⟨[reg_r3_s16_0, reg_r3_s16_1]⟩
theorem shard_r3_s16_ok : shard_r3_s16.check 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 = true := by
  simp only [N2Shard.check, shard_r3_s16, List.all_cons, List.all_nil, Bool.and_true, reg_r3_s16_0_ok, reg_r3_s16_1_ok]

end LonelyRunner.StagedCellsN2Delta18
