module

public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_Head
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_C00
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_C01
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_C02
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_C03
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_C04
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11_C05

@[expose] public section

namespace LonelyRunner.StagedCellsN2Delta19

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

def cells_r3_s11_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r3_s11_0_l0_i0_c0, cell_r3_s11_0_l0_i0_c1, cell_r3_s11_0_l0_i0_c2, cell_r3_s11_0_l0_i0_c3, cell_r3_s11_0_l0_i0_c4, cell_r3_s11_0_l0_i0_c5, cell_r3_s11_0_l0_i0_c6, cell_r3_s11_0_l0_i0_c7, cell_r3_s11_0_l0_i0_c8]
private theorem cells_r3_s11_0_l0_i0_ok : cells_r3_s11_0_l0_i0.all (checkQuarticCellChainN2 18 (21 / 20) (23 / 20) (some 592) (5719 / 10) 572 none [] pddCtx_n2_18 hw_r3_s11_0_l0_i0 rpp_r3_s11_0_l0_i0) = true := by
  simp only [cells_r3_s11_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s11_0_l0_i0_c0_ok, cell_r3_s11_0_l0_i0_c1_ok, cell_r3_s11_0_l0_i0_c2_ok, cell_r3_s11_0_l0_i0_c3_ok, cell_r3_s11_0_l0_i0_c4_ok, cell_r3_s11_0_l0_i0_c5_ok, cell_r3_s11_0_l0_i0_c6_ok, cell_r3_s11_0_l0_i0_c7_ok, cell_r3_s11_0_l0_i0_c8_ok]
def iv_r3_s11_0_l0_i0 : WIntervalChainN2 := ⟨(21 / 20), (23 / 20), hw_r3_s11_0_l0_i0, rpp_r3_s11_0_l0_i0, cells_r3_s11_0_l0_i0, ov_r3_s11_0_l0_i0⟩
private theorem cov_r3_s11_0_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r3_s11_0_l0_i0 = true := by decide +kernel
private theorem iv_r3_s11_0_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 592) (5719 / 10) 572 none [] pddCtx_n2_18 iv_r3_s11_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s11_0_l0_i0_ok rpp_r3_s11_0_l0_i0_ok cov_r3_s11_0_l0_i0_ok cells_r3_s11_0_l0_i0_ok ov_r3_s11_0_l0_i0_ok
def lay_r3_s11_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r3_s11_0_l0_i0]⟩
private theorem sub_r3_s11_0_l0_ok : checkWSubCoverQ (21 / 20) (effRegHi (23 / 20) none) (lay_r3_s11_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r3_s11_0_l0_ok : lay_r3_s11_0_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 592) (5719 / 10) 572 none [] pddCtx_n2_18) = true := by
  simp only [lay_r3_s11_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r3_s11_0_l0_i0_ok]
def reg_r3_s11_0 : WRegionN2 := ⟨(21 / 20), (23 / 20), [lay_r3_s11_0_l0]⟩
private theorem tail_reg_r3_s11_0_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 592) (5719 / 10) 572 pddCtx_n2_18 (21 / 20) (23 / 20) none [] [lay_r3_s11_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r3_s11_0_l0_ok chs_r3_s11_0_l0_ok
private theorem reg_r3_s11_0_ok : checkWRegionN2 18 13 capN2_18 (some 592) (5719 / 10) 572 pddCtx_n2_18 reg_r3_s11_0 = true := tail_reg_r3_s11_0_0_ok
def cells_r3_s11_1_l0_i0 : List QuarticCellChainN2Cert := [cell_r3_s11_1_l0_i0_c0, cell_r3_s11_1_l0_i0_c1, cell_r3_s11_1_l0_i0_c2, cell_r3_s11_1_l0_i0_c3, cell_r3_s11_1_l0_i0_c4, cell_r3_s11_1_l0_i0_c5, cell_r3_s11_1_l0_i0_c6, cell_r3_s11_1_l0_i0_c7, cell_r3_s11_1_l0_i0_c8]
private theorem cells_r3_s11_1_l0_i0_ok : cells_r3_s11_1_l0_i0.all (checkQuarticCellChainN2 18 (23 / 20) (29 / 20) (some 592) (5719 / 10) 572 none [] pddCtx_n2_18 hw_r3_s11_1_l0_i0 rpp_r3_s11_1_l0_i0) = true := by
  simp only [cells_r3_s11_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s11_1_l0_i0_c0_ok, cell_r3_s11_1_l0_i0_c1_ok, cell_r3_s11_1_l0_i0_c2_ok, cell_r3_s11_1_l0_i0_c3_ok, cell_r3_s11_1_l0_i0_c4_ok, cell_r3_s11_1_l0_i0_c5_ok, cell_r3_s11_1_l0_i0_c6_ok, cell_r3_s11_1_l0_i0_c7_ok, cell_r3_s11_1_l0_i0_c8_ok]
def iv_r3_s11_1_l0_i0 : WIntervalChainN2 := ⟨(23 / 20), (29 / 20), hw_r3_s11_1_l0_i0, rpp_r3_s11_1_l0_i0, cells_r3_s11_1_l0_i0, ov_r3_s11_1_l0_i0⟩
private theorem cov_r3_s11_1_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r3_s11_1_l0_i0 = true := by decide +kernel
private theorem iv_r3_s11_1_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 592) (5719 / 10) 572 none [] pddCtx_n2_18 iv_r3_s11_1_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s11_1_l0_i0_ok rpp_r3_s11_1_l0_i0_ok cov_r3_s11_1_l0_i0_ok cells_r3_s11_1_l0_i0_ok ov_r3_s11_1_l0_i0_ok
def lay_r3_s11_1_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r3_s11_1_l0_i0]⟩
private theorem sub_r3_s11_1_l0_ok : checkWSubCoverQ (23 / 20) (effRegHi (29 / 20) none) (lay_r3_s11_1_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r3_s11_1_l0_ok : lay_r3_s11_1_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 592) (5719 / 10) 572 none [] pddCtx_n2_18) = true := by
  simp only [lay_r3_s11_1_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r3_s11_1_l0_i0_ok]
def reg_r3_s11_1 : WRegionN2 := ⟨(23 / 20), (29 / 20), [lay_r3_s11_1_l0]⟩
private theorem tail_reg_r3_s11_1_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 592) (5719 / 10) 572 pddCtx_n2_18 (23 / 20) (29 / 20) none [] [lay_r3_s11_1_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r3_s11_1_l0_ok chs_r3_s11_1_l0_ok
private theorem reg_r3_s11_1_ok : checkWRegionN2 18 13 capN2_18 (some 592) (5719 / 10) 572 pddCtx_n2_18 reg_r3_s11_1 = true := tail_reg_r3_s11_1_0_ok
def shard_r3_s11 : N2Shard := ⟨[reg_r3_s11_0, reg_r3_s11_1]⟩
theorem shard_r3_s11_ok : shard_r3_s11.check 18 13 capN2_18 (some 592) (5719 / 10) 572 pddCtx_n2_18 = true := by
  simp only [N2Shard.check, shard_r3_s11, List.all_cons, List.all_nil, Bool.and_true, reg_r3_s11_0_ok, reg_r3_s11_1_ok]

end LonelyRunner.StagedCellsN2Delta19
