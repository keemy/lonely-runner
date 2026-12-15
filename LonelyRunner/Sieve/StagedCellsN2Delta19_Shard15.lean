module

public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15_Head
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15_C00
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15_C01
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15_C02
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15_C03
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15_C04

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

def cells_r4_s15_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r4_s15_0_l0_i0_c0, cell_r4_s15_0_l0_i0_c1, cell_r4_s15_0_l0_i0_c2, cell_r4_s15_0_l0_i0_c3, cell_r4_s15_0_l0_i0_c4, cell_r4_s15_0_l0_i0_c5, cell_r4_s15_0_l0_i0_c6, cell_r4_s15_0_l0_i0_c7, cell_r4_s15_0_l0_i0_c8, cell_r4_s15_0_l0_i0_c9, cell_r4_s15_0_l0_i0_c10, cell_r4_s15_0_l0_i0_c11, cell_r4_s15_0_l0_i0_c12, cell_r4_s15_0_l0_i0_c13]
private theorem cells_r4_s15_0_l0_i0_ok : cells_r4_s15_0_l0_i0.all (checkQuarticCellChainN2 18 (4 / 5) (22 / 25) (some 572) (5619 / 10) 562 none [] pddCtx_n2_18 hw_r4_s15_0_l0_i0 rpp_r4_s15_0_l0_i0) = true := by
  simp only [cells_r4_s15_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r4_s15_0_l0_i0_c0_ok, cell_r4_s15_0_l0_i0_c1_ok, cell_r4_s15_0_l0_i0_c2_ok, cell_r4_s15_0_l0_i0_c3_ok, cell_r4_s15_0_l0_i0_c4_ok, cell_r4_s15_0_l0_i0_c5_ok, cell_r4_s15_0_l0_i0_c6_ok, cell_r4_s15_0_l0_i0_c7_ok, cell_r4_s15_0_l0_i0_c8_ok, cell_r4_s15_0_l0_i0_c9_ok, cell_r4_s15_0_l0_i0_c10_ok, cell_r4_s15_0_l0_i0_c11_ok, cell_r4_s15_0_l0_i0_c12_ok, cell_r4_s15_0_l0_i0_c13_ok]
def iv_r4_s15_0_l0_i0 : WIntervalChainN2 := ⟨(4 / 5), (22 / 25), hw_r4_s15_0_l0_i0, rpp_r4_s15_0_l0_i0, cells_r4_s15_0_l0_i0, ov_r4_s15_0_l0_i0⟩
private theorem cov_r4_s15_0_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r4_s15_0_l0_i0 = true := by decide +kernel
private theorem iv_r4_s15_0_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 572) (5619 / 10) 562 none [] pddCtx_n2_18 iv_r4_s15_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r4_s15_0_l0_i0_ok rpp_r4_s15_0_l0_i0_ok cov_r4_s15_0_l0_i0_ok cells_r4_s15_0_l0_i0_ok ov_r4_s15_0_l0_i0_ok
def lay_r4_s15_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r4_s15_0_l0_i0]⟩
private theorem sub_r4_s15_0_l0_ok : checkWSubCoverQ (4 / 5) (effRegHi (22 / 25) none) (lay_r4_s15_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r4_s15_0_l0_ok : lay_r4_s15_0_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 572) (5619 / 10) 562 none [] pddCtx_n2_18) = true := by
  simp only [lay_r4_s15_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r4_s15_0_l0_i0_ok]
def reg_r4_s15_0 : WRegionN2 := ⟨(4 / 5), (22 / 25), [lay_r4_s15_0_l0]⟩
private theorem tail_reg_r4_s15_0_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 572) (5619 / 10) 562 pddCtx_n2_18 (4 / 5) (22 / 25) none [] [lay_r4_s15_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r4_s15_0_l0_ok chs_r4_s15_0_l0_ok
private theorem reg_r4_s15_0_ok : checkWRegionN2 18 13 capN2_18 (some 572) (5619 / 10) 562 pddCtx_n2_18 reg_r4_s15_0 = true := tail_reg_r4_s15_0_0_ok
def cells_r4_s15_1_l0_i0 : List QuarticCellChainN2Cert := [cell_r4_s15_1_l0_i0_c0, cell_r4_s15_1_l0_i0_c1, cell_r4_s15_1_l0_i0_c2, cell_r4_s15_1_l0_i0_c3, cell_r4_s15_1_l0_i0_c4, cell_r4_s15_1_l0_i0_c5, cell_r4_s15_1_l0_i0_c6, cell_r4_s15_1_l0_i0_c7, cell_r4_s15_1_l0_i0_c8, cell_r4_s15_1_l0_i0_c9, cell_r4_s15_1_l0_i0_c10, cell_r4_s15_1_l0_i0_c11, cell_r4_s15_1_l0_i0_c12, cell_r4_s15_1_l0_i0_c13]
private theorem cells_r4_s15_1_l0_i0_ok : cells_r4_s15_1_l0_i0.all (checkQuarticCellChainN2 18 (22 / 25) (19 / 20) (some 572) (5619 / 10) 562 none [] pddCtx_n2_18 hw_r4_s15_1_l0_i0 rpp_r4_s15_1_l0_i0) = true := by
  simp only [cells_r4_s15_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r4_s15_1_l0_i0_c0_ok, cell_r4_s15_1_l0_i0_c1_ok, cell_r4_s15_1_l0_i0_c2_ok, cell_r4_s15_1_l0_i0_c3_ok, cell_r4_s15_1_l0_i0_c4_ok, cell_r4_s15_1_l0_i0_c5_ok, cell_r4_s15_1_l0_i0_c6_ok, cell_r4_s15_1_l0_i0_c7_ok, cell_r4_s15_1_l0_i0_c8_ok, cell_r4_s15_1_l0_i0_c9_ok, cell_r4_s15_1_l0_i0_c10_ok, cell_r4_s15_1_l0_i0_c11_ok, cell_r4_s15_1_l0_i0_c12_ok, cell_r4_s15_1_l0_i0_c13_ok]
def iv_r4_s15_1_l0_i0 : WIntervalChainN2 := ⟨(22 / 25), (19 / 20), hw_r4_s15_1_l0_i0, rpp_r4_s15_1_l0_i0, cells_r4_s15_1_l0_i0, ov_r4_s15_1_l0_i0⟩
private theorem cov_r4_s15_1_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r4_s15_1_l0_i0 = true := by decide +kernel
private theorem iv_r4_s15_1_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 572) (5619 / 10) 562 none [] pddCtx_n2_18 iv_r4_s15_1_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r4_s15_1_l0_i0_ok rpp_r4_s15_1_l0_i0_ok cov_r4_s15_1_l0_i0_ok cells_r4_s15_1_l0_i0_ok ov_r4_s15_1_l0_i0_ok
def lay_r4_s15_1_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r4_s15_1_l0_i0]⟩
private theorem sub_r4_s15_1_l0_ok : checkWSubCoverQ (22 / 25) (effRegHi (19 / 20) none) (lay_r4_s15_1_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r4_s15_1_l0_ok : lay_r4_s15_1_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 572) (5619 / 10) 562 none [] pddCtx_n2_18) = true := by
  simp only [lay_r4_s15_1_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r4_s15_1_l0_i0_ok]
def reg_r4_s15_1 : WRegionN2 := ⟨(22 / 25), (19 / 20), [lay_r4_s15_1_l0]⟩
private theorem tail_reg_r4_s15_1_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 572) (5619 / 10) 562 pddCtx_n2_18 (22 / 25) (19 / 20) none [] [lay_r4_s15_1_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r4_s15_1_l0_ok chs_r4_s15_1_l0_ok
private theorem reg_r4_s15_1_ok : checkWRegionN2 18 13 capN2_18 (some 572) (5619 / 10) 562 pddCtx_n2_18 reg_r4_s15_1 = true := tail_reg_r4_s15_1_0_ok
def shard_r4_s15 : N2Shard := ⟨[reg_r4_s15_0, reg_r4_s15_1]⟩
theorem shard_r4_s15_ok : shard_r4_s15.check 18 13 capN2_18 (some 572) (5619 / 10) 562 pddCtx_n2_18 = true := by
  simp only [N2Shard.check, shard_r4_s15, List.all_cons, List.all_nil, Bool.and_true, reg_r4_s15_0_ok, reg_r4_s15_1_ok]

end LonelyRunner.StagedCellsN2Delta19
