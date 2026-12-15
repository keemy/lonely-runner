module

public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard19_Head
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard19_C00
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard19_C01
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard19_C02
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard19_C03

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

def cells_r3_s19_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r3_s19_0_l0_i0_c0, cell_r3_s19_0_l0_i0_c1, cell_r3_s19_0_l0_i0_c2, cell_r3_s19_0_l0_i0_c3, cell_r3_s19_0_l0_i0_c4, cell_r3_s19_0_l0_i0_c5, cell_r3_s19_0_l0_i0_c6, cell_r3_s19_0_l0_i0_c7, cell_r3_s19_0_l0_i0_c8, cell_r3_s19_0_l0_i0_c9]
private theorem cells_r3_s19_0_l0_i0_ok : cells_r3_s19_0_l0_i0.all (checkQuarticCellChainN2 17 4 (41 / 8) (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s19_0_l0_i0 rpp_r3_s19_0_l0_i0) = true := by
  simp only [cells_r3_s19_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s19_0_l0_i0_c0_ok, cell_r3_s19_0_l0_i0_c1_ok, cell_r3_s19_0_l0_i0_c2_ok, cell_r3_s19_0_l0_i0_c3_ok, cell_r3_s19_0_l0_i0_c4_ok, cell_r3_s19_0_l0_i0_c5_ok, cell_r3_s19_0_l0_i0_c6_ok, cell_r3_s19_0_l0_i0_c7_ok, cell_r3_s19_0_l0_i0_c8_ok, cell_r3_s19_0_l0_i0_c9_ok]
def iv_r3_s19_0_l0_i0 : WIntervalChainN2 := ⟨4, (41 / 8), hw_r3_s19_0_l0_i0, rpp_r3_s19_0_l0_i0, cells_r3_s19_0_l0_i0, ov_r3_s19_0_l0_i0⟩
private theorem cov_r3_s19_0_l0_i0_ok : checkCapCoverN2 17 13 capN2_17 iv_r3_s19_0_l0_i0 = true := by decide +kernel
private theorem iv_r3_s19_0_l0_i0_ok : checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 iv_r3_s19_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s19_0_l0_i0_ok rpp_r3_s19_0_l0_i0_ok cov_r3_s19_0_l0_i0_ok cells_r3_s19_0_l0_i0_ok ov_r3_s19_0_l0_i0_ok
def cells_r3_s19_0_l0_i1 : List QuarticCellChainN2Cert := [cell_r3_s19_0_l0_i1_c0, cell_r3_s19_0_l0_i1_c1, cell_r3_s19_0_l0_i1_c2, cell_r3_s19_0_l0_i1_c3, cell_r3_s19_0_l0_i1_c4, cell_r3_s19_0_l0_i1_c5, cell_r3_s19_0_l0_i1_c6, cell_r3_s19_0_l0_i1_c7, cell_r3_s19_0_l0_i1_c8]
private theorem cells_r3_s19_0_l0_i1_ok : cells_r3_s19_0_l0_i1.all (checkQuarticCellChainN2 17 (41 / 8) (25 / 4) (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s19_0_l0_i1 rpp_r3_s19_0_l0_i1) = true := by
  simp only [cells_r3_s19_0_l0_i1, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s19_0_l0_i1_c0_ok, cell_r3_s19_0_l0_i1_c1_ok, cell_r3_s19_0_l0_i1_c2_ok, cell_r3_s19_0_l0_i1_c3_ok, cell_r3_s19_0_l0_i1_c4_ok, cell_r3_s19_0_l0_i1_c5_ok, cell_r3_s19_0_l0_i1_c6_ok, cell_r3_s19_0_l0_i1_c7_ok, cell_r3_s19_0_l0_i1_c8_ok]
def iv_r3_s19_0_l0_i1 : WIntervalChainN2 := ⟨(41 / 8), (25 / 4), hw_r3_s19_0_l0_i1, rpp_r3_s19_0_l0_i1, cells_r3_s19_0_l0_i1, ov_r3_s19_0_l0_i1⟩
private theorem cov_r3_s19_0_l0_i1_ok : checkCapCoverN2 17 13 capN2_17 iv_r3_s19_0_l0_i1 = true := by decide +kernel
private theorem iv_r3_s19_0_l0_i1_ok : checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 iv_r3_s19_0_l0_i1 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s19_0_l0_i1_ok rpp_r3_s19_0_l0_i1_ok cov_r3_s19_0_l0_i1_ok cells_r3_s19_0_l0_i1_ok ov_r3_s19_0_l0_i1_ok
def cells_r3_s19_0_l0_i2 : List QuarticCellChainN2Cert := [cell_r3_s19_0_l0_i2_c0, cell_r3_s19_0_l0_i2_c1, cell_r3_s19_0_l0_i2_c2, cell_r3_s19_0_l0_i2_c3, cell_r3_s19_0_l0_i2_c4, cell_r3_s19_0_l0_i2_c5, cell_r3_s19_0_l0_i2_c6, cell_r3_s19_0_l0_i2_c7, cell_r3_s19_0_l0_i2_c8]
private theorem cells_r3_s19_0_l0_i2_ok : cells_r3_s19_0_l0_i2.all (checkQuarticCellChainN2 17 (25 / 4) (17 / 2) (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s19_0_l0_i2 rpp_r3_s19_0_l0_i2) = true := by
  simp only [cells_r3_s19_0_l0_i2, List.all_cons, List.all_nil, Bool.and_true, cell_r3_s19_0_l0_i2_c0_ok, cell_r3_s19_0_l0_i2_c1_ok, cell_r3_s19_0_l0_i2_c2_ok, cell_r3_s19_0_l0_i2_c3_ok, cell_r3_s19_0_l0_i2_c4_ok, cell_r3_s19_0_l0_i2_c5_ok, cell_r3_s19_0_l0_i2_c6_ok, cell_r3_s19_0_l0_i2_c7_ok, cell_r3_s19_0_l0_i2_c8_ok]
def iv_r3_s19_0_l0_i2 : WIntervalChainN2 := ⟨(25 / 4), (17 / 2), hw_r3_s19_0_l0_i2, rpp_r3_s19_0_l0_i2, cells_r3_s19_0_l0_i2, ov_r3_s19_0_l0_i2⟩
private theorem cov_r3_s19_0_l0_i2_ok : checkCapCoverN2 17 13 capN2_17 iv_r3_s19_0_l0_i2 = true := by decide +kernel
private theorem iv_r3_s19_0_l0_i2_ok : checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 iv_r3_s19_0_l0_i2 = true :=
  checkWIntervalChainN2_of_parts hw_r3_s19_0_l0_i2_ok rpp_r3_s19_0_l0_i2_ok cov_r3_s19_0_l0_i2_ok cells_r3_s19_0_l0_i2_ok ov_r3_s19_0_l0_i2_ok
def lay_r3_s19_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r3_s19_0_l0_i0, iv_r3_s19_0_l0_i1, iv_r3_s19_0_l0_i2]⟩
private theorem sub_r3_s19_0_l0_ok : checkWSubCoverQ 4 (effRegHi (17 / 2) none) (lay_r3_s19_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r3_s19_0_l0_ok : lay_r3_s19_0_l0.chains.all (checkWIntervalChainN2 17 13 capN2_17 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17) = true := by
  simp only [lay_r3_s19_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r3_s19_0_l0_i0_ok, iv_r3_s19_0_l0_i1_ok, iv_r3_s19_0_l0_i2_ok]
def reg_r3_s19_0 : WRegionN2 := ⟨4, (17 / 2), [lay_r3_s19_0_l0]⟩
private theorem tail_reg_r3_s19_0_0_ok : checkWTailLayersN2 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 4 (17 / 2) none [] [lay_r3_s19_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r3_s19_0_l0_ok chs_r3_s19_0_l0_ok
private theorem reg_r3_s19_0_ok : checkWRegionN2 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 reg_r3_s19_0 = true := tail_reg_r3_s19_0_0_ok
def shard_r3_s19 : N2Shard := ⟨[reg_r3_s19_0]⟩
theorem shard_r3_s19_ok : shard_r3_s19.check 17 13 capN2_17 (some 494) (4839 / 10) 484 pddCtx_n2_17 = true := by
  simp only [N2Shard.check, shard_r3_s19, List.all_cons, List.all_nil, Bool.and_true, reg_r3_s19_0_ok]

end LonelyRunner.StagedCellsN2Delta18
