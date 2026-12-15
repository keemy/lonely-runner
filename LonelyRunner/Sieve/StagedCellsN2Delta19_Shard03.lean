module

public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_Head
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C00
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C01
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C02
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C03
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C04
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C05
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C06
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C07
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C08
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C09
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03_C10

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

def cells_r0_s03_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r0_s03_0_l0_i0_c0, cell_r0_s03_0_l0_i0_c1, cell_r0_s03_0_l0_i0_c2, cell_r0_s03_0_l0_i0_c3, cell_r0_s03_0_l0_i0_c4, cell_r0_s03_0_l0_i0_c5, cell_r0_s03_0_l0_i0_c6, cell_r0_s03_0_l0_i0_c7, cell_r0_s03_0_l0_i0_c8]
private theorem cells_r0_s03_0_l0_i0_ok : cells_r0_s03_0_l0_i0.all (checkQuarticCellChainN2 18 1 (5 / 4) none (6919 / 10) 692 none [] pddCtx_n2_18 hw_r0_s03_0_l0_i0 rpp_r0_s03_0_l0_i0) = true := by
  simp only [cells_r0_s03_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r0_s03_0_l0_i0_c0_ok, cell_r0_s03_0_l0_i0_c1_ok, cell_r0_s03_0_l0_i0_c2_ok, cell_r0_s03_0_l0_i0_c3_ok, cell_r0_s03_0_l0_i0_c4_ok, cell_r0_s03_0_l0_i0_c5_ok, cell_r0_s03_0_l0_i0_c6_ok, cell_r0_s03_0_l0_i0_c7_ok, cell_r0_s03_0_l0_i0_c8_ok]
def iv_r0_s03_0_l0_i0 : WIntervalChainN2 := ⟨1, (5 / 4), hw_r0_s03_0_l0_i0, rpp_r0_s03_0_l0_i0, cells_r0_s03_0_l0_i0, ov_r0_s03_0_l0_i0⟩
private theorem cov_r0_s03_0_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r0_s03_0_l0_i0 = true := by decide +kernel
private theorem iv_r0_s03_0_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 none (6919 / 10) 692 none [] pddCtx_n2_18 iv_r0_s03_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r0_s03_0_l0_i0_ok rpp_r0_s03_0_l0_i0_ok cov_r0_s03_0_l0_i0_ok cells_r0_s03_0_l0_i0_ok ov_r0_s03_0_l0_i0_ok
def lay_r0_s03_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r0_s03_0_l0_i0]⟩
private theorem sub_r0_s03_0_l0_ok : checkWSubCoverQ 1 (effRegHi (5 / 4) none) (lay_r0_s03_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r0_s03_0_l0_ok : lay_r0_s03_0_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 none (6919 / 10) 692 none [] pddCtx_n2_18) = true := by
  simp only [lay_r0_s03_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r0_s03_0_l0_i0_ok]
def reg_r0_s03_0 : WRegionN2 := ⟨1, (5 / 4), [lay_r0_s03_0_l0]⟩
private theorem tail_reg_r0_s03_0_0_ok : checkWTailLayersN2 18 13 capN2_18 none (6919 / 10) 692 pddCtx_n2_18 1 (5 / 4) none [] [lay_r0_s03_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r0_s03_0_l0_ok chs_r0_s03_0_l0_ok
private theorem reg_r0_s03_0_ok : checkWRegionN2 18 13 capN2_18 none (6919 / 10) 692 pddCtx_n2_18 reg_r0_s03_0 = true := tail_reg_r0_s03_0_0_ok
def cells_r0_s03_1_l0_i0 : List QuarticCellChainN2Cert := [cell_r0_s03_1_l0_i0_c0, cell_r0_s03_1_l0_i0_c1, cell_r0_s03_1_l0_i0_c2, cell_r0_s03_1_l0_i0_c3, cell_r0_s03_1_l0_i0_c4, cell_r0_s03_1_l0_i0_c5, cell_r0_s03_1_l0_i0_c6, cell_r0_s03_1_l0_i0_c7, cell_r0_s03_1_l0_i0_c8]
private theorem cells_r0_s03_1_l0_i0_ok : cells_r0_s03_1_l0_i0.all (checkQuarticCellChainN2 18 (5 / 4) (8 / 5) none (6919 / 10) 692 none [] pddCtx_n2_18 hw_r0_s03_1_l0_i0 rpp_r0_s03_1_l0_i0) = true := by
  simp only [cells_r0_s03_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r0_s03_1_l0_i0_c0_ok, cell_r0_s03_1_l0_i0_c1_ok, cell_r0_s03_1_l0_i0_c2_ok, cell_r0_s03_1_l0_i0_c3_ok, cell_r0_s03_1_l0_i0_c4_ok, cell_r0_s03_1_l0_i0_c5_ok, cell_r0_s03_1_l0_i0_c6_ok, cell_r0_s03_1_l0_i0_c7_ok, cell_r0_s03_1_l0_i0_c8_ok]
def iv_r0_s03_1_l0_i0 : WIntervalChainN2 := ⟨(5 / 4), (8 / 5), hw_r0_s03_1_l0_i0, rpp_r0_s03_1_l0_i0, cells_r0_s03_1_l0_i0, ov_r0_s03_1_l0_i0⟩
private theorem cov_r0_s03_1_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r0_s03_1_l0_i0 = true := by decide +kernel
private theorem iv_r0_s03_1_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 none (6919 / 10) 692 none [] pddCtx_n2_18 iv_r0_s03_1_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r0_s03_1_l0_i0_ok rpp_r0_s03_1_l0_i0_ok cov_r0_s03_1_l0_i0_ok cells_r0_s03_1_l0_i0_ok ov_r0_s03_1_l0_i0_ok
def lay_r0_s03_1_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r0_s03_1_l0_i0]⟩
private theorem sub_r0_s03_1_l0_ok : checkWSubCoverQ (5 / 4) (effRegHi (8 / 5) none) (lay_r0_s03_1_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r0_s03_1_l0_ok : lay_r0_s03_1_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 none (6919 / 10) 692 none [] pddCtx_n2_18) = true := by
  simp only [lay_r0_s03_1_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r0_s03_1_l0_i0_ok]
def reg_r0_s03_1 : WRegionN2 := ⟨(5 / 4), (8 / 5), [lay_r0_s03_1_l0]⟩
private theorem tail_reg_r0_s03_1_0_ok : checkWTailLayersN2 18 13 capN2_18 none (6919 / 10) 692 pddCtx_n2_18 (5 / 4) (8 / 5) none [] [lay_r0_s03_1_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r0_s03_1_l0_ok chs_r0_s03_1_l0_ok
private theorem reg_r0_s03_1_ok : checkWRegionN2 18 13 capN2_18 none (6919 / 10) 692 pddCtx_n2_18 reg_r0_s03_1 = true := tail_reg_r0_s03_1_0_ok
def shard_r0_s03 : N2Shard := ⟨[reg_r0_s03_0, reg_r0_s03_1]⟩
theorem shard_r0_s03_ok : shard_r0_s03.check 18 13 capN2_18 none (6919 / 10) 692 pddCtx_n2_18 = true := by
  simp only [N2Shard.check, shard_r0_s03, List.all_cons, List.all_nil, Bool.and_true, reg_r0_s03_0_ok, reg_r0_s03_1_ok]

def cells_r1_s03_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r1_s03_0_l0_i0_c0, cell_r1_s03_0_l0_i0_c1, cell_r1_s03_0_l0_i0_c2, cell_r1_s03_0_l0_i0_c3, cell_r1_s03_0_l0_i0_c4, cell_r1_s03_0_l0_i0_c5, cell_r1_s03_0_l0_i0_c6, cell_r1_s03_0_l0_i0_c7, cell_r1_s03_0_l0_i0_c8]
private theorem cells_r1_s03_0_l0_i0_ok : cells_r1_s03_0_l0_i0.all (checkQuarticCellChainN2 18 1 (5 / 4) (some 692) (6349 / 10) 635 none [] pddCtx_n2_18 hw_r1_s03_0_l0_i0 rpp_r1_s03_0_l0_i0) = true := by
  simp only [cells_r1_s03_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r1_s03_0_l0_i0_c0_ok, cell_r1_s03_0_l0_i0_c1_ok, cell_r1_s03_0_l0_i0_c2_ok, cell_r1_s03_0_l0_i0_c3_ok, cell_r1_s03_0_l0_i0_c4_ok, cell_r1_s03_0_l0_i0_c5_ok, cell_r1_s03_0_l0_i0_c6_ok, cell_r1_s03_0_l0_i0_c7_ok, cell_r1_s03_0_l0_i0_c8_ok]
def iv_r1_s03_0_l0_i0 : WIntervalChainN2 := ⟨1, (5 / 4), hw_r1_s03_0_l0_i0, rpp_r1_s03_0_l0_i0, cells_r1_s03_0_l0_i0, ov_r1_s03_0_l0_i0⟩
private theorem cov_r1_s03_0_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r1_s03_0_l0_i0 = true := by decide +kernel
private theorem iv_r1_s03_0_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 692) (6349 / 10) 635 none [] pddCtx_n2_18 iv_r1_s03_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r1_s03_0_l0_i0_ok rpp_r1_s03_0_l0_i0_ok cov_r1_s03_0_l0_i0_ok cells_r1_s03_0_l0_i0_ok ov_r1_s03_0_l0_i0_ok
def lay_r1_s03_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r1_s03_0_l0_i0]⟩
private theorem sub_r1_s03_0_l0_ok : checkWSubCoverQ 1 (effRegHi (5 / 4) none) (lay_r1_s03_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r1_s03_0_l0_ok : lay_r1_s03_0_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 692) (6349 / 10) 635 none [] pddCtx_n2_18) = true := by
  simp only [lay_r1_s03_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r1_s03_0_l0_i0_ok]
def reg_r1_s03_0 : WRegionN2 := ⟨1, (5 / 4), [lay_r1_s03_0_l0]⟩
private theorem tail_reg_r1_s03_0_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 692) (6349 / 10) 635 pddCtx_n2_18 1 (5 / 4) none [] [lay_r1_s03_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r1_s03_0_l0_ok chs_r1_s03_0_l0_ok
private theorem reg_r1_s03_0_ok : checkWRegionN2 18 13 capN2_18 (some 692) (6349 / 10) 635 pddCtx_n2_18 reg_r1_s03_0 = true := tail_reg_r1_s03_0_0_ok
def cells_r1_s03_1_l0_i0 : List QuarticCellChainN2Cert := [cell_r1_s03_1_l0_i0_c0, cell_r1_s03_1_l0_i0_c1, cell_r1_s03_1_l0_i0_c2, cell_r1_s03_1_l0_i0_c3, cell_r1_s03_1_l0_i0_c4, cell_r1_s03_1_l0_i0_c5, cell_r1_s03_1_l0_i0_c6, cell_r1_s03_1_l0_i0_c7, cell_r1_s03_1_l0_i0_c8]
private theorem cells_r1_s03_1_l0_i0_ok : cells_r1_s03_1_l0_i0.all (checkQuarticCellChainN2 18 (5 / 4) (8 / 5) (some 692) (6349 / 10) 635 none [] pddCtx_n2_18 hw_r1_s03_1_l0_i0 rpp_r1_s03_1_l0_i0) = true := by
  simp only [cells_r1_s03_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r1_s03_1_l0_i0_c0_ok, cell_r1_s03_1_l0_i0_c1_ok, cell_r1_s03_1_l0_i0_c2_ok, cell_r1_s03_1_l0_i0_c3_ok, cell_r1_s03_1_l0_i0_c4_ok, cell_r1_s03_1_l0_i0_c5_ok, cell_r1_s03_1_l0_i0_c6_ok, cell_r1_s03_1_l0_i0_c7_ok, cell_r1_s03_1_l0_i0_c8_ok]
def iv_r1_s03_1_l0_i0 : WIntervalChainN2 := ⟨(5 / 4), (8 / 5), hw_r1_s03_1_l0_i0, rpp_r1_s03_1_l0_i0, cells_r1_s03_1_l0_i0, ov_r1_s03_1_l0_i0⟩
private theorem cov_r1_s03_1_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r1_s03_1_l0_i0 = true := by decide +kernel
private theorem iv_r1_s03_1_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 692) (6349 / 10) 635 none [] pddCtx_n2_18 iv_r1_s03_1_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r1_s03_1_l0_i0_ok rpp_r1_s03_1_l0_i0_ok cov_r1_s03_1_l0_i0_ok cells_r1_s03_1_l0_i0_ok ov_r1_s03_1_l0_i0_ok
def lay_r1_s03_1_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r1_s03_1_l0_i0]⟩
private theorem sub_r1_s03_1_l0_ok : checkWSubCoverQ (5 / 4) (effRegHi (8 / 5) none) (lay_r1_s03_1_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r1_s03_1_l0_ok : lay_r1_s03_1_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 692) (6349 / 10) 635 none [] pddCtx_n2_18) = true := by
  simp only [lay_r1_s03_1_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r1_s03_1_l0_i0_ok]
def reg_r1_s03_1 : WRegionN2 := ⟨(5 / 4), (8 / 5), [lay_r1_s03_1_l0]⟩
private theorem tail_reg_r1_s03_1_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 692) (6349 / 10) 635 pddCtx_n2_18 (5 / 4) (8 / 5) none [] [lay_r1_s03_1_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r1_s03_1_l0_ok chs_r1_s03_1_l0_ok
private theorem reg_r1_s03_1_ok : checkWRegionN2 18 13 capN2_18 (some 692) (6349 / 10) 635 pddCtx_n2_18 reg_r1_s03_1 = true := tail_reg_r1_s03_1_0_ok
def shard_r1_s03 : N2Shard := ⟨[reg_r1_s03_0, reg_r1_s03_1]⟩
theorem shard_r1_s03_ok : shard_r1_s03.check 18 13 capN2_18 (some 692) (6349 / 10) 635 pddCtx_n2_18 = true := by
  simp only [N2Shard.check, shard_r1_s03, List.all_cons, List.all_nil, Bool.and_true, reg_r1_s03_0_ok, reg_r1_s03_1_ok]

def cells_r2_s03_0_l0_i0 : List QuarticCellChainN2Cert := [cell_r2_s03_0_l0_i0_c0, cell_r2_s03_0_l0_i0_c1, cell_r2_s03_0_l0_i0_c2, cell_r2_s03_0_l0_i0_c3, cell_r2_s03_0_l0_i0_c4, cell_r2_s03_0_l0_i0_c5, cell_r2_s03_0_l0_i0_c6, cell_r2_s03_0_l0_i0_c7, cell_r2_s03_0_l0_i0_c8]
private theorem cells_r2_s03_0_l0_i0_ok : cells_r2_s03_0_l0_i0.all (checkQuarticCellChainN2 18 1 (5 / 4) (some 635) (5919 / 10) 592 none [] pddCtx_n2_18 hw_r2_s03_0_l0_i0 rpp_r2_s03_0_l0_i0) = true := by
  simp only [cells_r2_s03_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r2_s03_0_l0_i0_c0_ok, cell_r2_s03_0_l0_i0_c1_ok, cell_r2_s03_0_l0_i0_c2_ok, cell_r2_s03_0_l0_i0_c3_ok, cell_r2_s03_0_l0_i0_c4_ok, cell_r2_s03_0_l0_i0_c5_ok, cell_r2_s03_0_l0_i0_c6_ok, cell_r2_s03_0_l0_i0_c7_ok, cell_r2_s03_0_l0_i0_c8_ok]
def iv_r2_s03_0_l0_i0 : WIntervalChainN2 := ⟨1, (5 / 4), hw_r2_s03_0_l0_i0, rpp_r2_s03_0_l0_i0, cells_r2_s03_0_l0_i0, ov_r2_s03_0_l0_i0⟩
private theorem cov_r2_s03_0_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r2_s03_0_l0_i0 = true := by decide +kernel
private theorem iv_r2_s03_0_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 635) (5919 / 10) 592 none [] pddCtx_n2_18 iv_r2_s03_0_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r2_s03_0_l0_i0_ok rpp_r2_s03_0_l0_i0_ok cov_r2_s03_0_l0_i0_ok cells_r2_s03_0_l0_i0_ok ov_r2_s03_0_l0_i0_ok
def lay_r2_s03_0_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r2_s03_0_l0_i0]⟩
private theorem sub_r2_s03_0_l0_ok : checkWSubCoverQ 1 (effRegHi (5 / 4) none) (lay_r2_s03_0_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r2_s03_0_l0_ok : lay_r2_s03_0_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 635) (5919 / 10) 592 none [] pddCtx_n2_18) = true := by
  simp only [lay_r2_s03_0_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r2_s03_0_l0_i0_ok]
def reg_r2_s03_0 : WRegionN2 := ⟨1, (5 / 4), [lay_r2_s03_0_l0]⟩
private theorem tail_reg_r2_s03_0_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 635) (5919 / 10) 592 pddCtx_n2_18 1 (5 / 4) none [] [lay_r2_s03_0_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r2_s03_0_l0_ok chs_r2_s03_0_l0_ok
private theorem reg_r2_s03_0_ok : checkWRegionN2 18 13 capN2_18 (some 635) (5919 / 10) 592 pddCtx_n2_18 reg_r2_s03_0 = true := tail_reg_r2_s03_0_0_ok
def cells_r2_s03_1_l0_i0 : List QuarticCellChainN2Cert := [cell_r2_s03_1_l0_i0_c0, cell_r2_s03_1_l0_i0_c1, cell_r2_s03_1_l0_i0_c2, cell_r2_s03_1_l0_i0_c3, cell_r2_s03_1_l0_i0_c4, cell_r2_s03_1_l0_i0_c5, cell_r2_s03_1_l0_i0_c6, cell_r2_s03_1_l0_i0_c7, cell_r2_s03_1_l0_i0_c8]
private theorem cells_r2_s03_1_l0_i0_ok : cells_r2_s03_1_l0_i0.all (checkQuarticCellChainN2 18 (5 / 4) (8 / 5) (some 635) (5919 / 10) 592 none [] pddCtx_n2_18 hw_r2_s03_1_l0_i0 rpp_r2_s03_1_l0_i0) = true := by
  simp only [cells_r2_s03_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, cell_r2_s03_1_l0_i0_c0_ok, cell_r2_s03_1_l0_i0_c1_ok, cell_r2_s03_1_l0_i0_c2_ok, cell_r2_s03_1_l0_i0_c3_ok, cell_r2_s03_1_l0_i0_c4_ok, cell_r2_s03_1_l0_i0_c5_ok, cell_r2_s03_1_l0_i0_c6_ok, cell_r2_s03_1_l0_i0_c7_ok, cell_r2_s03_1_l0_i0_c8_ok]
def iv_r2_s03_1_l0_i0 : WIntervalChainN2 := ⟨(5 / 4), (8 / 5), hw_r2_s03_1_l0_i0, rpp_r2_s03_1_l0_i0, cells_r2_s03_1_l0_i0, ov_r2_s03_1_l0_i0⟩
private theorem cov_r2_s03_1_l0_i0_ok : checkCapCoverN2 18 13 capN2_18 iv_r2_s03_1_l0_i0 = true := by decide +kernel
private theorem iv_r2_s03_1_l0_i0_ok : checkWIntervalChainN2 18 13 capN2_18 (some 635) (5919 / 10) 592 none [] pddCtx_n2_18 iv_r2_s03_1_l0_i0 = true :=
  checkWIntervalChainN2_of_parts hw_r2_s03_1_l0_i0_ok rpp_r2_s03_1_l0_i0_ok cov_r2_s03_1_l0_i0_ok cells_r2_s03_1_l0_i0_ok ov_r2_s03_1_l0_i0_ok
def lay_r2_s03_1_l0 : WTailLayerN2 := ⟨0, 0, false, [iv_r2_s03_1_l0_i0]⟩
private theorem sub_r2_s03_1_l0_ok : checkWSubCoverQ (5 / 4) (effRegHi (8 / 5) none) (lay_r2_s03_1_l0.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel
private theorem chs_r2_s03_1_l0_ok : lay_r2_s03_1_l0.chains.all (checkWIntervalChainN2 18 13 capN2_18 (some 635) (5919 / 10) 592 none [] pddCtx_n2_18) = true := by
  simp only [lay_r2_s03_1_l0, List.all_cons, List.all_nil, Bool.and_true, iv_r2_s03_1_l0_i0_ok]
def reg_r2_s03_1 : WRegionN2 := ⟨(5 / 4), (8 / 5), [lay_r2_s03_1_l0]⟩
private theorem tail_reg_r2_s03_1_0_ok : checkWTailLayersN2 18 13 capN2_18 (some 635) (5919 / 10) 592 pddCtx_n2_18 (5 / 4) (8 / 5) none [] [lay_r2_s03_1_l0] = true :=
  checkWTailLayersN2_term_of_parts rfl sub_r2_s03_1_l0_ok chs_r2_s03_1_l0_ok
private theorem reg_r2_s03_1_ok : checkWRegionN2 18 13 capN2_18 (some 635) (5919 / 10) 592 pddCtx_n2_18 reg_r2_s03_1 = true := tail_reg_r2_s03_1_0_ok
def shard_r2_s03 : N2Shard := ⟨[reg_r2_s03_0, reg_r2_s03_1]⟩
theorem shard_r2_s03_ok : shard_r2_s03.check 18 13 capN2_18 (some 635) (5919 / 10) 592 pddCtx_n2_18 = true := by
  simp only [N2Shard.check, shard_r2_s03, List.all_cons, List.all_nil, Bool.and_true, reg_r2_s03_0_ok, reg_r2_s03_1_ok]

end LonelyRunner.StagedCellsN2Delta19
