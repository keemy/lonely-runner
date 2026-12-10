module

public import LonelyRunner.Sieve.LinearMetricW

@[expose] public section

/-!
# Kernel-Verified Linear-Metric `Mix(.70, 1.0)` W-Sliced Lemma R++ Budget Tables (`n = 19`, `Q = 256`, `ρmin = 2`, `M = 256`)

Generated deterministically by `tools/wbounds` (`lr-wbounds rpp-w --metric mix70_100`).
Certifies `RppAllOKWLinQ` (with `W_lo` / `u₀ = 1` split for `q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`)
purely in the Lean kernel (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.BudgetTablesWLin19

open LonelyRunner.LinearMetricW

def tableRppWLin_19_s0_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c0_pass :
    ∀ e ∈ tableRppWLin_19_s0_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1223), (19, 2, 1, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c1_pass :
    ∀ e ∈ tableRppWLin_19_s0_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1348), (19, 3, 1, 1348), (19, 3, 2, 967)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c2_pass :
    ∀ e ∈ tableRppWLin_19_s0_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1414), (19, 4, 1, 1414), (19, 4, 2, 1414), (19, 4, 3, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c3_pass :
    ∀ e ∈ tableRppWLin_19_s0_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1435), (19, 5, 1, 1435), (19, 5, 2, 1435), (19, 5, 3, 1435), (19, 5, 4, 1158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c4_pass :
    ∀ e ∈ tableRppWLin_19_s0_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1420), (19, 6, 1, 1420), (19, 6, 2, 1420), (19, 6, 3, 1420), (19, 6, 4, 1420),
   (19, 6, 5, 1179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c5_pass :
    ∀ e ∈ tableRppWLin_19_s0_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1377), (19, 7, 1, 1377), (19, 7, 2, 1377), (19, 7, 3, 1377), (19, 7, 4, 1377),
   (19, 7, 5, 1377), (19, 7, 6, 1164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c6_pass :
    ∀ e ∈ tableRppWLin_19_s0_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1312), (19, 8, 1, 1312), (19, 8, 2, 1312), (19, 8, 3, 1312), (19, 8, 4, 1312),
   (19, 8, 5, 1312), (19, 8, 6, 1312), (19, 8, 7, 1121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c7_pass :
    ∀ e ∈ tableRppWLin_19_s0_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1227), (19, 9, 1, 1227), (19, 9, 2, 1227), (19, 9, 3, 1227), (19, 9, 4, 1227),
   (19, 9, 5, 1227), (19, 9, 6, 1227), (19, 9, 7, 1227), (19, 9, 8, 1056)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c8_pass :
    ∀ e ∈ tableRppWLin_19_s0_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1128), (19, 10, 1, 1128), (19, 10, 2, 1128), (19, 10, 3, 1128), (19, 10, 4, 1128),
   (19, 10, 5, 1128), (19, 10, 6, 1128), (19, 10, 7, 1128), (19, 10, 8, 1128), (19, 10, 9, 971)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c9_pass :
    ∀ e ∈ tableRppWLin_19_s0_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1017), (19, 11, 1, 1017), (19, 11, 2, 1017), (19, 11, 3, 1017), (19, 11, 4, 1017),
   (19, 11, 5, 1017), (19, 11, 6, 1017), (19, 11, 7, 1017), (19, 11, 8, 1017), (19, 11, 9, 1017),
   (19, 11, 10, 872)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c10_pass :
    ∀ e ∈ tableRppWLin_19_s0_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 897), (19, 12, 1, 897), (19, 12, 2, 897), (19, 12, 3, 897), (19, 12, 4, 897),
   (19, 12, 5, 897), (19, 12, 6, 897), (19, 12, 7, 897), (19, 12, 8, 897), (19, 12, 9, 897),
   (19, 12, 10, 897), (19, 12, 11, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c11_pass :
    ∀ e ∈ tableRppWLin_19_s0_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 769), (19, 13, 1, 769), (19, 13, 2, 769), (19, 13, 3, 769), (19, 13, 4, 769),
   (19, 13, 5, 769), (19, 13, 6, 769), (19, 13, 7, 769), (19, 13, 8, 769), (19, 13, 9, 769),
   (19, 13, 10, 769), (19, 13, 11, 769)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c12_pass :
    ∀ e ∈ tableRppWLin_19_s0_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 641)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c13_pass :
    ∀ e ∈ tableRppWLin_19_s0_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 637), (19, 14, 1, 637), (19, 14, 2, 637), (19, 14, 3, 637), (19, 14, 4, 637),
   (19, 14, 5, 637), (19, 14, 6, 637), (19, 14, 7, 637), (19, 14, 8, 637), (19, 14, 9, 637),
   (19, 14, 10, 637), (19, 14, 11, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c14_pass :
    ∀ e ∈ tableRppWLin_19_s0_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 637), (19, 14, 13, 513)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c15_pass :
    ∀ e ∈ tableRppWLin_19_s0_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 502), (19, 15, 1, 502), (19, 15, 2, 502), (19, 15, 3, 502), (19, 15, 4, 502),
   (19, 15, 5, 502), (19, 15, 6, 502), (19, 15, 7, 502), (19, 15, 8, 502), (19, 15, 9, 502),
   (19, 15, 10, 502), (19, 15, 11, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c16_pass :
    ∀ e ∈ tableRppWLin_19_s0_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 502), (19, 15, 13, 502), (19, 15, 14, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c17_pass :
    ∀ e ∈ tableRppWLin_19_s0_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 370), (19, 16, 1, 370), (19, 16, 2, 370), (19, 16, 3, 370), (19, 16, 4, 370),
   (19, 16, 5, 370), (19, 16, 6, 370), (19, 16, 7, 370), (19, 16, 8, 370), (19, 16, 9, 370),
   (19, 16, 10, 370), (19, 16, 11, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c18_pass :
    ∀ e ∈ tableRppWLin_19_s0_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 370), (19, 16, 13, 370), (19, 16, 14, 328), (19, 16, 15, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c19_pass :
    ∀ e ∈ tableRppWLin_19_s0_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c20_pass :
    ∀ e ∈ tableRppWLin_19_s0_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_19_s0_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 156), (19, 17, 16, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s0_c21_pass :
    ∀ e ∈ tableRppWLin_19_s0_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s0_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [7/10, 1/1]`, `M = 256`. -/
def tableRppWLin_19_s0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s0_c0, tableRppWLin_19_s0_c1, tableRppWLin_19_s0_c2, tableRppWLin_19_s0_c3, tableRppWLin_19_s0_c4, tableRppWLin_19_s0_c5, tableRppWLin_19_s0_c6, tableRppWLin_19_s0_c7, tableRppWLin_19_s0_c8, tableRppWLin_19_s0_c9, tableRppWLin_19_s0_c10, tableRppWLin_19_s0_c11, tableRppWLin_19_s0_c12, tableRppWLin_19_s0_c13, tableRppWLin_19_s0_c14, tableRppWLin_19_s0_c15, tableRppWLin_19_s0_c16, tableRppWLin_19_s0_c17, tableRppWLin_19_s0_c18, tableRppWLin_19_s0_c19, tableRppWLin_19_s0_c20, tableRppWLin_19_s0_c21].flatten

theorem tableRppWLin_19_s0_pass :
    ∀ e ∈ tableRppWLin_19_s0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_19_s0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s0_c0_pass e hel
  · exact tableRppWLin_19_s0_c1_pass e hel
  · exact tableRppWLin_19_s0_c2_pass e hel
  · exact tableRppWLin_19_s0_c3_pass e hel
  · exact tableRppWLin_19_s0_c4_pass e hel
  · exact tableRppWLin_19_s0_c5_pass e hel
  · exact tableRppWLin_19_s0_c6_pass e hel
  · exact tableRppWLin_19_s0_c7_pass e hel
  · exact tableRppWLin_19_s0_c8_pass e hel
  · exact tableRppWLin_19_s0_c9_pass e hel
  · exact tableRppWLin_19_s0_c10_pass e hel
  · exact tableRppWLin_19_s0_c11_pass e hel
  · exact tableRppWLin_19_s0_c12_pass e hel
  · exact tableRppWLin_19_s0_c13_pass e hel
  · exact tableRppWLin_19_s0_c14_pass e hel
  · exact tableRppWLin_19_s0_c15_pass e hel
  · exact tableRppWLin_19_s0_c16_pass e hel
  · exact tableRppWLin_19_s0_c17_pass e hel
  · exact tableRppWLin_19_s0_c18_pass e hel
  · exact tableRppWLin_19_s0_c19_pass e hel
  · exact tableRppWLin_19_s0_c20_pass e hel
  · exact tableRppWLin_19_s0_c21_pass e hel

def tableRppWLin_19_s1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c0_pass :
    ∀ e ∈ tableRppWLin_19_s1_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1222), (19, 2, 1, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c1_pass :
    ∀ e ∈ tableRppWLin_19_s1_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1347), (19, 3, 1, 1347), (19, 3, 2, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c2_pass :
    ∀ e ∈ tableRppWLin_19_s1_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1413), (19, 4, 1, 1413), (19, 4, 2, 1413), (19, 4, 3, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c3_pass :
    ∀ e ∈ tableRppWLin_19_s1_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1434), (19, 5, 1, 1434), (19, 5, 2, 1434), (19, 5, 3, 1434), (19, 5, 4, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c4_pass :
    ∀ e ∈ tableRppWLin_19_s1_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c4 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1420), (19, 6, 1, 1420), (19, 6, 2, 1420), (19, 6, 3, 1420), (19, 6, 4, 1420),
   (19, 6, 5, 1178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c5_pass :
    ∀ e ∈ tableRppWLin_19_s1_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c5 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1377), (19, 7, 1, 1377), (19, 7, 2, 1377), (19, 7, 3, 1377), (19, 7, 4, 1377),
   (19, 7, 5, 1377), (19, 7, 6, 1164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c6_pass :
    ∀ e ∈ tableRppWLin_19_s1_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c6 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1311), (19, 8, 1, 1311), (19, 8, 2, 1311), (19, 8, 3, 1311), (19, 8, 4, 1311),
   (19, 8, 5, 1311), (19, 8, 6, 1311), (19, 8, 7, 1121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c7_pass :
    ∀ e ∈ tableRppWLin_19_s1_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c7 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1227), (19, 9, 1, 1227), (19, 9, 2, 1227), (19, 9, 3, 1227), (19, 9, 4, 1227),
   (19, 9, 5, 1227), (19, 9, 6, 1227), (19, 9, 7, 1227), (19, 9, 8, 1055)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c8_pass :
    ∀ e ∈ tableRppWLin_19_s1_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c8 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1128), (19, 10, 1, 1128), (19, 10, 2, 1128), (19, 10, 3, 1128), (19, 10, 4, 1128),
   (19, 10, 5, 1128), (19, 10, 6, 1128), (19, 10, 7, 1128), (19, 10, 8, 1128), (19, 10, 9, 971)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c9_pass :
    ∀ e ∈ tableRppWLin_19_s1_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c9 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1016), (19, 11, 1, 1016), (19, 11, 2, 1016), (19, 11, 3, 1016), (19, 11, 4, 1016),
   (19, 11, 5, 1016), (19, 11, 6, 1016), (19, 11, 7, 1016), (19, 11, 8, 1016), (19, 11, 9, 1016),
   (19, 11, 10, 872)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c10_pass :
    ∀ e ∈ tableRppWLin_19_s1_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c10 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 896), (19, 12, 1, 896), (19, 12, 2, 896), (19, 12, 3, 896), (19, 12, 4, 896),
   (19, 12, 5, 896), (19, 12, 6, 896), (19, 12, 7, 896), (19, 12, 8, 896), (19, 12, 9, 896),
   (19, 12, 10, 896), (19, 12, 11, 760)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c11_pass :
    ∀ e ∈ tableRppWLin_19_s1_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c11 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 768), (19, 13, 1, 768), (19, 13, 2, 768), (19, 13, 3, 768), (19, 13, 4, 768),
   (19, 13, 5, 768), (19, 13, 6, 768), (19, 13, 7, 768), (19, 13, 8, 768), (19, 13, 9, 768),
   (19, 13, 10, 768), (19, 13, 11, 768)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c12_pass :
    ∀ e ∈ tableRppWLin_19_s1_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c12 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 640)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c13_pass :
    ∀ e ∈ tableRppWLin_19_s1_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c13 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 636), (19, 14, 1, 636), (19, 14, 2, 636), (19, 14, 3, 636), (19, 14, 4, 636),
   (19, 14, 5, 636), (19, 14, 6, 636), (19, 14, 7, 636), (19, 14, 8, 636), (19, 14, 9, 636),
   (19, 14, 10, 636), (19, 14, 11, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c14_pass :
    ∀ e ∈ tableRppWLin_19_s1_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c14 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 636), (19, 14, 13, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c15_pass :
    ∀ e ∈ tableRppWLin_19_s1_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c15 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 501), (19, 15, 1, 501), (19, 15, 2, 501), (19, 15, 3, 501), (19, 15, 4, 501),
   (19, 15, 5, 501), (19, 15, 6, 501), (19, 15, 7, 501), (19, 15, 8, 501), (19, 15, 9, 501),
   (19, 15, 10, 501), (19, 15, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c16_pass :
    ∀ e ∈ tableRppWLin_19_s1_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c16 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 501), (19, 15, 13, 501), (19, 15, 14, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c17_pass :
    ∀ e ∈ tableRppWLin_19_s1_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c17 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 368), (19, 16, 1, 368), (19, 16, 2, 368), (19, 16, 3, 368), (19, 16, 4, 368),
   (19, 16, 5, 368), (19, 16, 6, 368), (19, 16, 7, 368), (19, 16, 8, 368), (19, 16, 9, 368),
   (19, 16, 10, 368), (19, 16, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c18_pass :
    ∀ e ∈ tableRppWLin_19_s1_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c18 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 368), (19, 16, 13, 368), (19, 16, 14, 327), (19, 16, 15, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c19_pass :
    ∀ e ∈ tableRppWLin_19_s1_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c19 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c20_pass :
    ∀ e ∈ tableRppWLin_19_s1_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c20 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s1_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 155), (19, 17, 16, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s1_c21_pass :
    ∀ e ∈ tableRppWLin_19_s1_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s1_c21 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [1/1, 23/20]`, `M = 256`. -/
def tableRppWLin_19_s1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s1_c0, tableRppWLin_19_s1_c1, tableRppWLin_19_s1_c2, tableRppWLin_19_s1_c3, tableRppWLin_19_s1_c4, tableRppWLin_19_s1_c5, tableRppWLin_19_s1_c6, tableRppWLin_19_s1_c7, tableRppWLin_19_s1_c8, tableRppWLin_19_s1_c9, tableRppWLin_19_s1_c10, tableRppWLin_19_s1_c11, tableRppWLin_19_s1_c12, tableRppWLin_19_s1_c13, tableRppWLin_19_s1_c14, tableRppWLin_19_s1_c15, tableRppWLin_19_s1_c16, tableRppWLin_19_s1_c17, tableRppWLin_19_s1_c18, tableRppWLin_19_s1_c19, tableRppWLin_19_s1_c20, tableRppWLin_19_s1_c21].flatten

theorem tableRppWLin_19_s1_pass :
    ∀ e ∈ tableRppWLin_19_s1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s1, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s1_c0_pass e hel
  · exact tableRppWLin_19_s1_c1_pass e hel
  · exact tableRppWLin_19_s1_c2_pass e hel
  · exact tableRppWLin_19_s1_c3_pass e hel
  · exact tableRppWLin_19_s1_c4_pass e hel
  · exact tableRppWLin_19_s1_c5_pass e hel
  · exact tableRppWLin_19_s1_c6_pass e hel
  · exact tableRppWLin_19_s1_c7_pass e hel
  · exact tableRppWLin_19_s1_c8_pass e hel
  · exact tableRppWLin_19_s1_c9_pass e hel
  · exact tableRppWLin_19_s1_c10_pass e hel
  · exact tableRppWLin_19_s1_c11_pass e hel
  · exact tableRppWLin_19_s1_c12_pass e hel
  · exact tableRppWLin_19_s1_c13_pass e hel
  · exact tableRppWLin_19_s1_c14_pass e hel
  · exact tableRppWLin_19_s1_c15_pass e hel
  · exact tableRppWLin_19_s1_c16_pass e hel
  · exact tableRppWLin_19_s1_c17_pass e hel
  · exact tableRppWLin_19_s1_c18_pass e hel
  · exact tableRppWLin_19_s1_c19_pass e hel
  · exact tableRppWLin_19_s1_c20_pass e hel
  · exact tableRppWLin_19_s1_c21_pass e hel

def tableRppWLin_19_s2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c0_pass :
    ∀ e ∈ tableRppWLin_19_s2_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1222), (19, 2, 1, 838)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c1_pass :
    ∀ e ∈ tableRppWLin_19_s2_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1347), (19, 3, 1, 1347), (19, 3, 2, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c2_pass :
    ∀ e ∈ tableRppWLin_19_s2_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1413), (19, 4, 1, 1413), (19, 4, 2, 1413), (19, 4, 3, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c3_pass :
    ∀ e ∈ tableRppWLin_19_s2_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1434), (19, 5, 1, 1434), (19, 5, 2, 1434), (19, 5, 3, 1434), (19, 5, 4, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c4_pass :
    ∀ e ∈ tableRppWLin_19_s2_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1419), (19, 6, 1, 1419), (19, 6, 2, 1419), (19, 6, 3, 1419), (19, 6, 4, 1419),
   (19, 6, 5, 1178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c5_pass :
    ∀ e ∈ tableRppWLin_19_s2_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1376), (19, 7, 1, 1376), (19, 7, 2, 1376), (19, 7, 3, 1376), (19, 7, 4, 1376),
   (19, 7, 5, 1376), (19, 7, 6, 1163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c6_pass :
    ∀ e ∈ tableRppWLin_19_s2_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1310), (19, 8, 1, 1310), (19, 8, 2, 1310), (19, 8, 3, 1310), (19, 8, 4, 1310),
   (19, 8, 5, 1310), (19, 8, 6, 1310), (19, 8, 7, 1120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c7_pass :
    ∀ e ∈ tableRppWLin_19_s2_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1226), (19, 9, 1, 1226), (19, 9, 2, 1226), (19, 9, 3, 1226), (19, 9, 4, 1226),
   (19, 9, 5, 1226), (19, 9, 6, 1226), (19, 9, 7, 1226), (19, 9, 8, 1054)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c8_pass :
    ∀ e ∈ tableRppWLin_19_s2_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1127), (19, 10, 1, 1127), (19, 10, 2, 1127), (19, 10, 3, 1127), (19, 10, 4, 1127),
   (19, 10, 5, 1127), (19, 10, 6, 1127), (19, 10, 7, 1127), (19, 10, 8, 1127), (19, 10, 9, 970)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c9_pass :
    ∀ e ∈ tableRppWLin_19_s2_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1016), (19, 11, 1, 1016), (19, 11, 2, 1016), (19, 11, 3, 1016), (19, 11, 4, 1016),
   (19, 11, 5, 1016), (19, 11, 6, 1016), (19, 11, 7, 1016), (19, 11, 8, 1016), (19, 11, 9, 1016),
   (19, 11, 10, 871)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c10_pass :
    ∀ e ∈ tableRppWLin_19_s2_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 895), (19, 12, 1, 895), (19, 12, 2, 895), (19, 12, 3, 895), (19, 12, 4, 895),
   (19, 12, 5, 895), (19, 12, 6, 895), (19, 12, 7, 895), (19, 12, 8, 895), (19, 12, 9, 895),
   (19, 12, 10, 895), (19, 12, 11, 760)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c11_pass :
    ∀ e ∈ tableRppWLin_19_s2_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 768), (19, 13, 1, 768), (19, 13, 2, 768), (19, 13, 3, 768), (19, 13, 4, 768),
   (19, 13, 5, 768), (19, 13, 6, 768), (19, 13, 7, 768), (19, 13, 8, 768), (19, 13, 9, 768),
   (19, 13, 10, 768), (19, 13, 11, 768)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c12_pass :
    ∀ e ∈ tableRppWLin_19_s2_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c13_pass :
    ∀ e ∈ tableRppWLin_19_s2_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 635), (19, 14, 1, 635), (19, 14, 2, 635), (19, 14, 3, 635), (19, 14, 4, 635),
   (19, 14, 5, 635), (19, 14, 6, 635), (19, 14, 7, 635), (19, 14, 8, 635), (19, 14, 9, 635),
   (19, 14, 10, 635), (19, 14, 11, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c14_pass :
    ∀ e ∈ tableRppWLin_19_s2_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 635), (19, 14, 13, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c15_pass :
    ∀ e ∈ tableRppWLin_19_s2_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 501), (19, 15, 1, 501), (19, 15, 2, 501), (19, 15, 3, 501), (19, 15, 4, 501),
   (19, 15, 5, 501), (19, 15, 6, 501), (19, 15, 7, 501), (19, 15, 8, 501), (19, 15, 9, 501),
   (19, 15, 10, 501), (19, 15, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c16_pass :
    ∀ e ∈ tableRppWLin_19_s2_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 501), (19, 15, 13, 501), (19, 15, 14, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c17_pass :
    ∀ e ∈ tableRppWLin_19_s2_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 368), (19, 16, 1, 368), (19, 16, 2, 368), (19, 16, 3, 368), (19, 16, 4, 368),
   (19, 16, 5, 368), (19, 16, 6, 368), (19, 16, 7, 368), (19, 16, 8, 368), (19, 16, 9, 368),
   (19, 16, 10, 368), (19, 16, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c18_pass :
    ∀ e ∈ tableRppWLin_19_s2_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c18 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 368), (19, 16, 13, 368), (19, 16, 14, 326), (19, 16, 15, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c19_pass :
    ∀ e ∈ tableRppWLin_19_s2_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c19 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c20_pass :
    ∀ e ∈ tableRppWLin_19_s2_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c20 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s2_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 154), (19, 17, 16, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s2_c21_pass :
    ∀ e ∈ tableRppWLin_19_s2_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s2_c21 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [23/20, 5/4]`, `M = 256`. -/
def tableRppWLin_19_s2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s2_c0, tableRppWLin_19_s2_c1, tableRppWLin_19_s2_c2, tableRppWLin_19_s2_c3, tableRppWLin_19_s2_c4, tableRppWLin_19_s2_c5, tableRppWLin_19_s2_c6, tableRppWLin_19_s2_c7, tableRppWLin_19_s2_c8, tableRppWLin_19_s2_c9, tableRppWLin_19_s2_c10, tableRppWLin_19_s2_c11, tableRppWLin_19_s2_c12, tableRppWLin_19_s2_c13, tableRppWLin_19_s2_c14, tableRppWLin_19_s2_c15, tableRppWLin_19_s2_c16, tableRppWLin_19_s2_c17, tableRppWLin_19_s2_c18, tableRppWLin_19_s2_c19, tableRppWLin_19_s2_c20, tableRppWLin_19_s2_c21].flatten

theorem tableRppWLin_19_s2_pass :
    ∀ e ∈ tableRppWLin_19_s2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_19_s2, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s2_c0_pass e hel
  · exact tableRppWLin_19_s2_c1_pass e hel
  · exact tableRppWLin_19_s2_c2_pass e hel
  · exact tableRppWLin_19_s2_c3_pass e hel
  · exact tableRppWLin_19_s2_c4_pass e hel
  · exact tableRppWLin_19_s2_c5_pass e hel
  · exact tableRppWLin_19_s2_c6_pass e hel
  · exact tableRppWLin_19_s2_c7_pass e hel
  · exact tableRppWLin_19_s2_c8_pass e hel
  · exact tableRppWLin_19_s2_c9_pass e hel
  · exact tableRppWLin_19_s2_c10_pass e hel
  · exact tableRppWLin_19_s2_c11_pass e hel
  · exact tableRppWLin_19_s2_c12_pass e hel
  · exact tableRppWLin_19_s2_c13_pass e hel
  · exact tableRppWLin_19_s2_c14_pass e hel
  · exact tableRppWLin_19_s2_c15_pass e hel
  · exact tableRppWLin_19_s2_c16_pass e hel
  · exact tableRppWLin_19_s2_c17_pass e hel
  · exact tableRppWLin_19_s2_c18_pass e hel
  · exact tableRppWLin_19_s2_c19_pass e hel
  · exact tableRppWLin_19_s2_c20_pass e hel
  · exact tableRppWLin_19_s2_c21_pass e hel

def tableRppWLin_19_s3_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c0_pass :
    ∀ e ∈ tableRppWLin_19_s3_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1222), (19, 2, 1, 851)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c1_pass :
    ∀ e ∈ tableRppWLin_19_s3_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c2_pass :
    ∀ e ∈ tableRppWLin_19_s3_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1413), (19, 4, 1, 1413), (19, 4, 2, 1413), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c3_pass :
    ∀ e ∈ tableRppWLin_19_s3_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1433), (19, 5, 1, 1433), (19, 5, 2, 1433), (19, 5, 3, 1433), (19, 5, 4, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c4_pass :
    ∀ e ∈ tableRppWLin_19_s3_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1419), (19, 6, 1, 1419), (19, 6, 2, 1419), (19, 6, 3, 1419), (19, 6, 4, 1419),
   (19, 6, 5, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c5_pass :
    ∀ e ∈ tableRppWLin_19_s3_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1376), (19, 7, 1, 1376), (19, 7, 2, 1376), (19, 7, 3, 1376), (19, 7, 4, 1376),
   (19, 7, 5, 1376), (19, 7, 6, 1163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c6_pass :
    ∀ e ∈ tableRppWLin_19_s3_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1310), (19, 8, 1, 1310), (19, 8, 2, 1310), (19, 8, 3, 1310), (19, 8, 4, 1310),
   (19, 8, 5, 1310), (19, 8, 6, 1310), (19, 8, 7, 1120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c7_pass :
    ∀ e ∈ tableRppWLin_19_s3_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1226), (19, 9, 1, 1226), (19, 9, 2, 1226), (19, 9, 3, 1226), (19, 9, 4, 1226),
   (19, 9, 5, 1226), (19, 9, 6, 1226), (19, 9, 7, 1226), (19, 9, 8, 1054)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c8_pass :
    ∀ e ∈ tableRppWLin_19_s3_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1127), (19, 10, 1, 1127), (19, 10, 2, 1127), (19, 10, 3, 1127), (19, 10, 4, 1127),
   (19, 10, 5, 1127), (19, 10, 6, 1127), (19, 10, 7, 1127), (19, 10, 8, 1127), (19, 10, 9, 970)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c9_pass :
    ∀ e ∈ tableRppWLin_19_s3_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1015), (19, 11, 1, 1015), (19, 11, 2, 1015), (19, 11, 3, 1015), (19, 11, 4, 1015),
   (19, 11, 5, 1015), (19, 11, 6, 1015), (19, 11, 7, 1015), (19, 11, 8, 1015), (19, 11, 9, 1015),
   (19, 11, 10, 871)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c10_pass :
    ∀ e ∈ tableRppWLin_19_s3_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 895), (19, 12, 1, 895), (19, 12, 2, 895), (19, 12, 3, 895), (19, 12, 4, 895),
   (19, 12, 5, 895), (19, 12, 6, 895), (19, 12, 7, 895), (19, 12, 8, 895), (19, 12, 9, 895),
   (19, 12, 10, 895), (19, 12, 11, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c11_pass :
    ∀ e ∈ tableRppWLin_19_s3_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 767), (19, 13, 1, 767), (19, 13, 2, 767), (19, 13, 3, 767), (19, 13, 4, 767),
   (19, 13, 5, 767), (19, 13, 6, 767), (19, 13, 7, 767), (19, 13, 8, 767), (19, 13, 9, 767),
   (19, 13, 10, 767), (19, 13, 11, 767)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c12_pass :
    ∀ e ∈ tableRppWLin_19_s3_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c13_pass :
    ∀ e ∈ tableRppWLin_19_s3_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 634), (19, 14, 1, 634), (19, 14, 2, 634), (19, 14, 3, 634), (19, 14, 4, 634),
   (19, 14, 5, 634), (19, 14, 6, 634), (19, 14, 7, 634), (19, 14, 8, 634), (19, 14, 9, 634),
   (19, 14, 10, 634), (19, 14, 11, 634)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c14_pass :
    ∀ e ∈ tableRppWLin_19_s3_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 634), (19, 14, 13, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c15_pass :
    ∀ e ∈ tableRppWLin_19_s3_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 500), (19, 15, 1, 500), (19, 15, 2, 500), (19, 15, 3, 500), (19, 15, 4, 500),
   (19, 15, 5, 500), (19, 15, 6, 500), (19, 15, 7, 500), (19, 15, 8, 500), (19, 15, 9, 500),
   (19, 15, 10, 500), (19, 15, 11, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c16_pass :
    ∀ e ∈ tableRppWLin_19_s3_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 500), (19, 15, 13, 500), (19, 15, 14, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c17_pass :
    ∀ e ∈ tableRppWLin_19_s3_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 367), (19, 16, 1, 367), (19, 16, 2, 367), (19, 16, 3, 367), (19, 16, 4, 367),
   (19, 16, 5, 367), (19, 16, 6, 367), (19, 16, 7, 367), (19, 16, 8, 367), (19, 16, 9, 367),
   (19, 16, 10, 367), (19, 16, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c18_pass :
    ∀ e ∈ tableRppWLin_19_s3_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c18 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 367), (19, 16, 13, 367), (19, 16, 14, 325), (19, 16, 15, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c19_pass :
    ∀ e ∈ tableRppWLin_19_s3_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c19 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c20_pass :
    ∀ e ∈ tableRppWLin_19_s3_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c20 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s3_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 153), (19, 17, 16, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s3_c21_pass :
    ∀ e ∈ tableRppWLin_19_s3_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s3_c21 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [5/4, 27/20]`, `M = 256`. -/
def tableRppWLin_19_s3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s3_c0, tableRppWLin_19_s3_c1, tableRppWLin_19_s3_c2, tableRppWLin_19_s3_c3, tableRppWLin_19_s3_c4, tableRppWLin_19_s3_c5, tableRppWLin_19_s3_c6, tableRppWLin_19_s3_c7, tableRppWLin_19_s3_c8, tableRppWLin_19_s3_c9, tableRppWLin_19_s3_c10, tableRppWLin_19_s3_c11, tableRppWLin_19_s3_c12, tableRppWLin_19_s3_c13, tableRppWLin_19_s3_c14, tableRppWLin_19_s3_c15, tableRppWLin_19_s3_c16, tableRppWLin_19_s3_c17, tableRppWLin_19_s3_c18, tableRppWLin_19_s3_c19, tableRppWLin_19_s3_c20, tableRppWLin_19_s3_c21].flatten

theorem tableRppWLin_19_s3_pass :
    ∀ e ∈ tableRppWLin_19_s3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s3, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s3_c0_pass e hel
  · exact tableRppWLin_19_s3_c1_pass e hel
  · exact tableRppWLin_19_s3_c2_pass e hel
  · exact tableRppWLin_19_s3_c3_pass e hel
  · exact tableRppWLin_19_s3_c4_pass e hel
  · exact tableRppWLin_19_s3_c5_pass e hel
  · exact tableRppWLin_19_s3_c6_pass e hel
  · exact tableRppWLin_19_s3_c7_pass e hel
  · exact tableRppWLin_19_s3_c8_pass e hel
  · exact tableRppWLin_19_s3_c9_pass e hel
  · exact tableRppWLin_19_s3_c10_pass e hel
  · exact tableRppWLin_19_s3_c11_pass e hel
  · exact tableRppWLin_19_s3_c12_pass e hel
  · exact tableRppWLin_19_s3_c13_pass e hel
  · exact tableRppWLin_19_s3_c14_pass e hel
  · exact tableRppWLin_19_s3_c15_pass e hel
  · exact tableRppWLin_19_s3_c16_pass e hel
  · exact tableRppWLin_19_s3_c17_pass e hel
  · exact tableRppWLin_19_s3_c18_pass e hel
  · exact tableRppWLin_19_s3_c19_pass e hel
  · exact tableRppWLin_19_s3_c20_pass e hel
  · exact tableRppWLin_19_s3_c21_pass e hel

def tableRppWLin_19_s4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c0_pass :
    ∀ e ∈ tableRppWLin_19_s4_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1222), (19, 2, 1, 860)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c1_pass :
    ∀ e ∈ tableRppWLin_19_s4_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c2_pass :
    ∀ e ∈ tableRppWLin_19_s4_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1412), (19, 4, 1, 1412), (19, 4, 2, 1412), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c3_pass :
    ∀ e ∈ tableRppWLin_19_s4_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1433), (19, 5, 1, 1433), (19, 5, 2, 1433), (19, 5, 3, 1433), (19, 5, 4, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c4_pass :
    ∀ e ∈ tableRppWLin_19_s4_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1419), (19, 6, 1, 1419), (19, 6, 2, 1419), (19, 6, 3, 1419), (19, 6, 4, 1419),
   (19, 6, 5, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c5_pass :
    ∀ e ∈ tableRppWLin_19_s4_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1376), (19, 7, 1, 1376), (19, 7, 2, 1376), (19, 7, 3, 1376), (19, 7, 4, 1376),
   (19, 7, 5, 1376), (19, 7, 6, 1163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c6_pass :
    ∀ e ∈ tableRppWLin_19_s4_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1310), (19, 8, 1, 1310), (19, 8, 2, 1310), (19, 8, 3, 1310), (19, 8, 4, 1310),
   (19, 8, 5, 1310), (19, 8, 6, 1310), (19, 8, 7, 1120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c7_pass :
    ∀ e ∈ tableRppWLin_19_s4_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1225), (19, 9, 1, 1225), (19, 9, 2, 1225), (19, 9, 3, 1225), (19, 9, 4, 1225),
   (19, 9, 5, 1225), (19, 9, 6, 1225), (19, 9, 7, 1225), (19, 9, 8, 1054)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c8_pass :
    ∀ e ∈ tableRppWLin_19_s4_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1126), (19, 10, 1, 1126), (19, 10, 2, 1126), (19, 10, 3, 1126), (19, 10, 4, 1126),
   (19, 10, 5, 1126), (19, 10, 6, 1126), (19, 10, 7, 1126), (19, 10, 8, 1126), (19, 10, 9, 969)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c9_pass :
    ∀ e ∈ tableRppWLin_19_s4_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1015), (19, 11, 1, 1015), (19, 11, 2, 1015), (19, 11, 3, 1015), (19, 11, 4, 1015),
   (19, 11, 5, 1015), (19, 11, 6, 1015), (19, 11, 7, 1015), (19, 11, 8, 1015), (19, 11, 9, 1015),
   (19, 11, 10, 870)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c10_pass :
    ∀ e ∈ tableRppWLin_19_s4_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 894), (19, 12, 1, 894), (19, 12, 2, 894), (19, 12, 3, 894), (19, 12, 4, 894),
   (19, 12, 5, 894), (19, 12, 6, 894), (19, 12, 7, 894), (19, 12, 8, 894), (19, 12, 9, 894),
   (19, 12, 10, 894), (19, 12, 11, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c11_pass :
    ∀ e ∈ tableRppWLin_19_s4_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 767), (19, 13, 1, 767), (19, 13, 2, 767), (19, 13, 3, 767), (19, 13, 4, 767),
   (19, 13, 5, 767), (19, 13, 6, 767), (19, 13, 7, 767), (19, 13, 8, 767), (19, 13, 9, 767),
   (19, 13, 10, 767), (19, 13, 11, 767)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c12_pass :
    ∀ e ∈ tableRppWLin_19_s4_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c13_pass :
    ∀ e ∈ tableRppWLin_19_s4_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 634), (19, 14, 1, 634), (19, 14, 2, 634), (19, 14, 3, 634), (19, 14, 4, 634),
   (19, 14, 5, 634), (19, 14, 6, 634), (19, 14, 7, 634), (19, 14, 8, 634), (19, 14, 9, 634),
   (19, 14, 10, 634), (19, 14, 11, 634)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c14_pass :
    ∀ e ∈ tableRppWLin_19_s4_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 634), (19, 14, 13, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c15_pass :
    ∀ e ∈ tableRppWLin_19_s4_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 499), (19, 15, 1, 499), (19, 15, 2, 499), (19, 15, 3, 499), (19, 15, 4, 499),
   (19, 15, 5, 499), (19, 15, 6, 499), (19, 15, 7, 499), (19, 15, 8, 499), (19, 15, 9, 499),
   (19, 15, 10, 499), (19, 15, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c16_pass :
    ∀ e ∈ tableRppWLin_19_s4_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 499), (19, 15, 13, 499), (19, 15, 14, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c17_pass :
    ∀ e ∈ tableRppWLin_19_s4_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 366), (19, 16, 1, 366), (19, 16, 2, 366), (19, 16, 3, 366), (19, 16, 4, 366),
   (19, 16, 5, 366), (19, 16, 6, 366), (19, 16, 7, 366), (19, 16, 8, 366), (19, 16, 9, 366),
   (19, 16, 10, 366), (19, 16, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c18_pass :
    ∀ e ∈ tableRppWLin_19_s4_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c18 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 366), (19, 16, 13, 366), (19, 16, 14, 325), (19, 16, 15, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c19_pass :
    ∀ e ∈ tableRppWLin_19_s4_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c19 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c20_pass :
    ∀ e ∈ tableRppWLin_19_s4_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c20 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s4_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 153), (19, 17, 16, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s4_c21_pass :
    ∀ e ∈ tableRppWLin_19_s4_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s4_c21 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [27/20, 7/5]`, `M = 256`. -/
def tableRppWLin_19_s4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s4_c0, tableRppWLin_19_s4_c1, tableRppWLin_19_s4_c2, tableRppWLin_19_s4_c3, tableRppWLin_19_s4_c4, tableRppWLin_19_s4_c5, tableRppWLin_19_s4_c6, tableRppWLin_19_s4_c7, tableRppWLin_19_s4_c8, tableRppWLin_19_s4_c9, tableRppWLin_19_s4_c10, tableRppWLin_19_s4_c11, tableRppWLin_19_s4_c12, tableRppWLin_19_s4_c13, tableRppWLin_19_s4_c14, tableRppWLin_19_s4_c15, tableRppWLin_19_s4_c16, tableRppWLin_19_s4_c17, tableRppWLin_19_s4_c18, tableRppWLin_19_s4_c19, tableRppWLin_19_s4_c20, tableRppWLin_19_s4_c21].flatten

theorem tableRppWLin_19_s4_pass :
    ∀ e ∈ tableRppWLin_19_s4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_19_s4, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s4_c0_pass e hel
  · exact tableRppWLin_19_s4_c1_pass e hel
  · exact tableRppWLin_19_s4_c2_pass e hel
  · exact tableRppWLin_19_s4_c3_pass e hel
  · exact tableRppWLin_19_s4_c4_pass e hel
  · exact tableRppWLin_19_s4_c5_pass e hel
  · exact tableRppWLin_19_s4_c6_pass e hel
  · exact tableRppWLin_19_s4_c7_pass e hel
  · exact tableRppWLin_19_s4_c8_pass e hel
  · exact tableRppWLin_19_s4_c9_pass e hel
  · exact tableRppWLin_19_s4_c10_pass e hel
  · exact tableRppWLin_19_s4_c11_pass e hel
  · exact tableRppWLin_19_s4_c12_pass e hel
  · exact tableRppWLin_19_s4_c13_pass e hel
  · exact tableRppWLin_19_s4_c14_pass e hel
  · exact tableRppWLin_19_s4_c15_pass e hel
  · exact tableRppWLin_19_s4_c16_pass e hel
  · exact tableRppWLin_19_s4_c17_pass e hel
  · exact tableRppWLin_19_s4_c18_pass e hel
  · exact tableRppWLin_19_s4_c19_pass e hel
  · exact tableRppWLin_19_s4_c20_pass e hel
  · exact tableRppWLin_19_s4_c21_pass e hel

def tableRppWLin_19_s5_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c0_pass :
    ∀ e ∈ tableRppWLin_19_s5_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1222), (19, 2, 1, 865)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c1_pass :
    ∀ e ∈ tableRppWLin_19_s5_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c2_pass :
    ∀ e ∈ tableRppWLin_19_s5_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1412), (19, 4, 1, 1412), (19, 4, 2, 1412), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c3_pass :
    ∀ e ∈ tableRppWLin_19_s5_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1433), (19, 5, 1, 1433), (19, 5, 2, 1433), (19, 5, 3, 1433), (19, 5, 4, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c4_pass :
    ∀ e ∈ tableRppWLin_19_s5_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1418), (19, 6, 1, 1418), (19, 6, 2, 1418), (19, 6, 3, 1418), (19, 6, 4, 1418),
   (19, 6, 5, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c5_pass :
    ∀ e ∈ tableRppWLin_19_s5_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1375), (19, 7, 1, 1375), (19, 7, 2, 1375), (19, 7, 3, 1375), (19, 7, 4, 1375),
   (19, 7, 5, 1375), (19, 7, 6, 1162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c6_pass :
    ∀ e ∈ tableRppWLin_19_s5_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1309), (19, 8, 1, 1309), (19, 8, 2, 1309), (19, 8, 3, 1309), (19, 8, 4, 1309),
   (19, 8, 5, 1309), (19, 8, 6, 1309), (19, 8, 7, 1119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c7_pass :
    ∀ e ∈ tableRppWLin_19_s5_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1225), (19, 9, 1, 1225), (19, 9, 2, 1225), (19, 9, 3, 1225), (19, 9, 4, 1225),
   (19, 9, 5, 1225), (19, 9, 6, 1225), (19, 9, 7, 1225), (19, 9, 8, 1053)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c8_pass :
    ∀ e ∈ tableRppWLin_19_s5_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1126), (19, 10, 1, 1126), (19, 10, 2, 1126), (19, 10, 3, 1126), (19, 10, 4, 1126),
   (19, 10, 5, 1126), (19, 10, 6, 1126), (19, 10, 7, 1126), (19, 10, 8, 1126), (19, 10, 9, 969)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c9_pass :
    ∀ e ∈ tableRppWLin_19_s5_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1015), (19, 11, 1, 1015), (19, 11, 2, 1015), (19, 11, 3, 1015), (19, 11, 4, 1015),
   (19, 11, 5, 1015), (19, 11, 6, 1015), (19, 11, 7, 1015), (19, 11, 8, 1015), (19, 11, 9, 1015),
   (19, 11, 10, 870)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c10_pass :
    ∀ e ∈ tableRppWLin_19_s5_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 894), (19, 12, 1, 894), (19, 12, 2, 894), (19, 12, 3, 894), (19, 12, 4, 894),
   (19, 12, 5, 894), (19, 12, 6, 894), (19, 12, 7, 894), (19, 12, 8, 894), (19, 12, 9, 894),
   (19, 12, 10, 894), (19, 12, 11, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c11_pass :
    ∀ e ∈ tableRppWLin_19_s5_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 766), (19, 13, 1, 766), (19, 13, 2, 766), (19, 13, 3, 766), (19, 13, 4, 766),
   (19, 13, 5, 766), (19, 13, 6, 766), (19, 13, 7, 766), (19, 13, 8, 766), (19, 13, 9, 766),
   (19, 13, 10, 766), (19, 13, 11, 766)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c12_pass :
    ∀ e ∈ tableRppWLin_19_s5_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c13_pass :
    ∀ e ∈ tableRppWLin_19_s5_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 634), (19, 14, 1, 634), (19, 14, 2, 634), (19, 14, 3, 634), (19, 14, 4, 634),
   (19, 14, 5, 634), (19, 14, 6, 634), (19, 14, 7, 634), (19, 14, 8, 634), (19, 14, 9, 634),
   (19, 14, 10, 634), (19, 14, 11, 634)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c14_pass :
    ∀ e ∈ tableRppWLin_19_s5_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 634), (19, 14, 13, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c15_pass :
    ∀ e ∈ tableRppWLin_19_s5_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 499), (19, 15, 1, 499), (19, 15, 2, 499), (19, 15, 3, 499), (19, 15, 4, 499),
   (19, 15, 5, 499), (19, 15, 6, 499), (19, 15, 7, 499), (19, 15, 8, 499), (19, 15, 9, 499),
   (19, 15, 10, 499), (19, 15, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c16_pass :
    ∀ e ∈ tableRppWLin_19_s5_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 499), (19, 15, 13, 499), (19, 15, 14, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c17_pass :
    ∀ e ∈ tableRppWLin_19_s5_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 366), (19, 16, 1, 366), (19, 16, 2, 366), (19, 16, 3, 366), (19, 16, 4, 366),
   (19, 16, 5, 366), (19, 16, 6, 366), (19, 16, 7, 366), (19, 16, 8, 366), (19, 16, 9, 366),
   (19, 16, 10, 366), (19, 16, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c18_pass :
    ∀ e ∈ tableRppWLin_19_s5_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 366), (19, 16, 13, 366), (19, 16, 14, 325), (19, 16, 15, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c19_pass :
    ∀ e ∈ tableRppWLin_19_s5_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c20_pass :
    ∀ e ∈ tableRppWLin_19_s5_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s5_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 152), (19, 17, 16, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s5_c21_pass :
    ∀ e ∈ tableRppWLin_19_s5_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s5_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [7/5, 29/20]`, `M = 256`. -/
def tableRppWLin_19_s5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s5_c0, tableRppWLin_19_s5_c1, tableRppWLin_19_s5_c2, tableRppWLin_19_s5_c3, tableRppWLin_19_s5_c4, tableRppWLin_19_s5_c5, tableRppWLin_19_s5_c6, tableRppWLin_19_s5_c7, tableRppWLin_19_s5_c8, tableRppWLin_19_s5_c9, tableRppWLin_19_s5_c10, tableRppWLin_19_s5_c11, tableRppWLin_19_s5_c12, tableRppWLin_19_s5_c13, tableRppWLin_19_s5_c14, tableRppWLin_19_s5_c15, tableRppWLin_19_s5_c16, tableRppWLin_19_s5_c17, tableRppWLin_19_s5_c18, tableRppWLin_19_s5_c19, tableRppWLin_19_s5_c20, tableRppWLin_19_s5_c21].flatten

theorem tableRppWLin_19_s5_pass :
    ∀ e ∈ tableRppWLin_19_s5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s5, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s5_c0_pass e hel
  · exact tableRppWLin_19_s5_c1_pass e hel
  · exact tableRppWLin_19_s5_c2_pass e hel
  · exact tableRppWLin_19_s5_c3_pass e hel
  · exact tableRppWLin_19_s5_c4_pass e hel
  · exact tableRppWLin_19_s5_c5_pass e hel
  · exact tableRppWLin_19_s5_c6_pass e hel
  · exact tableRppWLin_19_s5_c7_pass e hel
  · exact tableRppWLin_19_s5_c8_pass e hel
  · exact tableRppWLin_19_s5_c9_pass e hel
  · exact tableRppWLin_19_s5_c10_pass e hel
  · exact tableRppWLin_19_s5_c11_pass e hel
  · exact tableRppWLin_19_s5_c12_pass e hel
  · exact tableRppWLin_19_s5_c13_pass e hel
  · exact tableRppWLin_19_s5_c14_pass e hel
  · exact tableRppWLin_19_s5_c15_pass e hel
  · exact tableRppWLin_19_s5_c16_pass e hel
  · exact tableRppWLin_19_s5_c17_pass e hel
  · exact tableRppWLin_19_s5_c18_pass e hel
  · exact tableRppWLin_19_s5_c19_pass e hel
  · exact tableRppWLin_19_s5_c20_pass e hel
  · exact tableRppWLin_19_s5_c21_pass e hel

def tableRppWLin_19_s6_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c0_pass :
    ∀ e ∈ tableRppWLin_19_s6_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1223), (19, 2, 1, 870)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c1_pass :
    ∀ e ∈ tableRppWLin_19_s6_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 967)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c2_pass :
    ∀ e ∈ tableRppWLin_19_s6_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1412), (19, 4, 1, 1412), (19, 4, 2, 1412), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c3_pass :
    ∀ e ∈ tableRppWLin_19_s6_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1433), (19, 5, 1, 1433), (19, 5, 2, 1433), (19, 5, 3, 1433), (19, 5, 4, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c4_pass :
    ∀ e ∈ tableRppWLin_19_s6_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1418), (19, 6, 1, 1418), (19, 6, 2, 1418), (19, 6, 3, 1418), (19, 6, 4, 1418),
   (19, 6, 5, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c5_pass :
    ∀ e ∈ tableRppWLin_19_s6_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1375), (19, 7, 1, 1375), (19, 7, 2, 1375), (19, 7, 3, 1375), (19, 7, 4, 1375),
   (19, 7, 5, 1375), (19, 7, 6, 1162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c6_pass :
    ∀ e ∈ tableRppWLin_19_s6_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1309), (19, 8, 1, 1309), (19, 8, 2, 1309), (19, 8, 3, 1309), (19, 8, 4, 1309),
   (19, 8, 5, 1309), (19, 8, 6, 1309), (19, 8, 7, 1119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c7_pass :
    ∀ e ∈ tableRppWLin_19_s6_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1225), (19, 9, 1, 1225), (19, 9, 2, 1225), (19, 9, 3, 1225), (19, 9, 4, 1225),
   (19, 9, 5, 1225), (19, 9, 6, 1225), (19, 9, 7, 1225), (19, 9, 8, 1053)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c8_pass :
    ∀ e ∈ tableRppWLin_19_s6_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1126), (19, 10, 1, 1126), (19, 10, 2, 1126), (19, 10, 3, 1126), (19, 10, 4, 1126),
   (19, 10, 5, 1126), (19, 10, 6, 1126), (19, 10, 7, 1126), (19, 10, 8, 1126), (19, 10, 9, 969)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c9_pass :
    ∀ e ∈ tableRppWLin_19_s6_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1015), (19, 11, 1, 1015), (19, 11, 2, 1015), (19, 11, 3, 1015), (19, 11, 4, 1015),
   (19, 11, 5, 1015), (19, 11, 6, 1015), (19, 11, 7, 1015), (19, 11, 8, 1015), (19, 11, 9, 1015),
   (19, 11, 10, 870)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c10_pass :
    ∀ e ∈ tableRppWLin_19_s6_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 894), (19, 12, 1, 894), (19, 12, 2, 894), (19, 12, 3, 894), (19, 12, 4, 894),
   (19, 12, 5, 894), (19, 12, 6, 894), (19, 12, 7, 894), (19, 12, 8, 894), (19, 12, 9, 894),
   (19, 12, 10, 894), (19, 12, 11, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c11_pass :
    ∀ e ∈ tableRppWLin_19_s6_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 766), (19, 13, 1, 766), (19, 13, 2, 766), (19, 13, 3, 766), (19, 13, 4, 766),
   (19, 13, 5, 766), (19, 13, 6, 766), (19, 13, 7, 766), (19, 13, 8, 766), (19, 13, 9, 766),
   (19, 13, 10, 766), (19, 13, 11, 766)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c12_pass :
    ∀ e ∈ tableRppWLin_19_s6_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c13_pass :
    ∀ e ∈ tableRppWLin_19_s6_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 633), (19, 14, 1, 633), (19, 14, 2, 633), (19, 14, 3, 633), (19, 14, 4, 633),
   (19, 14, 5, 633), (19, 14, 6, 633), (19, 14, 7, 633), (19, 14, 8, 633), (19, 14, 9, 633),
   (19, 14, 10, 633), (19, 14, 11, 633)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c14_pass :
    ∀ e ∈ tableRppWLin_19_s6_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 633), (19, 14, 13, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c15_pass :
    ∀ e ∈ tableRppWLin_19_s6_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 499), (19, 15, 1, 499), (19, 15, 2, 499), (19, 15, 3, 499), (19, 15, 4, 499),
   (19, 15, 5, 499), (19, 15, 6, 499), (19, 15, 7, 499), (19, 15, 8, 499), (19, 15, 9, 499),
   (19, 15, 10, 499), (19, 15, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c16_pass :
    ∀ e ∈ tableRppWLin_19_s6_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 499), (19, 15, 13, 499), (19, 15, 14, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c17_pass :
    ∀ e ∈ tableRppWLin_19_s6_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 365), (19, 16, 1, 365), (19, 16, 2, 365), (19, 16, 3, 365), (19, 16, 4, 365),
   (19, 16, 5, 365), (19, 16, 6, 365), (19, 16, 7, 365), (19, 16, 8, 365), (19, 16, 9, 365),
   (19, 16, 10, 365), (19, 16, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c18_pass :
    ∀ e ∈ tableRppWLin_19_s6_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c18 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 365), (19, 16, 13, 365), (19, 16, 14, 324), (19, 16, 15, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c19_pass :
    ∀ e ∈ tableRppWLin_19_s6_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c19 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c20_pass :
    ∀ e ∈ tableRppWLin_19_s6_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c20 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s6_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 152), (19, 17, 16, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s6_c21_pass :
    ∀ e ∈ tableRppWLin_19_s6_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s6_c21 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [29/20, 3/2]`, `M = 256`. -/
def tableRppWLin_19_s6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s6_c0, tableRppWLin_19_s6_c1, tableRppWLin_19_s6_c2, tableRppWLin_19_s6_c3, tableRppWLin_19_s6_c4, tableRppWLin_19_s6_c5, tableRppWLin_19_s6_c6, tableRppWLin_19_s6_c7, tableRppWLin_19_s6_c8, tableRppWLin_19_s6_c9, tableRppWLin_19_s6_c10, tableRppWLin_19_s6_c11, tableRppWLin_19_s6_c12, tableRppWLin_19_s6_c13, tableRppWLin_19_s6_c14, tableRppWLin_19_s6_c15, tableRppWLin_19_s6_c16, tableRppWLin_19_s6_c17, tableRppWLin_19_s6_c18, tableRppWLin_19_s6_c19, tableRppWLin_19_s6_c20, tableRppWLin_19_s6_c21].flatten

theorem tableRppWLin_19_s6_pass :
    ∀ e ∈ tableRppWLin_19_s6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_19_s6, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s6_c0_pass e hel
  · exact tableRppWLin_19_s6_c1_pass e hel
  · exact tableRppWLin_19_s6_c2_pass e hel
  · exact tableRppWLin_19_s6_c3_pass e hel
  · exact tableRppWLin_19_s6_c4_pass e hel
  · exact tableRppWLin_19_s6_c5_pass e hel
  · exact tableRppWLin_19_s6_c6_pass e hel
  · exact tableRppWLin_19_s6_c7_pass e hel
  · exact tableRppWLin_19_s6_c8_pass e hel
  · exact tableRppWLin_19_s6_c9_pass e hel
  · exact tableRppWLin_19_s6_c10_pass e hel
  · exact tableRppWLin_19_s6_c11_pass e hel
  · exact tableRppWLin_19_s6_c12_pass e hel
  · exact tableRppWLin_19_s6_c13_pass e hel
  · exact tableRppWLin_19_s6_c14_pass e hel
  · exact tableRppWLin_19_s6_c15_pass e hel
  · exact tableRppWLin_19_s6_c16_pass e hel
  · exact tableRppWLin_19_s6_c17_pass e hel
  · exact tableRppWLin_19_s6_c18_pass e hel
  · exact tableRppWLin_19_s6_c19_pass e hel
  · exact tableRppWLin_19_s6_c20_pass e hel
  · exact tableRppWLin_19_s6_c21_pass e hel

def tableRppWLin_19_s7_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c0_pass :
    ∀ e ∈ tableRppWLin_19_s7_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1226), (19, 2, 1, 874)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c1_pass :
    ∀ e ∈ tableRppWLin_19_s7_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 970)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c2_pass :
    ∀ e ∈ tableRppWLin_19_s7_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1412), (19, 4, 1, 1412), (19, 4, 2, 1412), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c3_pass :
    ∀ e ∈ tableRppWLin_19_s7_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1433), (19, 5, 1, 1433), (19, 5, 2, 1433), (19, 5, 3, 1433), (19, 5, 4, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c4_pass :
    ∀ e ∈ tableRppWLin_19_s7_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1418), (19, 6, 1, 1418), (19, 6, 2, 1418), (19, 6, 3, 1418), (19, 6, 4, 1418),
   (19, 6, 5, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c5_pass :
    ∀ e ∈ tableRppWLin_19_s7_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1375), (19, 7, 1, 1375), (19, 7, 2, 1375), (19, 7, 3, 1375), (19, 7, 4, 1375),
   (19, 7, 5, 1375), (19, 7, 6, 1162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c6_pass :
    ∀ e ∈ tableRppWLin_19_s7_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1309), (19, 8, 1, 1309), (19, 8, 2, 1309), (19, 8, 3, 1309), (19, 8, 4, 1309),
   (19, 8, 5, 1309), (19, 8, 6, 1309), (19, 8, 7, 1119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c7_pass :
    ∀ e ∈ tableRppWLin_19_s7_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1225), (19, 9, 1, 1225), (19, 9, 2, 1225), (19, 9, 3, 1225), (19, 9, 4, 1225),
   (19, 9, 5, 1225), (19, 9, 6, 1225), (19, 9, 7, 1225), (19, 9, 8, 1053)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c8_pass :
    ∀ e ∈ tableRppWLin_19_s7_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1125), (19, 10, 1, 1125), (19, 10, 2, 1125), (19, 10, 3, 1125), (19, 10, 4, 1125),
   (19, 10, 5, 1125), (19, 10, 6, 1125), (19, 10, 7, 1125), (19, 10, 8, 1125), (19, 10, 9, 969)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c9_pass :
    ∀ e ∈ tableRppWLin_19_s7_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1014), (19, 11, 1, 1014), (19, 11, 2, 1014), (19, 11, 3, 1014), (19, 11, 4, 1014),
   (19, 11, 5, 1014), (19, 11, 6, 1014), (19, 11, 7, 1014), (19, 11, 8, 1014), (19, 11, 9, 1014),
   (19, 11, 10, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c10_pass :
    ∀ e ∈ tableRppWLin_19_s7_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 894), (19, 12, 1, 894), (19, 12, 2, 894), (19, 12, 3, 894), (19, 12, 4, 894),
   (19, 12, 5, 894), (19, 12, 6, 894), (19, 12, 7, 894), (19, 12, 8, 894), (19, 12, 9, 894),
   (19, 12, 10, 894), (19, 12, 11, 758)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c11_pass :
    ∀ e ∈ tableRppWLin_19_s7_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 766), (19, 13, 1, 766), (19, 13, 2, 766), (19, 13, 3, 766), (19, 13, 4, 766),
   (19, 13, 5, 766), (19, 13, 6, 766), (19, 13, 7, 766), (19, 13, 8, 766), (19, 13, 9, 766),
   (19, 13, 10, 766), (19, 13, 11, 766)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c12_pass :
    ∀ e ∈ tableRppWLin_19_s7_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c13_pass :
    ∀ e ∈ tableRppWLin_19_s7_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 633), (19, 14, 1, 633), (19, 14, 2, 633), (19, 14, 3, 633), (19, 14, 4, 633),
   (19, 14, 5, 633), (19, 14, 6, 633), (19, 14, 7, 633), (19, 14, 8, 633), (19, 14, 9, 633),
   (19, 14, 10, 633), (19, 14, 11, 633)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c14_pass :
    ∀ e ∈ tableRppWLin_19_s7_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 633), (19, 14, 13, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c15_pass :
    ∀ e ∈ tableRppWLin_19_s7_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c15 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 498), (19, 15, 1, 498), (19, 15, 2, 498), (19, 15, 3, 498), (19, 15, 4, 498),
   (19, 15, 5, 498), (19, 15, 6, 498), (19, 15, 7, 498), (19, 15, 8, 498), (19, 15, 9, 498),
   (19, 15, 10, 498), (19, 15, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c16_pass :
    ∀ e ∈ tableRppWLin_19_s7_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c16 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 498), (19, 15, 13, 498), (19, 15, 14, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c17_pass :
    ∀ e ∈ tableRppWLin_19_s7_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c17 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 365), (19, 16, 1, 365), (19, 16, 2, 365), (19, 16, 3, 365), (19, 16, 4, 365),
   (19, 16, 5, 365), (19, 16, 6, 365), (19, 16, 7, 365), (19, 16, 8, 365), (19, 16, 9, 365),
   (19, 16, 10, 365), (19, 16, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c18_pass :
    ∀ e ∈ tableRppWLin_19_s7_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c18 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 365), (19, 16, 13, 365), (19, 16, 14, 324), (19, 16, 15, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c19_pass :
    ∀ e ∈ tableRppWLin_19_s7_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c19 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c20_pass :
    ∀ e ∈ tableRppWLin_19_s7_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c20 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s7_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 151), (19, 17, 16, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s7_c21_pass :
    ∀ e ∈ tableRppWLin_19_s7_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s7_c21 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [3/2, 31/20]`, `M = 256`. -/
def tableRppWLin_19_s7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s7_c0, tableRppWLin_19_s7_c1, tableRppWLin_19_s7_c2, tableRppWLin_19_s7_c3, tableRppWLin_19_s7_c4, tableRppWLin_19_s7_c5, tableRppWLin_19_s7_c6, tableRppWLin_19_s7_c7, tableRppWLin_19_s7_c8, tableRppWLin_19_s7_c9, tableRppWLin_19_s7_c10, tableRppWLin_19_s7_c11, tableRppWLin_19_s7_c12, tableRppWLin_19_s7_c13, tableRppWLin_19_s7_c14, tableRppWLin_19_s7_c15, tableRppWLin_19_s7_c16, tableRppWLin_19_s7_c17, tableRppWLin_19_s7_c18, tableRppWLin_19_s7_c19, tableRppWLin_19_s7_c20, tableRppWLin_19_s7_c21].flatten

theorem tableRppWLin_19_s7_pass :
    ∀ e ∈ tableRppWLin_19_s7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s7, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s7_c0_pass e hel
  · exact tableRppWLin_19_s7_c1_pass e hel
  · exact tableRppWLin_19_s7_c2_pass e hel
  · exact tableRppWLin_19_s7_c3_pass e hel
  · exact tableRppWLin_19_s7_c4_pass e hel
  · exact tableRppWLin_19_s7_c5_pass e hel
  · exact tableRppWLin_19_s7_c6_pass e hel
  · exact tableRppWLin_19_s7_c7_pass e hel
  · exact tableRppWLin_19_s7_c8_pass e hel
  · exact tableRppWLin_19_s7_c9_pass e hel
  · exact tableRppWLin_19_s7_c10_pass e hel
  · exact tableRppWLin_19_s7_c11_pass e hel
  · exact tableRppWLin_19_s7_c12_pass e hel
  · exact tableRppWLin_19_s7_c13_pass e hel
  · exact tableRppWLin_19_s7_c14_pass e hel
  · exact tableRppWLin_19_s7_c15_pass e hel
  · exact tableRppWLin_19_s7_c16_pass e hel
  · exact tableRppWLin_19_s7_c17_pass e hel
  · exact tableRppWLin_19_s7_c18_pass e hel
  · exact tableRppWLin_19_s7_c19_pass e hel
  · exact tableRppWLin_19_s7_c20_pass e hel
  · exact tableRppWLin_19_s7_c21_pass e hel

def tableRppWLin_19_s8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c0_pass :
    ∀ e ∈ tableRppWLin_19_s8_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1231), (19, 2, 1, 878)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c1_pass :
    ∀ e ∈ tableRppWLin_19_s8_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 975)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c2_pass :
    ∀ e ∈ tableRppWLin_19_s8_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1412), (19, 4, 1, 1412), (19, 4, 2, 1412), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c3_pass :
    ∀ e ∈ tableRppWLin_19_s8_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1432), (19, 5, 1, 1432), (19, 5, 2, 1432), (19, 5, 3, 1432), (19, 5, 4, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c4_pass :
    ∀ e ∈ tableRppWLin_19_s8_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1418), (19, 6, 1, 1418), (19, 6, 2, 1418), (19, 6, 3, 1418), (19, 6, 4, 1418),
   (19, 6, 5, 1176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c5_pass :
    ∀ e ∈ tableRppWLin_19_s8_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1375), (19, 7, 1, 1375), (19, 7, 2, 1375), (19, 7, 3, 1375), (19, 7, 4, 1375),
   (19, 7, 5, 1375), (19, 7, 6, 1162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c6_pass :
    ∀ e ∈ tableRppWLin_19_s8_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1309), (19, 8, 1, 1309), (19, 8, 2, 1309), (19, 8, 3, 1309), (19, 8, 4, 1309),
   (19, 8, 5, 1309), (19, 8, 6, 1309), (19, 8, 7, 1119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c7_pass :
    ∀ e ∈ tableRppWLin_19_s8_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1224), (19, 9, 1, 1224), (19, 9, 2, 1224), (19, 9, 3, 1224), (19, 9, 4, 1224),
   (19, 9, 5, 1224), (19, 9, 6, 1224), (19, 9, 7, 1224), (19, 9, 8, 1053)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c8_pass :
    ∀ e ∈ tableRppWLin_19_s8_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1125), (19, 10, 1, 1125), (19, 10, 2, 1125), (19, 10, 3, 1125), (19, 10, 4, 1125),
   (19, 10, 5, 1125), (19, 10, 6, 1125), (19, 10, 7, 1125), (19, 10, 8, 1125), (19, 10, 9, 968)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c9_pass :
    ∀ e ∈ tableRppWLin_19_s8_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1014), (19, 11, 1, 1014), (19, 11, 2, 1014), (19, 11, 3, 1014), (19, 11, 4, 1014),
   (19, 11, 5, 1014), (19, 11, 6, 1014), (19, 11, 7, 1014), (19, 11, 8, 1014), (19, 11, 9, 1014),
   (19, 11, 10, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c10_pass :
    ∀ e ∈ tableRppWLin_19_s8_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 893), (19, 12, 1, 893), (19, 12, 2, 893), (19, 12, 3, 893), (19, 12, 4, 893),
   (19, 12, 5, 893), (19, 12, 6, 893), (19, 12, 7, 893), (19, 12, 8, 893), (19, 12, 9, 893),
   (19, 12, 10, 893), (19, 12, 11, 758)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c11_pass :
    ∀ e ∈ tableRppWLin_19_s8_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 765), (19, 13, 1, 765), (19, 13, 2, 765), (19, 13, 3, 765), (19, 13, 4, 765),
   (19, 13, 5, 765), (19, 13, 6, 765), (19, 13, 7, 765), (19, 13, 8, 765), (19, 13, 9, 765),
   (19, 13, 10, 765), (19, 13, 11, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c12_pass :
    ∀ e ∈ tableRppWLin_19_s8_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c13_pass :
    ∀ e ∈ tableRppWLin_19_s8_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 633), (19, 14, 1, 633), (19, 14, 2, 633), (19, 14, 3, 633), (19, 14, 4, 633),
   (19, 14, 5, 633), (19, 14, 6, 633), (19, 14, 7, 633), (19, 14, 8, 633), (19, 14, 9, 633),
   (19, 14, 10, 633), (19, 14, 11, 633)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c14_pass :
    ∀ e ∈ tableRppWLin_19_s8_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 633), (19, 14, 13, 509)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c15_pass :
    ∀ e ∈ tableRppWLin_19_s8_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 498), (19, 15, 1, 498), (19, 15, 2, 498), (19, 15, 3, 498), (19, 15, 4, 498),
   (19, 15, 5, 498), (19, 15, 6, 498), (19, 15, 7, 498), (19, 15, 8, 498), (19, 15, 9, 498),
   (19, 15, 10, 498), (19, 15, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c16_pass :
    ∀ e ∈ tableRppWLin_19_s8_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 498), (19, 15, 13, 498), (19, 15, 14, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c17_pass :
    ∀ e ∈ tableRppWLin_19_s8_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c17 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 365), (19, 16, 1, 365), (19, 16, 2, 365), (19, 16, 3, 365), (19, 16, 4, 365),
   (19, 16, 5, 365), (19, 16, 6, 365), (19, 16, 7, 365), (19, 16, 8, 365), (19, 16, 9, 365),
   (19, 16, 10, 365), (19, 16, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c18_pass :
    ∀ e ∈ tableRppWLin_19_s8_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c18 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 365), (19, 16, 13, 365), (19, 16, 14, 323), (19, 16, 15, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c19_pass :
    ∀ e ∈ tableRppWLin_19_s8_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c19 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c20_pass :
    ∀ e ∈ tableRppWLin_19_s8_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c20 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s8_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 151), (19, 17, 16, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s8_c21_pass :
    ∀ e ∈ tableRppWLin_19_s8_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s8_c21 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [31/20, 8/5]`, `M = 256`. -/
def tableRppWLin_19_s8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s8_c0, tableRppWLin_19_s8_c1, tableRppWLin_19_s8_c2, tableRppWLin_19_s8_c3, tableRppWLin_19_s8_c4, tableRppWLin_19_s8_c5, tableRppWLin_19_s8_c6, tableRppWLin_19_s8_c7, tableRppWLin_19_s8_c8, tableRppWLin_19_s8_c9, tableRppWLin_19_s8_c10, tableRppWLin_19_s8_c11, tableRppWLin_19_s8_c12, tableRppWLin_19_s8_c13, tableRppWLin_19_s8_c14, tableRppWLin_19_s8_c15, tableRppWLin_19_s8_c16, tableRppWLin_19_s8_c17, tableRppWLin_19_s8_c18, tableRppWLin_19_s8_c19, tableRppWLin_19_s8_c20, tableRppWLin_19_s8_c21].flatten

theorem tableRppWLin_19_s8_pass :
    ∀ e ∈ tableRppWLin_19_s8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_19_s8, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s8_c0_pass e hel
  · exact tableRppWLin_19_s8_c1_pass e hel
  · exact tableRppWLin_19_s8_c2_pass e hel
  · exact tableRppWLin_19_s8_c3_pass e hel
  · exact tableRppWLin_19_s8_c4_pass e hel
  · exact tableRppWLin_19_s8_c5_pass e hel
  · exact tableRppWLin_19_s8_c6_pass e hel
  · exact tableRppWLin_19_s8_c7_pass e hel
  · exact tableRppWLin_19_s8_c8_pass e hel
  · exact tableRppWLin_19_s8_c9_pass e hel
  · exact tableRppWLin_19_s8_c10_pass e hel
  · exact tableRppWLin_19_s8_c11_pass e hel
  · exact tableRppWLin_19_s8_c12_pass e hel
  · exact tableRppWLin_19_s8_c13_pass e hel
  · exact tableRppWLin_19_s8_c14_pass e hel
  · exact tableRppWLin_19_s8_c15_pass e hel
  · exact tableRppWLin_19_s8_c16_pass e hel
  · exact tableRppWLin_19_s8_c17_pass e hel
  · exact tableRppWLin_19_s8_c18_pass e hel
  · exact tableRppWLin_19_s8_c19_pass e hel
  · exact tableRppWLin_19_s8_c20_pass e hel
  · exact tableRppWLin_19_s8_c21_pass e hel

def tableRppWLin_19_s9_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c0_pass :
    ∀ e ∈ tableRppWLin_19_s9_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1236), (19, 2, 1, 882)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c1_pass :
    ∀ e ∈ tableRppWLin_19_s9_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1345), (19, 3, 1, 1345), (19, 3, 2, 980)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c2_pass :
    ∀ e ∈ tableRppWLin_19_s9_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1411), (19, 4, 1, 1411), (19, 4, 2, 1411), (19, 4, 3, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c3_pass :
    ∀ e ∈ tableRppWLin_19_s9_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1432), (19, 5, 1, 1432), (19, 5, 2, 1432), (19, 5, 3, 1432), (19, 5, 4, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c4_pass :
    ∀ e ∈ tableRppWLin_19_s9_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1417), (19, 6, 1, 1417), (19, 6, 2, 1417), (19, 6, 3, 1417), (19, 6, 4, 1417),
   (19, 6, 5, 1176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c5_pass :
    ∀ e ∈ tableRppWLin_19_s9_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1374), (19, 7, 1, 1374), (19, 7, 2, 1374), (19, 7, 3, 1374), (19, 7, 4, 1374),
   (19, 7, 5, 1374), (19, 7, 6, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c6_pass :
    ∀ e ∈ tableRppWLin_19_s9_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1309), (19, 8, 1, 1309), (19, 8, 2, 1309), (19, 8, 3, 1309), (19, 8, 4, 1309),
   (19, 8, 5, 1309), (19, 8, 6, 1309), (19, 8, 7, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c7_pass :
    ∀ e ∈ tableRppWLin_19_s9_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1224), (19, 9, 1, 1224), (19, 9, 2, 1224), (19, 9, 3, 1224), (19, 9, 4, 1224),
   (19, 9, 5, 1224), (19, 9, 6, 1224), (19, 9, 7, 1224), (19, 9, 8, 1053)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c8_pass :
    ∀ e ∈ tableRppWLin_19_s9_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1125), (19, 10, 1, 1125), (19, 10, 2, 1125), (19, 10, 3, 1125), (19, 10, 4, 1125),
   (19, 10, 5, 1125), (19, 10, 6, 1125), (19, 10, 7, 1125), (19, 10, 8, 1125), (19, 10, 9, 968)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c9_pass :
    ∀ e ∈ tableRppWLin_19_s9_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1014), (19, 11, 1, 1014), (19, 11, 2, 1014), (19, 11, 3, 1014), (19, 11, 4, 1014),
   (19, 11, 5, 1014), (19, 11, 6, 1014), (19, 11, 7, 1014), (19, 11, 8, 1014), (19, 11, 9, 1014),
   (19, 11, 10, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c10_pass :
    ∀ e ∈ tableRppWLin_19_s9_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 893), (19, 12, 1, 893), (19, 12, 2, 893), (19, 12, 3, 893), (19, 12, 4, 893),
   (19, 12, 5, 893), (19, 12, 6, 893), (19, 12, 7, 893), (19, 12, 8, 893), (19, 12, 9, 893),
   (19, 12, 10, 893), (19, 12, 11, 758)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c11_pass :
    ∀ e ∈ tableRppWLin_19_s9_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 765), (19, 13, 1, 765), (19, 13, 2, 765), (19, 13, 3, 765), (19, 13, 4, 765),
   (19, 13, 5, 765), (19, 13, 6, 765), (19, 13, 7, 765), (19, 13, 8, 765), (19, 13, 9, 765),
   (19, 13, 10, 765), (19, 13, 11, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c12_pass :
    ∀ e ∈ tableRppWLin_19_s9_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c13_pass :
    ∀ e ∈ tableRppWLin_19_s9_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 632), (19, 14, 1, 632), (19, 14, 2, 632), (19, 14, 3, 632), (19, 14, 4, 632),
   (19, 14, 5, 632), (19, 14, 6, 632), (19, 14, 7, 632), (19, 14, 8, 632), (19, 14, 9, 632),
   (19, 14, 10, 632), (19, 14, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c14_pass :
    ∀ e ∈ tableRppWLin_19_s9_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 632), (19, 14, 13, 509)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c15_pass :
    ∀ e ∈ tableRppWLin_19_s9_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c15 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 498), (19, 15, 1, 498), (19, 15, 2, 498), (19, 15, 3, 498), (19, 15, 4, 498),
   (19, 15, 5, 498), (19, 15, 6, 498), (19, 15, 7, 498), (19, 15, 8, 498), (19, 15, 9, 498),
   (19, 15, 10, 498), (19, 15, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c16_pass :
    ∀ e ∈ tableRppWLin_19_s9_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c16 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 498), (19, 15, 13, 498), (19, 15, 14, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c17_pass :
    ∀ e ∈ tableRppWLin_19_s9_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c17 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 364), (19, 16, 1, 364), (19, 16, 2, 364), (19, 16, 3, 364), (19, 16, 4, 364),
   (19, 16, 5, 364), (19, 16, 6, 364), (19, 16, 7, 364), (19, 16, 8, 364), (19, 16, 9, 364),
   (19, 16, 10, 364), (19, 16, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c18_pass :
    ∀ e ∈ tableRppWLin_19_s9_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c18 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 364), (19, 16, 13, 364), (19, 16, 14, 323), (19, 16, 15, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c19_pass :
    ∀ e ∈ tableRppWLin_19_s9_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c19 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c20_pass :
    ∀ e ∈ tableRppWLin_19_s9_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c20 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s9_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 150), (19, 17, 16, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s9_c21_pass :
    ∀ e ∈ tableRppWLin_19_s9_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s9_c21 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [8/5, 33/20]`, `M = 256`. -/
def tableRppWLin_19_s9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s9_c0, tableRppWLin_19_s9_c1, tableRppWLin_19_s9_c2, tableRppWLin_19_s9_c3, tableRppWLin_19_s9_c4, tableRppWLin_19_s9_c5, tableRppWLin_19_s9_c6, tableRppWLin_19_s9_c7, tableRppWLin_19_s9_c8, tableRppWLin_19_s9_c9, tableRppWLin_19_s9_c10, tableRppWLin_19_s9_c11, tableRppWLin_19_s9_c12, tableRppWLin_19_s9_c13, tableRppWLin_19_s9_c14, tableRppWLin_19_s9_c15, tableRppWLin_19_s9_c16, tableRppWLin_19_s9_c17, tableRppWLin_19_s9_c18, tableRppWLin_19_s9_c19, tableRppWLin_19_s9_c20, tableRppWLin_19_s9_c21].flatten

theorem tableRppWLin_19_s9_pass :
    ∀ e ∈ tableRppWLin_19_s9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s9, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s9_c0_pass e hel
  · exact tableRppWLin_19_s9_c1_pass e hel
  · exact tableRppWLin_19_s9_c2_pass e hel
  · exact tableRppWLin_19_s9_c3_pass e hel
  · exact tableRppWLin_19_s9_c4_pass e hel
  · exact tableRppWLin_19_s9_c5_pass e hel
  · exact tableRppWLin_19_s9_c6_pass e hel
  · exact tableRppWLin_19_s9_c7_pass e hel
  · exact tableRppWLin_19_s9_c8_pass e hel
  · exact tableRppWLin_19_s9_c9_pass e hel
  · exact tableRppWLin_19_s9_c10_pass e hel
  · exact tableRppWLin_19_s9_c11_pass e hel
  · exact tableRppWLin_19_s9_c12_pass e hel
  · exact tableRppWLin_19_s9_c13_pass e hel
  · exact tableRppWLin_19_s9_c14_pass e hel
  · exact tableRppWLin_19_s9_c15_pass e hel
  · exact tableRppWLin_19_s9_c16_pass e hel
  · exact tableRppWLin_19_s9_c17_pass e hel
  · exact tableRppWLin_19_s9_c18_pass e hel
  · exact tableRppWLin_19_s9_c19_pass e hel
  · exact tableRppWLin_19_s9_c20_pass e hel
  · exact tableRppWLin_19_s9_c21_pass e hel

def tableRppWLin_19_s10_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c0_pass :
    ∀ e ∈ tableRppWLin_19_s10_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1240), (19, 2, 1, 884)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c1_pass :
    ∀ e ∈ tableRppWLin_19_s10_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1345), (19, 3, 1, 1345), (19, 3, 2, 984)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c2_pass :
    ∀ e ∈ tableRppWLin_19_s10_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1411), (19, 4, 1, 1411), (19, 4, 2, 1411), (19, 4, 3, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c3_pass :
    ∀ e ∈ tableRppWLin_19_s10_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1432), (19, 5, 1, 1432), (19, 5, 2, 1432), (19, 5, 3, 1432), (19, 5, 4, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c4_pass :
    ∀ e ∈ tableRppWLin_19_s10_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1417), (19, 6, 1, 1417), (19, 6, 2, 1417), (19, 6, 3, 1417), (19, 6, 4, 1417),
   (19, 6, 5, 1176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c5_pass :
    ∀ e ∈ tableRppWLin_19_s10_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1374), (19, 7, 1, 1374), (19, 7, 2, 1374), (19, 7, 3, 1374), (19, 7, 4, 1374),
   (19, 7, 5, 1374), (19, 7, 6, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c6_pass :
    ∀ e ∈ tableRppWLin_19_s10_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1308), (19, 8, 1, 1308), (19, 8, 2, 1308), (19, 8, 3, 1308), (19, 8, 4, 1308),
   (19, 8, 5, 1308), (19, 8, 6, 1308), (19, 8, 7, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c7_pass :
    ∀ e ∈ tableRppWLin_19_s10_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1224), (19, 9, 1, 1224), (19, 9, 2, 1224), (19, 9, 3, 1224), (19, 9, 4, 1224),
   (19, 9, 5, 1224), (19, 9, 6, 1224), (19, 9, 7, 1224), (19, 9, 8, 1052)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c8_pass :
    ∀ e ∈ tableRppWLin_19_s10_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1125), (19, 10, 1, 1125), (19, 10, 2, 1125), (19, 10, 3, 1125), (19, 10, 4, 1125),
   (19, 10, 5, 1125), (19, 10, 6, 1125), (19, 10, 7, 1125), (19, 10, 8, 1125), (19, 10, 9, 968)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c9_pass :
    ∀ e ∈ tableRppWLin_19_s10_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1013), (19, 11, 1, 1013), (19, 11, 2, 1013), (19, 11, 3, 1013), (19, 11, 4, 1013),
   (19, 11, 5, 1013), (19, 11, 6, 1013), (19, 11, 7, 1013), (19, 11, 8, 1013), (19, 11, 9, 1013),
   (19, 11, 10, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c10_pass :
    ∀ e ∈ tableRppWLin_19_s10_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 893), (19, 12, 1, 893), (19, 12, 2, 893), (19, 12, 3, 893), (19, 12, 4, 893),
   (19, 12, 5, 893), (19, 12, 6, 893), (19, 12, 7, 893), (19, 12, 8, 893), (19, 12, 9, 893),
   (19, 12, 10, 893), (19, 12, 11, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c11_pass :
    ∀ e ∈ tableRppWLin_19_s10_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 765), (19, 13, 1, 765), (19, 13, 2, 765), (19, 13, 3, 765), (19, 13, 4, 765),
   (19, 13, 5, 765), (19, 13, 6, 765), (19, 13, 7, 765), (19, 13, 8, 765), (19, 13, 9, 765),
   (19, 13, 10, 765), (19, 13, 11, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c12_pass :
    ∀ e ∈ tableRppWLin_19_s10_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c13_pass :
    ∀ e ∈ tableRppWLin_19_s10_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 632), (19, 14, 1, 632), (19, 14, 2, 632), (19, 14, 3, 632), (19, 14, 4, 632),
   (19, 14, 5, 632), (19, 14, 6, 632), (19, 14, 7, 632), (19, 14, 8, 632), (19, 14, 9, 632),
   (19, 14, 10, 632), (19, 14, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c14_pass :
    ∀ e ∈ tableRppWLin_19_s10_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 632), (19, 14, 13, 509)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c15_pass :
    ∀ e ∈ tableRppWLin_19_s10_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 497), (19, 15, 1, 497), (19, 15, 2, 497), (19, 15, 3, 497), (19, 15, 4, 497),
   (19, 15, 5, 497), (19, 15, 6, 497), (19, 15, 7, 497), (19, 15, 8, 497), (19, 15, 9, 497),
   (19, 15, 10, 497), (19, 15, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c16_pass :
    ∀ e ∈ tableRppWLin_19_s10_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 497), (19, 15, 13, 497), (19, 15, 14, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c17_pass :
    ∀ e ∈ tableRppWLin_19_s10_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c17 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 364), (19, 16, 1, 364), (19, 16, 2, 364), (19, 16, 3, 364), (19, 16, 4, 364),
   (19, 16, 5, 364), (19, 16, 6, 364), (19, 16, 7, 364), (19, 16, 8, 364), (19, 16, 9, 364),
   (19, 16, 10, 364), (19, 16, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c18_pass :
    ∀ e ∈ tableRppWLin_19_s10_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c18 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 364), (19, 16, 13, 364), (19, 16, 14, 323), (19, 16, 15, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c19_pass :
    ∀ e ∈ tableRppWLin_19_s10_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c19 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c20_pass :
    ∀ e ∈ tableRppWLin_19_s10_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c20 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s10_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 150), (19, 17, 16, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s10_c21_pass :
    ∀ e ∈ tableRppWLin_19_s10_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s10_c21 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [33/20, 17/10]`, `M = 256`. -/
def tableRppWLin_19_s10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s10_c0, tableRppWLin_19_s10_c1, tableRppWLin_19_s10_c2, tableRppWLin_19_s10_c3, tableRppWLin_19_s10_c4, tableRppWLin_19_s10_c5, tableRppWLin_19_s10_c6, tableRppWLin_19_s10_c7, tableRppWLin_19_s10_c8, tableRppWLin_19_s10_c9, tableRppWLin_19_s10_c10, tableRppWLin_19_s10_c11, tableRppWLin_19_s10_c12, tableRppWLin_19_s10_c13, tableRppWLin_19_s10_c14, tableRppWLin_19_s10_c15, tableRppWLin_19_s10_c16, tableRppWLin_19_s10_c17, tableRppWLin_19_s10_c18, tableRppWLin_19_s10_c19, tableRppWLin_19_s10_c20, tableRppWLin_19_s10_c21].flatten

theorem tableRppWLin_19_s10_pass :
    ∀ e ∈ tableRppWLin_19_s10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s10, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s10_c0_pass e hel
  · exact tableRppWLin_19_s10_c1_pass e hel
  · exact tableRppWLin_19_s10_c2_pass e hel
  · exact tableRppWLin_19_s10_c3_pass e hel
  · exact tableRppWLin_19_s10_c4_pass e hel
  · exact tableRppWLin_19_s10_c5_pass e hel
  · exact tableRppWLin_19_s10_c6_pass e hel
  · exact tableRppWLin_19_s10_c7_pass e hel
  · exact tableRppWLin_19_s10_c8_pass e hel
  · exact tableRppWLin_19_s10_c9_pass e hel
  · exact tableRppWLin_19_s10_c10_pass e hel
  · exact tableRppWLin_19_s10_c11_pass e hel
  · exact tableRppWLin_19_s10_c12_pass e hel
  · exact tableRppWLin_19_s10_c13_pass e hel
  · exact tableRppWLin_19_s10_c14_pass e hel
  · exact tableRppWLin_19_s10_c15_pass e hel
  · exact tableRppWLin_19_s10_c16_pass e hel
  · exact tableRppWLin_19_s10_c17_pass e hel
  · exact tableRppWLin_19_s10_c18_pass e hel
  · exact tableRppWLin_19_s10_c19_pass e hel
  · exact tableRppWLin_19_s10_c20_pass e hel
  · exact tableRppWLin_19_s10_c21_pass e hel

def tableRppWLin_19_s11_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c0_pass :
    ∀ e ∈ tableRppWLin_19_s11_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1245), (19, 2, 1, 888)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c1_pass :
    ∀ e ∈ tableRppWLin_19_s11_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1345), (19, 3, 1, 1345), (19, 3, 2, 989)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c2_pass :
    ∀ e ∈ tableRppWLin_19_s11_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1411), (19, 4, 1, 1411), (19, 4, 2, 1411), (19, 4, 3, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c3_pass :
    ∀ e ∈ tableRppWLin_19_s11_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1432), (19, 5, 1, 1432), (19, 5, 2, 1432), (19, 5, 3, 1432), (19, 5, 4, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c4_pass :
    ∀ e ∈ tableRppWLin_19_s11_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1417), (19, 6, 1, 1417), (19, 6, 2, 1417), (19, 6, 3, 1417), (19, 6, 4, 1417),
   (19, 6, 5, 1176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c5_pass :
    ∀ e ∈ tableRppWLin_19_s11_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1374), (19, 7, 1, 1374), (19, 7, 2, 1374), (19, 7, 3, 1374), (19, 7, 4, 1374),
   (19, 7, 5, 1374), (19, 7, 6, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c6_pass :
    ∀ e ∈ tableRppWLin_19_s11_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1308), (19, 8, 1, 1308), (19, 8, 2, 1308), (19, 8, 3, 1308), (19, 8, 4, 1308),
   (19, 8, 5, 1308), (19, 8, 6, 1308), (19, 8, 7, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c7_pass :
    ∀ e ∈ tableRppWLin_19_s11_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1224), (19, 9, 1, 1224), (19, 9, 2, 1224), (19, 9, 3, 1224), (19, 9, 4, 1224),
   (19, 9, 5, 1224), (19, 9, 6, 1224), (19, 9, 7, 1224), (19, 9, 8, 1052)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c8_pass :
    ∀ e ∈ tableRppWLin_19_s11_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1124), (19, 10, 1, 1124), (19, 10, 2, 1124), (19, 10, 3, 1124), (19, 10, 4, 1124),
   (19, 10, 5, 1124), (19, 10, 6, 1124), (19, 10, 7, 1124), (19, 10, 8, 1124), (19, 10, 9, 968)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c9_pass :
    ∀ e ∈ tableRppWLin_19_s11_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1013), (19, 11, 1, 1013), (19, 11, 2, 1013), (19, 11, 3, 1013), (19, 11, 4, 1013),
   (19, 11, 5, 1013), (19, 11, 6, 1013), (19, 11, 7, 1013), (19, 11, 8, 1013), (19, 11, 9, 1013),
   (19, 11, 10, 868)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c10_pass :
    ∀ e ∈ tableRppWLin_19_s11_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 892), (19, 12, 1, 892), (19, 12, 2, 892), (19, 12, 3, 892), (19, 12, 4, 892),
   (19, 12, 5, 892), (19, 12, 6, 892), (19, 12, 7, 892), (19, 12, 8, 892), (19, 12, 9, 892),
   (19, 12, 10, 892), (19, 12, 11, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c11_pass :
    ∀ e ∈ tableRppWLin_19_s11_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 764), (19, 13, 1, 764), (19, 13, 2, 764), (19, 13, 3, 764), (19, 13, 4, 764),
   (19, 13, 5, 764), (19, 13, 6, 764), (19, 13, 7, 764), (19, 13, 8, 764), (19, 13, 9, 764),
   (19, 13, 10, 764), (19, 13, 11, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c12_pass :
    ∀ e ∈ tableRppWLin_19_s11_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c13_pass :
    ∀ e ∈ tableRppWLin_19_s11_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 632), (19, 14, 1, 632), (19, 14, 2, 632), (19, 14, 3, 632), (19, 14, 4, 632),
   (19, 14, 5, 632), (19, 14, 6, 632), (19, 14, 7, 632), (19, 14, 8, 632), (19, 14, 9, 632),
   (19, 14, 10, 632), (19, 14, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c14_pass :
    ∀ e ∈ tableRppWLin_19_s11_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 632), (19, 14, 13, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c15_pass :
    ∀ e ∈ tableRppWLin_19_s11_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 497), (19, 15, 1, 497), (19, 15, 2, 497), (19, 15, 3, 497), (19, 15, 4, 497),
   (19, 15, 5, 497), (19, 15, 6, 497), (19, 15, 7, 497), (19, 15, 8, 497), (19, 15, 9, 497),
   (19, 15, 10, 497), (19, 15, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c16_pass :
    ∀ e ∈ tableRppWLin_19_s11_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 497), (19, 15, 13, 497), (19, 15, 14, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c17_pass :
    ∀ e ∈ tableRppWLin_19_s11_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c17 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 363), (19, 16, 1, 363), (19, 16, 2, 363), (19, 16, 3, 363), (19, 16, 4, 363),
   (19, 16, 5, 363), (19, 16, 6, 363), (19, 16, 7, 363), (19, 16, 8, 363), (19, 16, 9, 363),
   (19, 16, 10, 363), (19, 16, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c18_pass :
    ∀ e ∈ tableRppWLin_19_s11_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c18 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 363), (19, 16, 13, 363), (19, 16, 14, 322), (19, 16, 15, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c19_pass :
    ∀ e ∈ tableRppWLin_19_s11_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c19 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c20_pass :
    ∀ e ∈ tableRppWLin_19_s11_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c20 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s11_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 149), (19, 17, 16, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s11_c21_pass :
    ∀ e ∈ tableRppWLin_19_s11_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s11_c21 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [17/10, 7/4]`, `M = 256`. -/
def tableRppWLin_19_s11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s11_c0, tableRppWLin_19_s11_c1, tableRppWLin_19_s11_c2, tableRppWLin_19_s11_c3, tableRppWLin_19_s11_c4, tableRppWLin_19_s11_c5, tableRppWLin_19_s11_c6, tableRppWLin_19_s11_c7, tableRppWLin_19_s11_c8, tableRppWLin_19_s11_c9, tableRppWLin_19_s11_c10, tableRppWLin_19_s11_c11, tableRppWLin_19_s11_c12, tableRppWLin_19_s11_c13, tableRppWLin_19_s11_c14, tableRppWLin_19_s11_c15, tableRppWLin_19_s11_c16, tableRppWLin_19_s11_c17, tableRppWLin_19_s11_c18, tableRppWLin_19_s11_c19, tableRppWLin_19_s11_c20, tableRppWLin_19_s11_c21].flatten

theorem tableRppWLin_19_s11_pass :
    ∀ e ∈ tableRppWLin_19_s11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_19_s11, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s11_c0_pass e hel
  · exact tableRppWLin_19_s11_c1_pass e hel
  · exact tableRppWLin_19_s11_c2_pass e hel
  · exact tableRppWLin_19_s11_c3_pass e hel
  · exact tableRppWLin_19_s11_c4_pass e hel
  · exact tableRppWLin_19_s11_c5_pass e hel
  · exact tableRppWLin_19_s11_c6_pass e hel
  · exact tableRppWLin_19_s11_c7_pass e hel
  · exact tableRppWLin_19_s11_c8_pass e hel
  · exact tableRppWLin_19_s11_c9_pass e hel
  · exact tableRppWLin_19_s11_c10_pass e hel
  · exact tableRppWLin_19_s11_c11_pass e hel
  · exact tableRppWLin_19_s11_c12_pass e hel
  · exact tableRppWLin_19_s11_c13_pass e hel
  · exact tableRppWLin_19_s11_c14_pass e hel
  · exact tableRppWLin_19_s11_c15_pass e hel
  · exact tableRppWLin_19_s11_c16_pass e hel
  · exact tableRppWLin_19_s11_c17_pass e hel
  · exact tableRppWLin_19_s11_c18_pass e hel
  · exact tableRppWLin_19_s11_c19_pass e hel
  · exact tableRppWLin_19_s11_c20_pass e hel
  · exact tableRppWLin_19_s11_c21_pass e hel

def tableRppWLin_19_s12_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c0_pass :
    ∀ e ∈ tableRppWLin_19_s12_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1245), (19, 2, 1, 888)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c1_pass :
    ∀ e ∈ tableRppWLin_19_s12_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1345), (19, 3, 1, 1345), (19, 3, 2, 989)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c2_pass :
    ∀ e ∈ tableRppWLin_19_s12_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1411), (19, 4, 1, 1411), (19, 4, 2, 1411), (19, 4, 3, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c3_pass :
    ∀ e ∈ tableRppWLin_19_s12_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1432), (19, 5, 1, 1432), (19, 5, 2, 1432), (19, 5, 3, 1432), (19, 5, 4, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c4_pass :
    ∀ e ∈ tableRppWLin_19_s12_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1417), (19, 6, 1, 1417), (19, 6, 2, 1417), (19, 6, 3, 1417), (19, 6, 4, 1417),
   (19, 6, 5, 1176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c5_pass :
    ∀ e ∈ tableRppWLin_19_s12_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1374), (19, 7, 1, 1374), (19, 7, 2, 1374), (19, 7, 3, 1374), (19, 7, 4, 1374),
   (19, 7, 5, 1374), (19, 7, 6, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c6_pass :
    ∀ e ∈ tableRppWLin_19_s12_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1308), (19, 8, 1, 1308), (19, 8, 2, 1308), (19, 8, 3, 1308), (19, 8, 4, 1308),
   (19, 8, 5, 1308), (19, 8, 6, 1308), (19, 8, 7, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c7_pass :
    ∀ e ∈ tableRppWLin_19_s12_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1223), (19, 9, 1, 1223), (19, 9, 2, 1223), (19, 9, 3, 1223), (19, 9, 4, 1223),
   (19, 9, 5, 1223), (19, 9, 6, 1223), (19, 9, 7, 1223), (19, 9, 8, 1052)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c8_pass :
    ∀ e ∈ tableRppWLin_19_s12_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1124), (19, 10, 1, 1124), (19, 10, 2, 1124), (19, 10, 3, 1124), (19, 10, 4, 1124),
   (19, 10, 5, 1124), (19, 10, 6, 1124), (19, 10, 7, 1124), (19, 10, 8, 1124), (19, 10, 9, 967)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c9_pass :
    ∀ e ∈ tableRppWLin_19_s12_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1013), (19, 11, 1, 1013), (19, 11, 2, 1013), (19, 11, 3, 1013), (19, 11, 4, 1013),
   (19, 11, 5, 1013), (19, 11, 6, 1013), (19, 11, 7, 1013), (19, 11, 8, 1013), (19, 11, 9, 1013),
   (19, 11, 10, 868)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c10_pass :
    ∀ e ∈ tableRppWLin_19_s12_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 892), (19, 12, 1, 892), (19, 12, 2, 892), (19, 12, 3, 892), (19, 12, 4, 892),
   (19, 12, 5, 892), (19, 12, 6, 892), (19, 12, 7, 892), (19, 12, 8, 892), (19, 12, 9, 892),
   (19, 12, 10, 892), (19, 12, 11, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c11_pass :
    ∀ e ∈ tableRppWLin_19_s12_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 764), (19, 13, 1, 764), (19, 13, 2, 764), (19, 13, 3, 764), (19, 13, 4, 764),
   (19, 13, 5, 764), (19, 13, 6, 764), (19, 13, 7, 764), (19, 13, 8, 764), (19, 13, 9, 764),
   (19, 13, 10, 764), (19, 13, 11, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c12_pass :
    ∀ e ∈ tableRppWLin_19_s12_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c13_pass :
    ∀ e ∈ tableRppWLin_19_s12_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 631), (19, 14, 1, 631), (19, 14, 2, 631), (19, 14, 3, 631), (19, 14, 4, 631),
   (19, 14, 5, 631), (19, 14, 6, 631), (19, 14, 7, 631), (19, 14, 8, 631), (19, 14, 9, 631),
   (19, 14, 10, 631), (19, 14, 11, 631)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c14_pass :
    ∀ e ∈ tableRppWLin_19_s12_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 631), (19, 14, 13, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c15_pass :
    ∀ e ∈ tableRppWLin_19_s12_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 497), (19, 15, 1, 497), (19, 15, 2, 497), (19, 15, 3, 497), (19, 15, 4, 497),
   (19, 15, 5, 497), (19, 15, 6, 497), (19, 15, 7, 497), (19, 15, 8, 497), (19, 15, 9, 497),
   (19, 15, 10, 497), (19, 15, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c16_pass :
    ∀ e ∈ tableRppWLin_19_s12_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 497), (19, 15, 13, 497), (19, 15, 14, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c17_pass :
    ∀ e ∈ tableRppWLin_19_s12_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c17 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 363), (19, 16, 1, 363), (19, 16, 2, 363), (19, 16, 3, 363), (19, 16, 4, 363),
   (19, 16, 5, 363), (19, 16, 6, 363), (19, 16, 7, 363), (19, 16, 8, 363), (19, 16, 9, 363),
   (19, 16, 10, 363), (19, 16, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c18_pass :
    ∀ e ∈ tableRppWLin_19_s12_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c18 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 363), (19, 16, 13, 363), (19, 16, 14, 322), (19, 16, 15, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c19_pass :
    ∀ e ∈ tableRppWLin_19_s12_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c19 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c20_pass :
    ∀ e ∈ tableRppWLin_19_s12_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c20 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_19_s12_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 149), (19, 17, 16, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s12_c21_pass :
    ∀ e ∈ tableRppWLin_19_s12_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s12_c21 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [17/10, 9/5]`, `M = 256`. -/
def tableRppWLin_19_s12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s12_c0, tableRppWLin_19_s12_c1, tableRppWLin_19_s12_c2, tableRppWLin_19_s12_c3, tableRppWLin_19_s12_c4, tableRppWLin_19_s12_c5, tableRppWLin_19_s12_c6, tableRppWLin_19_s12_c7, tableRppWLin_19_s12_c8, tableRppWLin_19_s12_c9, tableRppWLin_19_s12_c10, tableRppWLin_19_s12_c11, tableRppWLin_19_s12_c12, tableRppWLin_19_s12_c13, tableRppWLin_19_s12_c14, tableRppWLin_19_s12_c15, tableRppWLin_19_s12_c16, tableRppWLin_19_s12_c17, tableRppWLin_19_s12_c18, tableRppWLin_19_s12_c19, tableRppWLin_19_s12_c20, tableRppWLin_19_s12_c21].flatten

theorem tableRppWLin_19_s12_pass :
    ∀ e ∈ tableRppWLin_19_s12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_19_s12, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s12_c0_pass e hel
  · exact tableRppWLin_19_s12_c1_pass e hel
  · exact tableRppWLin_19_s12_c2_pass e hel
  · exact tableRppWLin_19_s12_c3_pass e hel
  · exact tableRppWLin_19_s12_c4_pass e hel
  · exact tableRppWLin_19_s12_c5_pass e hel
  · exact tableRppWLin_19_s12_c6_pass e hel
  · exact tableRppWLin_19_s12_c7_pass e hel
  · exact tableRppWLin_19_s12_c8_pass e hel
  · exact tableRppWLin_19_s12_c9_pass e hel
  · exact tableRppWLin_19_s12_c10_pass e hel
  · exact tableRppWLin_19_s12_c11_pass e hel
  · exact tableRppWLin_19_s12_c12_pass e hel
  · exact tableRppWLin_19_s12_c13_pass e hel
  · exact tableRppWLin_19_s12_c14_pass e hel
  · exact tableRppWLin_19_s12_c15_pass e hel
  · exact tableRppWLin_19_s12_c16_pass e hel
  · exact tableRppWLin_19_s12_c17_pass e hel
  · exact tableRppWLin_19_s12_c18_pass e hel
  · exact tableRppWLin_19_s12_c19_pass e hel
  · exact tableRppWLin_19_s12_c20_pass e hel
  · exact tableRppWLin_19_s12_c21_pass e hel

def tableRppWLin_19_s13_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c0_pass :
    ∀ e ∈ tableRppWLin_19_s13_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1250), (19, 2, 1, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c1_pass :
    ∀ e ∈ tableRppWLin_19_s13_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1345), (19, 3, 1, 1345), (19, 3, 2, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c2_pass :
    ∀ e ∈ tableRppWLin_19_s13_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1411), (19, 4, 1, 1411), (19, 4, 2, 1411), (19, 4, 3, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c3_pass :
    ∀ e ∈ tableRppWLin_19_s13_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1431), (19, 5, 1, 1431), (19, 5, 2, 1431), (19, 5, 3, 1431), (19, 5, 4, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c4_pass :
    ∀ e ∈ tableRppWLin_19_s13_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1417), (19, 6, 1, 1417), (19, 6, 2, 1417), (19, 6, 3, 1417), (19, 6, 4, 1417),
   (19, 6, 5, 1175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c5_pass :
    ∀ e ∈ tableRppWLin_19_s13_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1373), (19, 7, 1, 1373), (19, 7, 2, 1373), (19, 7, 3, 1373), (19, 7, 4, 1373),
   (19, 7, 5, 1373), (19, 7, 6, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c6_pass :
    ∀ e ∈ tableRppWLin_19_s13_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1308), (19, 8, 1, 1308), (19, 8, 2, 1308), (19, 8, 3, 1308), (19, 8, 4, 1308),
   (19, 8, 5, 1308), (19, 8, 6, 1308), (19, 8, 7, 1117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c7_pass :
    ∀ e ∈ tableRppWLin_19_s13_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1223), (19, 9, 1, 1223), (19, 9, 2, 1223), (19, 9, 3, 1223), (19, 9, 4, 1223),
   (19, 9, 5, 1223), (19, 9, 6, 1223), (19, 9, 7, 1223), (19, 9, 8, 1052)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c8_pass :
    ∀ e ∈ tableRppWLin_19_s13_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1124), (19, 10, 1, 1124), (19, 10, 2, 1124), (19, 10, 3, 1124), (19, 10, 4, 1124),
   (19, 10, 5, 1124), (19, 10, 6, 1124), (19, 10, 7, 1124), (19, 10, 8, 1124), (19, 10, 9, 967)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c9_pass :
    ∀ e ∈ tableRppWLin_19_s13_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1013), (19, 11, 1, 1013), (19, 11, 2, 1013), (19, 11, 3, 1013), (19, 11, 4, 1013),
   (19, 11, 5, 1013), (19, 11, 6, 1013), (19, 11, 7, 1013), (19, 11, 8, 1013), (19, 11, 9, 1013),
   (19, 11, 10, 868)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c10_pass :
    ∀ e ∈ tableRppWLin_19_s13_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 892), (19, 12, 1, 892), (19, 12, 2, 892), (19, 12, 3, 892), (19, 12, 4, 892),
   (19, 12, 5, 892), (19, 12, 6, 892), (19, 12, 7, 892), (19, 12, 8, 892), (19, 12, 9, 892),
   (19, 12, 10, 892), (19, 12, 11, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c11_pass :
    ∀ e ∈ tableRppWLin_19_s13_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 764), (19, 13, 1, 764), (19, 13, 2, 764), (19, 13, 3, 764), (19, 13, 4, 764),
   (19, 13, 5, 764), (19, 13, 6, 764), (19, 13, 7, 764), (19, 13, 8, 764), (19, 13, 9, 764),
   (19, 13, 10, 764), (19, 13, 11, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c12_pass :
    ∀ e ∈ tableRppWLin_19_s13_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c13_pass :
    ∀ e ∈ tableRppWLin_19_s13_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 631), (19, 14, 1, 631), (19, 14, 2, 631), (19, 14, 3, 631), (19, 14, 4, 631),
   (19, 14, 5, 631), (19, 14, 6, 631), (19, 14, 7, 631), (19, 14, 8, 631), (19, 14, 9, 631),
   (19, 14, 10, 631), (19, 14, 11, 631)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c14_pass :
    ∀ e ∈ tableRppWLin_19_s13_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 631), (19, 14, 13, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c15_pass :
    ∀ e ∈ tableRppWLin_19_s13_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 496), (19, 15, 1, 496), (19, 15, 2, 496), (19, 15, 3, 496), (19, 15, 4, 496),
   (19, 15, 5, 496), (19, 15, 6, 496), (19, 15, 7, 496), (19, 15, 8, 496), (19, 15, 9, 496),
   (19, 15, 10, 496), (19, 15, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c16_pass :
    ∀ e ∈ tableRppWLin_19_s13_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 496), (19, 15, 13, 496), (19, 15, 14, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c17_pass :
    ∀ e ∈ tableRppWLin_19_s13_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 363), (19, 16, 1, 363), (19, 16, 2, 363), (19, 16, 3, 363), (19, 16, 4, 363),
   (19, 16, 5, 363), (19, 16, 6, 363), (19, 16, 7, 363), (19, 16, 8, 363), (19, 16, 9, 363),
   (19, 16, 10, 363), (19, 16, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c18_pass :
    ∀ e ∈ tableRppWLin_19_s13_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 363), (19, 16, 13, 363), (19, 16, 14, 321), (19, 16, 15, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c19_pass :
    ∀ e ∈ tableRppWLin_19_s13_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c20_pass :
    ∀ e ∈ tableRppWLin_19_s13_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s13_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 149), (19, 17, 16, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s13_c21_pass :
    ∀ e ∈ tableRppWLin_19_s13_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s13_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [7/4, 37/20]`, `M = 256`. -/
def tableRppWLin_19_s13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s13_c0, tableRppWLin_19_s13_c1, tableRppWLin_19_s13_c2, tableRppWLin_19_s13_c3, tableRppWLin_19_s13_c4, tableRppWLin_19_s13_c5, tableRppWLin_19_s13_c6, tableRppWLin_19_s13_c7, tableRppWLin_19_s13_c8, tableRppWLin_19_s13_c9, tableRppWLin_19_s13_c10, tableRppWLin_19_s13_c11, tableRppWLin_19_s13_c12, tableRppWLin_19_s13_c13, tableRppWLin_19_s13_c14, tableRppWLin_19_s13_c15, tableRppWLin_19_s13_c16, tableRppWLin_19_s13_c17, tableRppWLin_19_s13_c18, tableRppWLin_19_s13_c19, tableRppWLin_19_s13_c20, tableRppWLin_19_s13_c21].flatten

theorem tableRppWLin_19_s13_pass :
    ∀ e ∈ tableRppWLin_19_s13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s13, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s13_c0_pass e hel
  · exact tableRppWLin_19_s13_c1_pass e hel
  · exact tableRppWLin_19_s13_c2_pass e hel
  · exact tableRppWLin_19_s13_c3_pass e hel
  · exact tableRppWLin_19_s13_c4_pass e hel
  · exact tableRppWLin_19_s13_c5_pass e hel
  · exact tableRppWLin_19_s13_c6_pass e hel
  · exact tableRppWLin_19_s13_c7_pass e hel
  · exact tableRppWLin_19_s13_c8_pass e hel
  · exact tableRppWLin_19_s13_c9_pass e hel
  · exact tableRppWLin_19_s13_c10_pass e hel
  · exact tableRppWLin_19_s13_c11_pass e hel
  · exact tableRppWLin_19_s13_c12_pass e hel
  · exact tableRppWLin_19_s13_c13_pass e hel
  · exact tableRppWLin_19_s13_c14_pass e hel
  · exact tableRppWLin_19_s13_c15_pass e hel
  · exact tableRppWLin_19_s13_c16_pass e hel
  · exact tableRppWLin_19_s13_c17_pass e hel
  · exact tableRppWLin_19_s13_c18_pass e hel
  · exact tableRppWLin_19_s13_c19_pass e hel
  · exact tableRppWLin_19_s13_c20_pass e hel
  · exact tableRppWLin_19_s13_c21_pass e hel

def tableRppWLin_19_s14_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c0_pass :
    ∀ e ∈ tableRppWLin_19_s14_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1255), (19, 2, 1, 894)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c1_pass :
    ∀ e ∈ tableRppWLin_19_s14_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1345), (19, 3, 1, 1345), (19, 3, 2, 999)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c2_pass :
    ∀ e ∈ tableRppWLin_19_s14_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1410), (19, 4, 1, 1410), (19, 4, 2, 1410), (19, 4, 3, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c3_pass :
    ∀ e ∈ tableRppWLin_19_s14_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1431), (19, 5, 1, 1431), (19, 5, 2, 1431), (19, 5, 3, 1431), (19, 5, 4, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c4_pass :
    ∀ e ∈ tableRppWLin_19_s14_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1416), (19, 6, 1, 1416), (19, 6, 2, 1416), (19, 6, 3, 1416), (19, 6, 4, 1416),
   (19, 6, 5, 1175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c5_pass :
    ∀ e ∈ tableRppWLin_19_s14_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1373), (19, 7, 1, 1373), (19, 7, 2, 1373), (19, 7, 3, 1373), (19, 7, 4, 1373),
   (19, 7, 5, 1373), (19, 7, 6, 1160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c6_pass :
    ∀ e ∈ tableRppWLin_19_s14_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1307), (19, 8, 1, 1307), (19, 8, 2, 1307), (19, 8, 3, 1307), (19, 8, 4, 1307),
   (19, 8, 5, 1307), (19, 8, 6, 1307), (19, 8, 7, 1117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c7_pass :
    ∀ e ∈ tableRppWLin_19_s14_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1223), (19, 9, 1, 1223), (19, 9, 2, 1223), (19, 9, 3, 1223), (19, 9, 4, 1223),
   (19, 9, 5, 1223), (19, 9, 6, 1223), (19, 9, 7, 1223), (19, 9, 8, 1051)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c8_pass :
    ∀ e ∈ tableRppWLin_19_s14_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1124), (19, 10, 1, 1124), (19, 10, 2, 1124), (19, 10, 3, 1124), (19, 10, 4, 1124),
   (19, 10, 5, 1124), (19, 10, 6, 1124), (19, 10, 7, 1124), (19, 10, 8, 1124), (19, 10, 9, 967)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c9_pass :
    ∀ e ∈ tableRppWLin_19_s14_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1012), (19, 11, 1, 1012), (19, 11, 2, 1012), (19, 11, 3, 1012), (19, 11, 4, 1012),
   (19, 11, 5, 1012), (19, 11, 6, 1012), (19, 11, 7, 1012), (19, 11, 8, 1012), (19, 11, 9, 1012),
   (19, 11, 10, 868)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c10_pass :
    ∀ e ∈ tableRppWLin_19_s14_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 892), (19, 12, 1, 892), (19, 12, 2, 892), (19, 12, 3, 892), (19, 12, 4, 892),
   (19, 12, 5, 892), (19, 12, 6, 892), (19, 12, 7, 892), (19, 12, 8, 892), (19, 12, 9, 892),
   (19, 12, 10, 892), (19, 12, 11, 756)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c11_pass :
    ∀ e ∈ tableRppWLin_19_s14_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 764), (19, 13, 1, 764), (19, 13, 2, 764), (19, 13, 3, 764), (19, 13, 4, 764),
   (19, 13, 5, 764), (19, 13, 6, 764), (19, 13, 7, 764), (19, 13, 8, 764), (19, 13, 9, 764),
   (19, 13, 10, 764), (19, 13, 11, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c12_pass :
    ∀ e ∈ tableRppWLin_19_s14_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c13_pass :
    ∀ e ∈ tableRppWLin_19_s14_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 631), (19, 14, 1, 631), (19, 14, 2, 631), (19, 14, 3, 631), (19, 14, 4, 631),
   (19, 14, 5, 631), (19, 14, 6, 631), (19, 14, 7, 631), (19, 14, 8, 631), (19, 14, 9, 631),
   (19, 14, 10, 631), (19, 14, 11, 631)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c14_pass :
    ∀ e ∈ tableRppWLin_19_s14_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 631), (19, 14, 13, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c15_pass :
    ∀ e ∈ tableRppWLin_19_s14_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 496), (19, 15, 1, 496), (19, 15, 2, 496), (19, 15, 3, 496), (19, 15, 4, 496),
   (19, 15, 5, 496), (19, 15, 6, 496), (19, 15, 7, 496), (19, 15, 8, 496), (19, 15, 9, 496),
   (19, 15, 10, 496), (19, 15, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c16_pass :
    ∀ e ∈ tableRppWLin_19_s14_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 496), (19, 15, 13, 496), (19, 15, 14, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c17_pass :
    ∀ e ∈ tableRppWLin_19_s14_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 362), (19, 16, 1, 362), (19, 16, 2, 362), (19, 16, 3, 362), (19, 16, 4, 362),
   (19, 16, 5, 362), (19, 16, 6, 362), (19, 16, 7, 362), (19, 16, 8, 362), (19, 16, 9, 362),
   (19, 16, 10, 362), (19, 16, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c18_pass :
    ∀ e ∈ tableRppWLin_19_s14_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 362), (19, 16, 13, 362), (19, 16, 14, 321), (19, 16, 15, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c19_pass :
    ∀ e ∈ tableRppWLin_19_s14_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c20_pass :
    ∀ e ∈ tableRppWLin_19_s14_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c20 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s14_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 148), (19, 17, 16, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s14_c21_pass :
    ∀ e ∈ tableRppWLin_19_s14_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s14_c21 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [9/5, 19/10]`, `M = 256`. -/
def tableRppWLin_19_s14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s14_c0, tableRppWLin_19_s14_c1, tableRppWLin_19_s14_c2, tableRppWLin_19_s14_c3, tableRppWLin_19_s14_c4, tableRppWLin_19_s14_c5, tableRppWLin_19_s14_c6, tableRppWLin_19_s14_c7, tableRppWLin_19_s14_c8, tableRppWLin_19_s14_c9, tableRppWLin_19_s14_c10, tableRppWLin_19_s14_c11, tableRppWLin_19_s14_c12, tableRppWLin_19_s14_c13, tableRppWLin_19_s14_c14, tableRppWLin_19_s14_c15, tableRppWLin_19_s14_c16, tableRppWLin_19_s14_c17, tableRppWLin_19_s14_c18, tableRppWLin_19_s14_c19, tableRppWLin_19_s14_c20, tableRppWLin_19_s14_c21].flatten

theorem tableRppWLin_19_s14_pass :
    ∀ e ∈ tableRppWLin_19_s14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s14, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s14_c0_pass e hel
  · exact tableRppWLin_19_s14_c1_pass e hel
  · exact tableRppWLin_19_s14_c2_pass e hel
  · exact tableRppWLin_19_s14_c3_pass e hel
  · exact tableRppWLin_19_s14_c4_pass e hel
  · exact tableRppWLin_19_s14_c5_pass e hel
  · exact tableRppWLin_19_s14_c6_pass e hel
  · exact tableRppWLin_19_s14_c7_pass e hel
  · exact tableRppWLin_19_s14_c8_pass e hel
  · exact tableRppWLin_19_s14_c9_pass e hel
  · exact tableRppWLin_19_s14_c10_pass e hel
  · exact tableRppWLin_19_s14_c11_pass e hel
  · exact tableRppWLin_19_s14_c12_pass e hel
  · exact tableRppWLin_19_s14_c13_pass e hel
  · exact tableRppWLin_19_s14_c14_pass e hel
  · exact tableRppWLin_19_s14_c15_pass e hel
  · exact tableRppWLin_19_s14_c16_pass e hel
  · exact tableRppWLin_19_s14_c17_pass e hel
  · exact tableRppWLin_19_s14_c18_pass e hel
  · exact tableRppWLin_19_s14_c19_pass e hel
  · exact tableRppWLin_19_s14_c20_pass e hel
  · exact tableRppWLin_19_s14_c21_pass e hel

def tableRppWLin_19_s15_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c0_pass :
    ∀ e ∈ tableRppWLin_19_s15_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1260), (19, 2, 1, 897)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c1_pass :
    ∀ e ∈ tableRppWLin_19_s15_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1344), (19, 3, 1, 1344), (19, 3, 2, 1004)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c2_pass :
    ∀ e ∈ tableRppWLin_19_s15_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1410), (19, 4, 1, 1410), (19, 4, 2, 1410), (19, 4, 3, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c3_pass :
    ∀ e ∈ tableRppWLin_19_s15_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1431), (19, 5, 1, 1431), (19, 5, 2, 1431), (19, 5, 3, 1431), (19, 5, 4, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c4_pass :
    ∀ e ∈ tableRppWLin_19_s15_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1416), (19, 6, 1, 1416), (19, 6, 2, 1416), (19, 6, 3, 1416), (19, 6, 4, 1416),
   (19, 6, 5, 1175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c5_pass :
    ∀ e ∈ tableRppWLin_19_s15_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1373), (19, 7, 1, 1373), (19, 7, 2, 1373), (19, 7, 3, 1373), (19, 7, 4, 1373),
   (19, 7, 5, 1373), (19, 7, 6, 1160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c6_pass :
    ∀ e ∈ tableRppWLin_19_s15_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1307), (19, 8, 1, 1307), (19, 8, 2, 1307), (19, 8, 3, 1307), (19, 8, 4, 1307),
   (19, 8, 5, 1307), (19, 8, 6, 1307), (19, 8, 7, 1117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c7_pass :
    ∀ e ∈ tableRppWLin_19_s15_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1223), (19, 9, 1, 1223), (19, 9, 2, 1223), (19, 9, 3, 1223), (19, 9, 4, 1223),
   (19, 9, 5, 1223), (19, 9, 6, 1223), (19, 9, 7, 1223), (19, 9, 8, 1051)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c8_pass :
    ∀ e ∈ tableRppWLin_19_s15_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1123), (19, 10, 1, 1123), (19, 10, 2, 1123), (19, 10, 3, 1123), (19, 10, 4, 1123),
   (19, 10, 5, 1123), (19, 10, 6, 1123), (19, 10, 7, 1123), (19, 10, 8, 1123), (19, 10, 9, 967)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c9_pass :
    ∀ e ∈ tableRppWLin_19_s15_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1012), (19, 11, 1, 1012), (19, 11, 2, 1012), (19, 11, 3, 1012), (19, 11, 4, 1012),
   (19, 11, 5, 1012), (19, 11, 6, 1012), (19, 11, 7, 1012), (19, 11, 8, 1012), (19, 11, 9, 1012),
   (19, 11, 10, 867)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c10_pass :
    ∀ e ∈ tableRppWLin_19_s15_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 891), (19, 12, 1, 891), (19, 12, 2, 891), (19, 12, 3, 891), (19, 12, 4, 891),
   (19, 12, 5, 891), (19, 12, 6, 891), (19, 12, 7, 891), (19, 12, 8, 891), (19, 12, 9, 891),
   (19, 12, 10, 891), (19, 12, 11, 756)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c11_pass :
    ∀ e ∈ tableRppWLin_19_s15_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 763), (19, 13, 1, 763), (19, 13, 2, 763), (19, 13, 3, 763), (19, 13, 4, 763),
   (19, 13, 5, 763), (19, 13, 6, 763), (19, 13, 7, 763), (19, 13, 8, 763), (19, 13, 9, 763),
   (19, 13, 10, 763), (19, 13, 11, 763)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c12_pass :
    ∀ e ∈ tableRppWLin_19_s15_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c13_pass :
    ∀ e ∈ tableRppWLin_19_s15_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 630), (19, 14, 1, 630), (19, 14, 2, 630), (19, 14, 3, 630), (19, 14, 4, 630),
   (19, 14, 5, 630), (19, 14, 6, 630), (19, 14, 7, 630), (19, 14, 8, 630), (19, 14, 9, 630),
   (19, 14, 10, 630), (19, 14, 11, 630)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c14_pass :
    ∀ e ∈ tableRppWLin_19_s15_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 630), (19, 14, 13, 507)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c15_pass :
    ∀ e ∈ tableRppWLin_19_s15_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 495), (19, 15, 1, 495), (19, 15, 2, 495), (19, 15, 3, 495), (19, 15, 4, 495),
   (19, 15, 5, 495), (19, 15, 6, 495), (19, 15, 7, 495), (19, 15, 8, 495), (19, 15, 9, 495),
   (19, 15, 10, 495), (19, 15, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c16_pass :
    ∀ e ∈ tableRppWLin_19_s15_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 495), (19, 15, 13, 495), (19, 15, 14, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c17_pass :
    ∀ e ∈ tableRppWLin_19_s15_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c17 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 362), (19, 16, 1, 362), (19, 16, 2, 362), (19, 16, 3, 362), (19, 16, 4, 362),
   (19, 16, 5, 362), (19, 16, 6, 362), (19, 16, 7, 362), (19, 16, 8, 362), (19, 16, 9, 362),
   (19, 16, 10, 362), (19, 16, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c18_pass :
    ∀ e ∈ tableRppWLin_19_s15_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c18 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 362), (19, 16, 13, 362), (19, 16, 14, 321), (19, 16, 15, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c19_pass :
    ∀ e ∈ tableRppWLin_19_s15_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c19 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c20_pass :
    ∀ e ∈ tableRppWLin_19_s15_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c20 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s15_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 148), (19, 17, 16, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s15_c21_pass :
    ∀ e ∈ tableRppWLin_19_s15_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s15_c21 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [37/20, 39/20]`, `M = 256`. -/
def tableRppWLin_19_s15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s15_c0, tableRppWLin_19_s15_c1, tableRppWLin_19_s15_c2, tableRppWLin_19_s15_c3, tableRppWLin_19_s15_c4, tableRppWLin_19_s15_c5, tableRppWLin_19_s15_c6, tableRppWLin_19_s15_c7, tableRppWLin_19_s15_c8, tableRppWLin_19_s15_c9, tableRppWLin_19_s15_c10, tableRppWLin_19_s15_c11, tableRppWLin_19_s15_c12, tableRppWLin_19_s15_c13, tableRppWLin_19_s15_c14, tableRppWLin_19_s15_c15, tableRppWLin_19_s15_c16, tableRppWLin_19_s15_c17, tableRppWLin_19_s15_c18, tableRppWLin_19_s15_c19, tableRppWLin_19_s15_c20, tableRppWLin_19_s15_c21].flatten

theorem tableRppWLin_19_s15_pass :
    ∀ e ∈ tableRppWLin_19_s15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s15, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s15_c0_pass e hel
  · exact tableRppWLin_19_s15_c1_pass e hel
  · exact tableRppWLin_19_s15_c2_pass e hel
  · exact tableRppWLin_19_s15_c3_pass e hel
  · exact tableRppWLin_19_s15_c4_pass e hel
  · exact tableRppWLin_19_s15_c5_pass e hel
  · exact tableRppWLin_19_s15_c6_pass e hel
  · exact tableRppWLin_19_s15_c7_pass e hel
  · exact tableRppWLin_19_s15_c8_pass e hel
  · exact tableRppWLin_19_s15_c9_pass e hel
  · exact tableRppWLin_19_s15_c10_pass e hel
  · exact tableRppWLin_19_s15_c11_pass e hel
  · exact tableRppWLin_19_s15_c12_pass e hel
  · exact tableRppWLin_19_s15_c13_pass e hel
  · exact tableRppWLin_19_s15_c14_pass e hel
  · exact tableRppWLin_19_s15_c15_pass e hel
  · exact tableRppWLin_19_s15_c16_pass e hel
  · exact tableRppWLin_19_s15_c17_pass e hel
  · exact tableRppWLin_19_s15_c18_pass e hel
  · exact tableRppWLin_19_s15_c19_pass e hel
  · exact tableRppWLin_19_s15_c20_pass e hel
  · exact tableRppWLin_19_s15_c21_pass e hel

def tableRppWLin_19_s16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c0_pass :
    ∀ e ∈ tableRppWLin_19_s16_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1264), (19, 2, 1, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c1_pass :
    ∀ e ∈ tableRppWLin_19_s16_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1344), (19, 3, 1, 1344), (19, 3, 2, 1008)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c2_pass :
    ∀ e ∈ tableRppWLin_19_s16_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1410), (19, 4, 1, 1410), (19, 4, 2, 1410), (19, 4, 3, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c3_pass :
    ∀ e ∈ tableRppWLin_19_s16_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1431), (19, 5, 1, 1431), (19, 5, 2, 1431), (19, 5, 3, 1431), (19, 5, 4, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c4_pass :
    ∀ e ∈ tableRppWLin_19_s16_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1416), (19, 6, 1, 1416), (19, 6, 2, 1416), (19, 6, 3, 1416), (19, 6, 4, 1416),
   (19, 6, 5, 1175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c5_pass :
    ∀ e ∈ tableRppWLin_19_s16_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1373), (19, 7, 1, 1373), (19, 7, 2, 1373), (19, 7, 3, 1373), (19, 7, 4, 1373),
   (19, 7, 5, 1373), (19, 7, 6, 1160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c6_pass :
    ∀ e ∈ tableRppWLin_19_s16_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1307), (19, 8, 1, 1307), (19, 8, 2, 1307), (19, 8, 3, 1307), (19, 8, 4, 1307),
   (19, 8, 5, 1307), (19, 8, 6, 1307), (19, 8, 7, 1117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c7_pass :
    ∀ e ∈ tableRppWLin_19_s16_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1222), (19, 9, 1, 1222), (19, 9, 2, 1222), (19, 9, 3, 1222), (19, 9, 4, 1222),
   (19, 9, 5, 1222), (19, 9, 6, 1222), (19, 9, 7, 1222), (19, 9, 8, 1051)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c8_pass :
    ∀ e ∈ tableRppWLin_19_s16_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1123), (19, 10, 1, 1123), (19, 10, 2, 1123), (19, 10, 3, 1123), (19, 10, 4, 1123),
   (19, 10, 5, 1123), (19, 10, 6, 1123), (19, 10, 7, 1123), (19, 10, 8, 1123), (19, 10, 9, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c9_pass :
    ∀ e ∈ tableRppWLin_19_s16_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1012), (19, 11, 1, 1012), (19, 11, 2, 1012), (19, 11, 3, 1012), (19, 11, 4, 1012),
   (19, 11, 5, 1012), (19, 11, 6, 1012), (19, 11, 7, 1012), (19, 11, 8, 1012), (19, 11, 9, 1012),
   (19, 11, 10, 867)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c10_pass :
    ∀ e ∈ tableRppWLin_19_s16_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 891), (19, 12, 1, 891), (19, 12, 2, 891), (19, 12, 3, 891), (19, 12, 4, 891),
   (19, 12, 5, 891), (19, 12, 6, 891), (19, 12, 7, 891), (19, 12, 8, 891), (19, 12, 9, 891),
   (19, 12, 10, 891), (19, 12, 11, 756)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c11_pass :
    ∀ e ∈ tableRppWLin_19_s16_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 763), (19, 13, 1, 763), (19, 13, 2, 763), (19, 13, 3, 763), (19, 13, 4, 763),
   (19, 13, 5, 763), (19, 13, 6, 763), (19, 13, 7, 763), (19, 13, 8, 763), (19, 13, 9, 763),
   (19, 13, 10, 763), (19, 13, 11, 763)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c12_pass :
    ∀ e ∈ tableRppWLin_19_s16_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c13_pass :
    ∀ e ∈ tableRppWLin_19_s16_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 630), (19, 14, 1, 630), (19, 14, 2, 630), (19, 14, 3, 630), (19, 14, 4, 630),
   (19, 14, 5, 630), (19, 14, 6, 630), (19, 14, 7, 630), (19, 14, 8, 630), (19, 14, 9, 630),
   (19, 14, 10, 630), (19, 14, 11, 630)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c14_pass :
    ∀ e ∈ tableRppWLin_19_s16_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 630), (19, 14, 13, 507)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c15_pass :
    ∀ e ∈ tableRppWLin_19_s16_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 495), (19, 15, 1, 495), (19, 15, 2, 495), (19, 15, 3, 495), (19, 15, 4, 495),
   (19, 15, 5, 495), (19, 15, 6, 495), (19, 15, 7, 495), (19, 15, 8, 495), (19, 15, 9, 495),
   (19, 15, 10, 495), (19, 15, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c16_pass :
    ∀ e ∈ tableRppWLin_19_s16_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c16 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 495), (19, 15, 13, 495), (19, 15, 14, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c17_pass :
    ∀ e ∈ tableRppWLin_19_s16_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c17 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 361), (19, 16, 1, 361), (19, 16, 2, 361), (19, 16, 3, 361), (19, 16, 4, 361),
   (19, 16, 5, 361), (19, 16, 6, 361), (19, 16, 7, 361), (19, 16, 8, 361), (19, 16, 9, 361),
   (19, 16, 10, 361), (19, 16, 11, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c18_pass :
    ∀ e ∈ tableRppWLin_19_s16_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c18 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 361), (19, 16, 13, 361), (19, 16, 14, 320), (19, 16, 15, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c19_pass :
    ∀ e ∈ tableRppWLin_19_s16_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c19 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c20_pass :
    ∀ e ∈ tableRppWLin_19_s16_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c20 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_19_s16_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 147), (19, 17, 16, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s16_c21_pass :
    ∀ e ∈ tableRppWLin_19_s16_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s16_c21 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [19/10, 41/20]`, `M = 256`. -/
def tableRppWLin_19_s16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s16_c0, tableRppWLin_19_s16_c1, tableRppWLin_19_s16_c2, tableRppWLin_19_s16_c3, tableRppWLin_19_s16_c4, tableRppWLin_19_s16_c5, tableRppWLin_19_s16_c6, tableRppWLin_19_s16_c7, tableRppWLin_19_s16_c8, tableRppWLin_19_s16_c9, tableRppWLin_19_s16_c10, tableRppWLin_19_s16_c11, tableRppWLin_19_s16_c12, tableRppWLin_19_s16_c13, tableRppWLin_19_s16_c14, tableRppWLin_19_s16_c15, tableRppWLin_19_s16_c16, tableRppWLin_19_s16_c17, tableRppWLin_19_s16_c18, tableRppWLin_19_s16_c19, tableRppWLin_19_s16_c20, tableRppWLin_19_s16_c21].flatten

theorem tableRppWLin_19_s16_pass :
    ∀ e ∈ tableRppWLin_19_s16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_19_s16, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s16_c0_pass e hel
  · exact tableRppWLin_19_s16_c1_pass e hel
  · exact tableRppWLin_19_s16_c2_pass e hel
  · exact tableRppWLin_19_s16_c3_pass e hel
  · exact tableRppWLin_19_s16_c4_pass e hel
  · exact tableRppWLin_19_s16_c5_pass e hel
  · exact tableRppWLin_19_s16_c6_pass e hel
  · exact tableRppWLin_19_s16_c7_pass e hel
  · exact tableRppWLin_19_s16_c8_pass e hel
  · exact tableRppWLin_19_s16_c9_pass e hel
  · exact tableRppWLin_19_s16_c10_pass e hel
  · exact tableRppWLin_19_s16_c11_pass e hel
  · exact tableRppWLin_19_s16_c12_pass e hel
  · exact tableRppWLin_19_s16_c13_pass e hel
  · exact tableRppWLin_19_s16_c14_pass e hel
  · exact tableRppWLin_19_s16_c15_pass e hel
  · exact tableRppWLin_19_s16_c16_pass e hel
  · exact tableRppWLin_19_s16_c17_pass e hel
  · exact tableRppWLin_19_s16_c18_pass e hel
  · exact tableRppWLin_19_s16_c19_pass e hel
  · exact tableRppWLin_19_s16_c20_pass e hel
  · exact tableRppWLin_19_s16_c21_pass e hel

def tableRppWLin_19_s17_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c0_pass :
    ∀ e ∈ tableRppWLin_19_s17_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1268), (19, 2, 1, 902)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c1_pass :
    ∀ e ∈ tableRppWLin_19_s17_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1344), (19, 3, 1, 1344), (19, 3, 2, 1012)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c2_pass :
    ∀ e ∈ tableRppWLin_19_s17_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1410), (19, 4, 1, 1410), (19, 4, 2, 1410), (19, 4, 3, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c3_pass :
    ∀ e ∈ tableRppWLin_19_s17_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1430), (19, 5, 1, 1430), (19, 5, 2, 1430), (19, 5, 3, 1430), (19, 5, 4, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c4_pass :
    ∀ e ∈ tableRppWLin_19_s17_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1416), (19, 6, 1, 1416), (19, 6, 2, 1416), (19, 6, 3, 1416), (19, 6, 4, 1416),
   (19, 6, 5, 1174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c5_pass :
    ∀ e ∈ tableRppWLin_19_s17_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1372), (19, 7, 1, 1372), (19, 7, 2, 1372), (19, 7, 3, 1372), (19, 7, 4, 1372),
   (19, 7, 5, 1372), (19, 7, 6, 1160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c6_pass :
    ∀ e ∈ tableRppWLin_19_s17_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1306), (19, 8, 1, 1306), (19, 8, 2, 1306), (19, 8, 3, 1306), (19, 8, 4, 1306),
   (19, 8, 5, 1306), (19, 8, 6, 1306), (19, 8, 7, 1116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c7_pass :
    ∀ e ∈ tableRppWLin_19_s17_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1222), (19, 9, 1, 1222), (19, 9, 2, 1222), (19, 9, 3, 1222), (19, 9, 4, 1222),
   (19, 9, 5, 1222), (19, 9, 6, 1222), (19, 9, 7, 1222), (19, 9, 8, 1050)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c8_pass :
    ∀ e ∈ tableRppWLin_19_s17_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1123), (19, 10, 1, 1123), (19, 10, 2, 1123), (19, 10, 3, 1123), (19, 10, 4, 1123),
   (19, 10, 5, 1123), (19, 10, 6, 1123), (19, 10, 7, 1123), (19, 10, 8, 1123), (19, 10, 9, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c9_pass :
    ∀ e ∈ tableRppWLin_19_s17_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1011), (19, 11, 1, 1011), (19, 11, 2, 1011), (19, 11, 3, 1011), (19, 11, 4, 1011),
   (19, 11, 5, 1011), (19, 11, 6, 1011), (19, 11, 7, 1011), (19, 11, 8, 1011), (19, 11, 9, 1011),
   (19, 11, 10, 867)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c10_pass :
    ∀ e ∈ tableRppWLin_19_s17_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 890), (19, 12, 1, 890), (19, 12, 2, 890), (19, 12, 3, 890), (19, 12, 4, 890),
   (19, 12, 5, 890), (19, 12, 6, 890), (19, 12, 7, 890), (19, 12, 8, 890), (19, 12, 9, 890),
   (19, 12, 10, 890), (19, 12, 11, 755)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c11_pass :
    ∀ e ∈ tableRppWLin_19_s17_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 762), (19, 13, 1, 762), (19, 13, 2, 762), (19, 13, 3, 762), (19, 13, 4, 762),
   (19, 13, 5, 762), (19, 13, 6, 762), (19, 13, 7, 762), (19, 13, 8, 762), (19, 13, 9, 762),
   (19, 13, 10, 762), (19, 13, 11, 762)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c12_pass :
    ∀ e ∈ tableRppWLin_19_s17_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 634)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c13_pass :
    ∀ e ∈ tableRppWLin_19_s17_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 629), (19, 14, 1, 629), (19, 14, 2, 629), (19, 14, 3, 629), (19, 14, 4, 629),
   (19, 14, 5, 629), (19, 14, 6, 629), (19, 14, 7, 629), (19, 14, 8, 629), (19, 14, 9, 629),
   (19, 14, 10, 629), (19, 14, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c14_pass :
    ∀ e ∈ tableRppWLin_19_s17_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 629), (19, 14, 13, 506)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c15_pass :
    ∀ e ∈ tableRppWLin_19_s17_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 494), (19, 15, 1, 494), (19, 15, 2, 494), (19, 15, 3, 494), (19, 15, 4, 494),
   (19, 15, 5, 494), (19, 15, 6, 494), (19, 15, 7, 494), (19, 15, 8, 494), (19, 15, 9, 494),
   (19, 15, 10, 494), (19, 15, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c16_pass :
    ∀ e ∈ tableRppWLin_19_s17_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 494), (19, 15, 13, 494), (19, 15, 14, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c17_pass :
    ∀ e ∈ tableRppWLin_19_s17_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c17 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 360), (19, 16, 1, 360), (19, 16, 2, 360), (19, 16, 3, 360), (19, 16, 4, 360),
   (19, 16, 5, 360), (19, 16, 6, 360), (19, 16, 7, 360), (19, 16, 8, 360), (19, 16, 9, 360),
   (19, 16, 10, 360), (19, 16, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c18_pass :
    ∀ e ∈ tableRppWLin_19_s17_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c18 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 360), (19, 16, 13, 360), (19, 16, 14, 319), (19, 16, 15, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c19_pass :
    ∀ e ∈ tableRppWLin_19_s17_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c19 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c20_pass :
    ∀ e ∈ tableRppWLin_19_s17_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c20 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s17_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 167), (19, 17, 15, 146), (19, 17, 16, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s17_c21_pass :
    ∀ e ∈ tableRppWLin_19_s17_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s17_c21 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [39/20, 21/10]`, `M = 256`. -/
def tableRppWLin_19_s17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s17_c0, tableRppWLin_19_s17_c1, tableRppWLin_19_s17_c2, tableRppWLin_19_s17_c3, tableRppWLin_19_s17_c4, tableRppWLin_19_s17_c5, tableRppWLin_19_s17_c6, tableRppWLin_19_s17_c7, tableRppWLin_19_s17_c8, tableRppWLin_19_s17_c9, tableRppWLin_19_s17_c10, tableRppWLin_19_s17_c11, tableRppWLin_19_s17_c12, tableRppWLin_19_s17_c13, tableRppWLin_19_s17_c14, tableRppWLin_19_s17_c15, tableRppWLin_19_s17_c16, tableRppWLin_19_s17_c17, tableRppWLin_19_s17_c18, tableRppWLin_19_s17_c19, tableRppWLin_19_s17_c20, tableRppWLin_19_s17_c21].flatten

theorem tableRppWLin_19_s17_pass :
    ∀ e ∈ tableRppWLin_19_s17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s17, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s17_c0_pass e hel
  · exact tableRppWLin_19_s17_c1_pass e hel
  · exact tableRppWLin_19_s17_c2_pass e hel
  · exact tableRppWLin_19_s17_c3_pass e hel
  · exact tableRppWLin_19_s17_c4_pass e hel
  · exact tableRppWLin_19_s17_c5_pass e hel
  · exact tableRppWLin_19_s17_c6_pass e hel
  · exact tableRppWLin_19_s17_c7_pass e hel
  · exact tableRppWLin_19_s17_c8_pass e hel
  · exact tableRppWLin_19_s17_c9_pass e hel
  · exact tableRppWLin_19_s17_c10_pass e hel
  · exact tableRppWLin_19_s17_c11_pass e hel
  · exact tableRppWLin_19_s17_c12_pass e hel
  · exact tableRppWLin_19_s17_c13_pass e hel
  · exact tableRppWLin_19_s17_c14_pass e hel
  · exact tableRppWLin_19_s17_c15_pass e hel
  · exact tableRppWLin_19_s17_c16_pass e hel
  · exact tableRppWLin_19_s17_c17_pass e hel
  · exact tableRppWLin_19_s17_c18_pass e hel
  · exact tableRppWLin_19_s17_c19_pass e hel
  · exact tableRppWLin_19_s17_c20_pass e hel
  · exact tableRppWLin_19_s17_c21_pass e hel

def tableRppWLin_19_s18_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c0_pass :
    ∀ e ∈ tableRppWLin_19_s18_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1277), (19, 2, 1, 906)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c1_pass :
    ∀ e ∈ tableRppWLin_19_s18_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1344), (19, 3, 1, 1344), (19, 3, 2, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c2_pass :
    ∀ e ∈ tableRppWLin_19_s18_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1409), (19, 4, 1, 1409), (19, 4, 2, 1409), (19, 4, 3, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c3_pass :
    ∀ e ∈ tableRppWLin_19_s18_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1430), (19, 5, 1, 1430), (19, 5, 2, 1430), (19, 5, 3, 1430), (19, 5, 4, 1153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c4_pass :
    ∀ e ∈ tableRppWLin_19_s18_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1415), (19, 6, 1, 1415), (19, 6, 2, 1415), (19, 6, 3, 1415), (19, 6, 4, 1415),
   (19, 6, 5, 1174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c5_pass :
    ∀ e ∈ tableRppWLin_19_s18_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1372), (19, 7, 1, 1372), (19, 7, 2, 1372), (19, 7, 3, 1372), (19, 7, 4, 1372),
   (19, 7, 5, 1372), (19, 7, 6, 1159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c6_pass :
    ∀ e ∈ tableRppWLin_19_s18_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1306), (19, 8, 1, 1306), (19, 8, 2, 1306), (19, 8, 3, 1306), (19, 8, 4, 1306),
   (19, 8, 5, 1306), (19, 8, 6, 1306), (19, 8, 7, 1116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c7_pass :
    ∀ e ∈ tableRppWLin_19_s18_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1221), (19, 9, 1, 1221), (19, 9, 2, 1221), (19, 9, 3, 1221), (19, 9, 4, 1221),
   (19, 9, 5, 1221), (19, 9, 6, 1221), (19, 9, 7, 1221), (19, 9, 8, 1050)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c8_pass :
    ∀ e ∈ tableRppWLin_19_s18_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1122), (19, 10, 1, 1122), (19, 10, 2, 1122), (19, 10, 3, 1122), (19, 10, 4, 1122),
   (19, 10, 5, 1122), (19, 10, 6, 1122), (19, 10, 7, 1122), (19, 10, 8, 1122), (19, 10, 9, 965)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c9_pass :
    ∀ e ∈ tableRppWLin_19_s18_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1010), (19, 11, 1, 1010), (19, 11, 2, 1010), (19, 11, 3, 1010), (19, 11, 4, 1010),
   (19, 11, 5, 1010), (19, 11, 6, 1010), (19, 11, 7, 1010), (19, 11, 8, 1010), (19, 11, 9, 1010),
   (19, 11, 10, 866)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c10_pass :
    ∀ e ∈ tableRppWLin_19_s18_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 890), (19, 12, 1, 890), (19, 12, 2, 890), (19, 12, 3, 890), (19, 12, 4, 890),
   (19, 12, 5, 890), (19, 12, 6, 890), (19, 12, 7, 890), (19, 12, 8, 890), (19, 12, 9, 890),
   (19, 12, 10, 890), (19, 12, 11, 754)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c11_pass :
    ∀ e ∈ tableRppWLin_19_s18_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 761), (19, 13, 1, 761), (19, 13, 2, 761), (19, 13, 3, 761), (19, 13, 4, 761),
   (19, 13, 5, 761), (19, 13, 6, 761), (19, 13, 7, 761), (19, 13, 8, 761), (19, 13, 9, 761),
   (19, 13, 10, 761), (19, 13, 11, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c12_pass :
    ∀ e ∈ tableRppWLin_19_s18_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 634)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c13_pass :
    ∀ e ∈ tableRppWLin_19_s18_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c13 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 628), (19, 14, 1, 628), (19, 14, 2, 628), (19, 14, 3, 628), (19, 14, 4, 628),
   (19, 14, 5, 628), (19, 14, 6, 628), (19, 14, 7, 628), (19, 14, 8, 628), (19, 14, 9, 628),
   (19, 14, 10, 628), (19, 14, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c14_pass :
    ∀ e ∈ tableRppWLin_19_s18_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c14 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 628), (19, 14, 13, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c15_pass :
    ∀ e ∈ tableRppWLin_19_s18_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c15 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 493), (19, 15, 1, 493), (19, 15, 2, 493), (19, 15, 3, 493), (19, 15, 4, 493),
   (19, 15, 5, 493), (19, 15, 6, 493), (19, 15, 7, 493), (19, 15, 8, 493), (19, 15, 9, 493),
   (19, 15, 10, 493), (19, 15, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c16_pass :
    ∀ e ∈ tableRppWLin_19_s18_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c16 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 493), (19, 15, 13, 493), (19, 15, 14, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c17_pass :
    ∀ e ∈ tableRppWLin_19_s18_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c17 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 359), (19, 16, 1, 359), (19, 16, 2, 359), (19, 16, 3, 359), (19, 16, 4, 359),
   (19, 16, 5, 359), (19, 16, 6, 359), (19, 16, 7, 359), (19, 16, 8, 359), (19, 16, 9, 359),
   (19, 16, 10, 359), (19, 16, 11, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c18_pass :
    ∀ e ∈ tableRppWLin_19_s18_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c18 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 359), (19, 16, 13, 359), (19, 16, 14, 318), (19, 16, 15, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c19_pass :
    ∀ e ∈ tableRppWLin_19_s18_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c19 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c20_pass :
    ∀ e ∈ tableRppWLin_19_s18_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c20 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_19_s18_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 166), (19, 17, 15, 145), (19, 17, 16, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s18_c21_pass :
    ∀ e ∈ tableRppWLin_19_s18_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s18_c21 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [41/20, 9/4]`, `M = 256`. -/
def tableRppWLin_19_s18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s18_c0, tableRppWLin_19_s18_c1, tableRppWLin_19_s18_c2, tableRppWLin_19_s18_c3, tableRppWLin_19_s18_c4, tableRppWLin_19_s18_c5, tableRppWLin_19_s18_c6, tableRppWLin_19_s18_c7, tableRppWLin_19_s18_c8, tableRppWLin_19_s18_c9, tableRppWLin_19_s18_c10, tableRppWLin_19_s18_c11, tableRppWLin_19_s18_c12, tableRppWLin_19_s18_c13, tableRppWLin_19_s18_c14, tableRppWLin_19_s18_c15, tableRppWLin_19_s18_c16, tableRppWLin_19_s18_c17, tableRppWLin_19_s18_c18, tableRppWLin_19_s18_c19, tableRppWLin_19_s18_c20, tableRppWLin_19_s18_c21].flatten

theorem tableRppWLin_19_s18_pass :
    ∀ e ∈ tableRppWLin_19_s18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_19_s18, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s18_c0_pass e hel
  · exact tableRppWLin_19_s18_c1_pass e hel
  · exact tableRppWLin_19_s18_c2_pass e hel
  · exact tableRppWLin_19_s18_c3_pass e hel
  · exact tableRppWLin_19_s18_c4_pass e hel
  · exact tableRppWLin_19_s18_c5_pass e hel
  · exact tableRppWLin_19_s18_c6_pass e hel
  · exact tableRppWLin_19_s18_c7_pass e hel
  · exact tableRppWLin_19_s18_c8_pass e hel
  · exact tableRppWLin_19_s18_c9_pass e hel
  · exact tableRppWLin_19_s18_c10_pass e hel
  · exact tableRppWLin_19_s18_c11_pass e hel
  · exact tableRppWLin_19_s18_c12_pass e hel
  · exact tableRppWLin_19_s18_c13_pass e hel
  · exact tableRppWLin_19_s18_c14_pass e hel
  · exact tableRppWLin_19_s18_c15_pass e hel
  · exact tableRppWLin_19_s18_c16_pass e hel
  · exact tableRppWLin_19_s18_c17_pass e hel
  · exact tableRppWLin_19_s18_c18_pass e hel
  · exact tableRppWLin_19_s18_c19_pass e hel
  · exact tableRppWLin_19_s18_c20_pass e hel
  · exact tableRppWLin_19_s18_c21_pass e hel

def tableRppWLin_19_s19_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c0_pass :
    ∀ e ∈ tableRppWLin_19_s19_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1281), (19, 2, 1, 908)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c1_pass :
    ∀ e ∈ tableRppWLin_19_s19_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1344), (19, 3, 1, 1344), (19, 3, 2, 1025)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c2_pass :
    ∀ e ∈ tableRppWLin_19_s19_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1409), (19, 4, 1, 1409), (19, 4, 2, 1409), (19, 4, 3, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c3_pass :
    ∀ e ∈ tableRppWLin_19_s19_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1430), (19, 5, 1, 1430), (19, 5, 2, 1430), (19, 5, 3, 1430), (19, 5, 4, 1153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c4_pass :
    ∀ e ∈ tableRppWLin_19_s19_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1415), (19, 6, 1, 1415), (19, 6, 2, 1415), (19, 6, 3, 1415), (19, 6, 4, 1415),
   (19, 6, 5, 1174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c5_pass :
    ∀ e ∈ tableRppWLin_19_s19_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1371), (19, 7, 1, 1371), (19, 7, 2, 1371), (19, 7, 3, 1371), (19, 7, 4, 1371),
   (19, 7, 5, 1371), (19, 7, 6, 1159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c6_pass :
    ∀ e ∈ tableRppWLin_19_s19_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1305), (19, 8, 1, 1305), (19, 8, 2, 1305), (19, 8, 3, 1305), (19, 8, 4, 1305),
   (19, 8, 5, 1305), (19, 8, 6, 1305), (19, 8, 7, 1115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c7_pass :
    ∀ e ∈ tableRppWLin_19_s19_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1221), (19, 9, 1, 1221), (19, 9, 2, 1221), (19, 9, 3, 1221), (19, 9, 4, 1221),
   (19, 9, 5, 1221), (19, 9, 6, 1221), (19, 9, 7, 1221), (19, 9, 8, 1049)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c8_pass :
    ∀ e ∈ tableRppWLin_19_s19_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1122), (19, 10, 1, 1122), (19, 10, 2, 1122), (19, 10, 3, 1122), (19, 10, 4, 1122),
   (19, 10, 5, 1122), (19, 10, 6, 1122), (19, 10, 7, 1122), (19, 10, 8, 1122), (19, 10, 9, 965)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c9_pass :
    ∀ e ∈ tableRppWLin_19_s19_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1010), (19, 11, 1, 1010), (19, 11, 2, 1010), (19, 11, 3, 1010), (19, 11, 4, 1010),
   (19, 11, 5, 1010), (19, 11, 6, 1010), (19, 11, 7, 1010), (19, 11, 8, 1010), (19, 11, 9, 1010),
   (19, 11, 10, 866)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c10_pass :
    ∀ e ∈ tableRppWLin_19_s19_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 889), (19, 12, 1, 889), (19, 12, 2, 889), (19, 12, 3, 889), (19, 12, 4, 889),
   (19, 12, 5, 889), (19, 12, 6, 889), (19, 12, 7, 889), (19, 12, 8, 889), (19, 12, 9, 889),
   (19, 12, 10, 889), (19, 12, 11, 754)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c11_pass :
    ∀ e ∈ tableRppWLin_19_s19_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c11 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 761), (19, 13, 1, 761), (19, 13, 2, 761), (19, 13, 3, 761), (19, 13, 4, 761),
   (19, 13, 5, 761), (19, 13, 6, 761), (19, 13, 7, 761), (19, 13, 8, 761), (19, 13, 9, 761),
   (19, 13, 10, 761), (19, 13, 11, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c12_pass :
    ∀ e ∈ tableRppWLin_19_s19_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c12 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 633)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c13_pass :
    ∀ e ∈ tableRppWLin_19_s19_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c13 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 628), (19, 14, 1, 628), (19, 14, 2, 628), (19, 14, 3, 628), (19, 14, 4, 628),
   (19, 14, 5, 628), (19, 14, 6, 628), (19, 14, 7, 628), (19, 14, 8, 628), (19, 14, 9, 628),
   (19, 14, 10, 628), (19, 14, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c14_pass :
    ∀ e ∈ tableRppWLin_19_s19_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c14 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 628), (19, 14, 13, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c15_pass :
    ∀ e ∈ tableRppWLin_19_s19_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c15 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 493), (19, 15, 1, 493), (19, 15, 2, 493), (19, 15, 3, 493), (19, 15, 4, 493),
   (19, 15, 5, 493), (19, 15, 6, 493), (19, 15, 7, 493), (19, 15, 8, 493), (19, 15, 9, 493),
   (19, 15, 10, 493), (19, 15, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c16_pass :
    ∀ e ∈ tableRppWLin_19_s19_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c16 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 493), (19, 15, 13, 493), (19, 15, 14, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c17_pass :
    ∀ e ∈ tableRppWLin_19_s19_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c17 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 359), (19, 16, 1, 359), (19, 16, 2, 359), (19, 16, 3, 359), (19, 16, 4, 359),
   (19, 16, 5, 359), (19, 16, 6, 359), (19, 16, 7, 359), (19, 16, 8, 359), (19, 16, 9, 359),
   (19, 16, 10, 359), (19, 16, 11, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c18_pass :
    ∀ e ∈ tableRppWLin_19_s19_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c18 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 359), (19, 16, 13, 359), (19, 16, 14, 318), (19, 16, 15, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c19_pass :
    ∀ e ∈ tableRppWLin_19_s19_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c19 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c20_pass :
    ∀ e ∈ tableRppWLin_19_s19_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c20 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s19_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 166), (19, 17, 15, 145), (19, 17, 16, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s19_c21_pass :
    ∀ e ∈ tableRppWLin_19_s19_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s19_c21 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [21/10, 23/10]`, `M = 256`. -/
def tableRppWLin_19_s19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s19_c0, tableRppWLin_19_s19_c1, tableRppWLin_19_s19_c2, tableRppWLin_19_s19_c3, tableRppWLin_19_s19_c4, tableRppWLin_19_s19_c5, tableRppWLin_19_s19_c6, tableRppWLin_19_s19_c7, tableRppWLin_19_s19_c8, tableRppWLin_19_s19_c9, tableRppWLin_19_s19_c10, tableRppWLin_19_s19_c11, tableRppWLin_19_s19_c12, tableRppWLin_19_s19_c13, tableRppWLin_19_s19_c14, tableRppWLin_19_s19_c15, tableRppWLin_19_s19_c16, tableRppWLin_19_s19_c17, tableRppWLin_19_s19_c18, tableRppWLin_19_s19_c19, tableRppWLin_19_s19_c20, tableRppWLin_19_s19_c21].flatten

theorem tableRppWLin_19_s19_pass :
    ∀ e ∈ tableRppWLin_19_s19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s19, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s19_c0_pass e hel
  · exact tableRppWLin_19_s19_c1_pass e hel
  · exact tableRppWLin_19_s19_c2_pass e hel
  · exact tableRppWLin_19_s19_c3_pass e hel
  · exact tableRppWLin_19_s19_c4_pass e hel
  · exact tableRppWLin_19_s19_c5_pass e hel
  · exact tableRppWLin_19_s19_c6_pass e hel
  · exact tableRppWLin_19_s19_c7_pass e hel
  · exact tableRppWLin_19_s19_c8_pass e hel
  · exact tableRppWLin_19_s19_c9_pass e hel
  · exact tableRppWLin_19_s19_c10_pass e hel
  · exact tableRppWLin_19_s19_c11_pass e hel
  · exact tableRppWLin_19_s19_c12_pass e hel
  · exact tableRppWLin_19_s19_c13_pass e hel
  · exact tableRppWLin_19_s19_c14_pass e hel
  · exact tableRppWLin_19_s19_c15_pass e hel
  · exact tableRppWLin_19_s19_c16_pass e hel
  · exact tableRppWLin_19_s19_c17_pass e hel
  · exact tableRppWLin_19_s19_c18_pass e hel
  · exact tableRppWLin_19_s19_c19_pass e hel
  · exact tableRppWLin_19_s19_c20_pass e hel
  · exact tableRppWLin_19_s19_c21_pass e hel

def tableRppWLin_19_s20_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c0_pass :
    ∀ e ∈ tableRppWLin_19_s20_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1292), (19, 2, 1, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c1_pass :
    ∀ e ∈ tableRppWLin_19_s20_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1346), (19, 3, 1, 1346), (19, 3, 2, 1036)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c2_pass :
    ∀ e ∈ tableRppWLin_19_s20_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1407), (19, 4, 1, 1407), (19, 4, 2, 1407), (19, 4, 3, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c3_pass :
    ∀ e ∈ tableRppWLin_19_s20_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1428), (19, 5, 1, 1428), (19, 5, 2, 1428), (19, 5, 3, 1428), (19, 5, 4, 1151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c4_pass :
    ∀ e ∈ tableRppWLin_19_s20_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1413), (19, 6, 1, 1413), (19, 6, 2, 1413), (19, 6, 3, 1413), (19, 6, 4, 1413),
   (19, 6, 5, 1172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c5_pass :
    ∀ e ∈ tableRppWLin_19_s20_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1370), (19, 7, 1, 1370), (19, 7, 2, 1370), (19, 7, 3, 1370), (19, 7, 4, 1370),
   (19, 7, 5, 1370), (19, 7, 6, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c6_pass :
    ∀ e ∈ tableRppWLin_19_s20_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1304), (19, 8, 1, 1304), (19, 8, 2, 1304), (19, 8, 3, 1304), (19, 8, 4, 1304),
   (19, 8, 5, 1304), (19, 8, 6, 1304), (19, 8, 7, 1114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c7_pass :
    ∀ e ∈ tableRppWLin_19_s20_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1219), (19, 9, 1, 1219), (19, 9, 2, 1219), (19, 9, 3, 1219), (19, 9, 4, 1219),
   (19, 9, 5, 1219), (19, 9, 6, 1219), (19, 9, 7, 1219), (19, 9, 8, 1048)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c8_pass :
    ∀ e ∈ tableRppWLin_19_s20_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1120), (19, 10, 1, 1120), (19, 10, 2, 1120), (19, 10, 3, 1120), (19, 10, 4, 1120),
   (19, 10, 5, 1120), (19, 10, 6, 1120), (19, 10, 7, 1120), (19, 10, 8, 1120), (19, 10, 9, 963)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c9_pass :
    ∀ e ∈ tableRppWLin_19_s20_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1008), (19, 11, 1, 1008), (19, 11, 2, 1008), (19, 11, 3, 1008), (19, 11, 4, 1008),
   (19, 11, 5, 1008), (19, 11, 6, 1008), (19, 11, 7, 1008), (19, 11, 8, 1008), (19, 11, 9, 1008),
   (19, 11, 10, 864)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c10_pass :
    ∀ e ∈ tableRppWLin_19_s20_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 887), (19, 12, 1, 887), (19, 12, 2, 887), (19, 12, 3, 887), (19, 12, 4, 887),
   (19, 12, 5, 887), (19, 12, 6, 887), (19, 12, 7, 887), (19, 12, 8, 887), (19, 12, 9, 887),
   (19, 12, 10, 887), (19, 12, 11, 752)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c11_pass :
    ∀ e ∈ tableRppWLin_19_s20_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 759), (19, 13, 1, 759), (19, 13, 2, 759), (19, 13, 3, 759), (19, 13, 4, 759),
   (19, 13, 5, 759), (19, 13, 6, 759), (19, 13, 7, 759), (19, 13, 8, 759), (19, 13, 9, 759),
   (19, 13, 10, 759), (19, 13, 11, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c12_pass :
    ∀ e ∈ tableRppWLin_19_s20_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 631)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c13_pass :
    ∀ e ∈ tableRppWLin_19_s20_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 626), (19, 14, 1, 626), (19, 14, 2, 626), (19, 14, 3, 626), (19, 14, 4, 626),
   (19, 14, 5, 626), (19, 14, 6, 626), (19, 14, 7, 626), (19, 14, 8, 626), (19, 14, 9, 626),
   (19, 14, 10, 626), (19, 14, 11, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c14_pass :
    ∀ e ∈ tableRppWLin_19_s20_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 626), (19, 14, 13, 503)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c15_pass :
    ∀ e ∈ tableRppWLin_19_s20_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 490), (19, 15, 1, 490), (19, 15, 2, 490), (19, 15, 3, 490), (19, 15, 4, 490),
   (19, 15, 5, 490), (19, 15, 6, 490), (19, 15, 7, 490), (19, 15, 8, 490), (19, 15, 9, 490),
   (19, 15, 10, 490), (19, 15, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c16_pass :
    ∀ e ∈ tableRppWLin_19_s20_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 490), (19, 15, 13, 490), (19, 15, 14, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c17_pass :
    ∀ e ∈ tableRppWLin_19_s20_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 356), (19, 16, 1, 356), (19, 16, 2, 356), (19, 16, 3, 356), (19, 16, 4, 356),
   (19, 16, 5, 356), (19, 16, 6, 356), (19, 16, 7, 356), (19, 16, 8, 356), (19, 16, 9, 356),
   (19, 16, 10, 356), (19, 16, 11, 356)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c18_pass :
    ∀ e ∈ tableRppWLin_19_s20_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 356), (19, 16, 13, 356), (19, 16, 14, 315), (19, 16, 15, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c19_pass :
    ∀ e ∈ tableRppWLin_19_s20_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c20_pass :
    ∀ e ∈ tableRppWLin_19_s20_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c20 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s20_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 162), (19, 17, 15, 141), (19, 17, 16, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s20_c21_pass :
    ∀ e ∈ tableRppWLin_19_s20_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s20_c21 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [9/4, 27/10]`, `M = 256`. -/
def tableRppWLin_19_s20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s20_c0, tableRppWLin_19_s20_c1, tableRppWLin_19_s20_c2, tableRppWLin_19_s20_c3, tableRppWLin_19_s20_c4, tableRppWLin_19_s20_c5, tableRppWLin_19_s20_c6, tableRppWLin_19_s20_c7, tableRppWLin_19_s20_c8, tableRppWLin_19_s20_c9, tableRppWLin_19_s20_c10, tableRppWLin_19_s20_c11, tableRppWLin_19_s20_c12, tableRppWLin_19_s20_c13, tableRppWLin_19_s20_c14, tableRppWLin_19_s20_c15, tableRppWLin_19_s20_c16, tableRppWLin_19_s20_c17, tableRppWLin_19_s20_c18, tableRppWLin_19_s20_c19, tableRppWLin_19_s20_c20, tableRppWLin_19_s20_c21].flatten

theorem tableRppWLin_19_s20_pass :
    ∀ e ∈ tableRppWLin_19_s20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((27 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s20, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s20_c0_pass e hel
  · exact tableRppWLin_19_s20_c1_pass e hel
  · exact tableRppWLin_19_s20_c2_pass e hel
  · exact tableRppWLin_19_s20_c3_pass e hel
  · exact tableRppWLin_19_s20_c4_pass e hel
  · exact tableRppWLin_19_s20_c5_pass e hel
  · exact tableRppWLin_19_s20_c6_pass e hel
  · exact tableRppWLin_19_s20_c7_pass e hel
  · exact tableRppWLin_19_s20_c8_pass e hel
  · exact tableRppWLin_19_s20_c9_pass e hel
  · exact tableRppWLin_19_s20_c10_pass e hel
  · exact tableRppWLin_19_s20_c11_pass e hel
  · exact tableRppWLin_19_s20_c12_pass e hel
  · exact tableRppWLin_19_s20_c13_pass e hel
  · exact tableRppWLin_19_s20_c14_pass e hel
  · exact tableRppWLin_19_s20_c15_pass e hel
  · exact tableRppWLin_19_s20_c16_pass e hel
  · exact tableRppWLin_19_s20_c17_pass e hel
  · exact tableRppWLin_19_s20_c18_pass e hel
  · exact tableRppWLin_19_s20_c19_pass e hel
  · exact tableRppWLin_19_s20_c20_pass e hel
  · exact tableRppWLin_19_s20_c21_pass e hel

def tableRppWLin_19_s21_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c0_pass :
    ∀ e ∈ tableRppWLin_19_s21_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1293), (19, 2, 1, 916)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c1_pass :
    ∀ e ∈ tableRppWLin_19_s21_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1349), (19, 3, 1, 1349), (19, 3, 2, 1037)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c2_pass :
    ∀ e ∈ tableRppWLin_19_s21_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1407), (19, 4, 1, 1407), (19, 4, 2, 1407), (19, 4, 3, 1093)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c3_pass :
    ∀ e ∈ tableRppWLin_19_s21_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1427), (19, 5, 1, 1427), (19, 5, 2, 1427), (19, 5, 3, 1427), (19, 5, 4, 1151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c4_pass :
    ∀ e ∈ tableRppWLin_19_s21_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1412), (19, 6, 1, 1412), (19, 6, 2, 1412), (19, 6, 3, 1412), (19, 6, 4, 1412),
   (19, 6, 5, 1171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c5_pass :
    ∀ e ∈ tableRppWLin_19_s21_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1369), (19, 7, 1, 1369), (19, 7, 2, 1369), (19, 7, 3, 1369), (19, 7, 4, 1369),
   (19, 7, 5, 1369), (19, 7, 6, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c6_pass :
    ∀ e ∈ tableRppWLin_19_s21_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1303), (19, 8, 1, 1303), (19, 8, 2, 1303), (19, 8, 3, 1303), (19, 8, 4, 1303),
   (19, 8, 5, 1303), (19, 8, 6, 1303), (19, 8, 7, 1113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c7_pass :
    ∀ e ∈ tableRppWLin_19_s21_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1218), (19, 9, 1, 1218), (19, 9, 2, 1218), (19, 9, 3, 1218), (19, 9, 4, 1218),
   (19, 9, 5, 1218), (19, 9, 6, 1218), (19, 9, 7, 1218), (19, 9, 8, 1047)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c8_pass :
    ∀ e ∈ tableRppWLin_19_s21_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1119), (19, 10, 1, 1119), (19, 10, 2, 1119), (19, 10, 3, 1119), (19, 10, 4, 1119),
   (19, 10, 5, 1119), (19, 10, 6, 1119), (19, 10, 7, 1119), (19, 10, 8, 1119), (19, 10, 9, 962)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c9_pass :
    ∀ e ∈ tableRppWLin_19_s21_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 1007), (19, 11, 1, 1007), (19, 11, 2, 1007), (19, 11, 3, 1007), (19, 11, 4, 1007),
   (19, 11, 5, 1007), (19, 11, 6, 1007), (19, 11, 7, 1007), (19, 11, 8, 1007), (19, 11, 9, 1007),
   (19, 11, 10, 863)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c10_pass :
    ∀ e ∈ tableRppWLin_19_s21_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 886), (19, 12, 1, 886), (19, 12, 2, 886), (19, 12, 3, 886), (19, 12, 4, 886),
   (19, 12, 5, 886), (19, 12, 6, 886), (19, 12, 7, 886), (19, 12, 8, 886), (19, 12, 9, 886),
   (19, 12, 10, 886), (19, 12, 11, 751)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c11_pass :
    ∀ e ∈ tableRppWLin_19_s21_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 757), (19, 13, 1, 757), (19, 13, 2, 757), (19, 13, 3, 757), (19, 13, 4, 757),
   (19, 13, 5, 757), (19, 13, 6, 757), (19, 13, 7, 757), (19, 13, 8, 757), (19, 13, 9, 757),
   (19, 13, 10, 757), (19, 13, 11, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c12_pass :
    ∀ e ∈ tableRppWLin_19_s21_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 630)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c13_pass :
    ∀ e ∈ tableRppWLin_19_s21_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 624), (19, 14, 1, 624), (19, 14, 2, 624), (19, 14, 3, 624), (19, 14, 4, 624),
   (19, 14, 5, 624), (19, 14, 6, 624), (19, 14, 7, 624), (19, 14, 8, 624), (19, 14, 9, 624),
   (19, 14, 10, 624), (19, 14, 11, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c14_pass :
    ∀ e ∈ tableRppWLin_19_s21_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 624), (19, 14, 13, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c15_pass :
    ∀ e ∈ tableRppWLin_19_s21_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 489), (19, 15, 1, 489), (19, 15, 2, 489), (19, 15, 3, 489), (19, 15, 4, 489),
   (19, 15, 5, 489), (19, 15, 6, 489), (19, 15, 7, 489), (19, 15, 8, 489), (19, 15, 9, 489),
   (19, 15, 10, 489), (19, 15, 11, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c16_pass :
    ∀ e ∈ tableRppWLin_19_s21_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 489), (19, 15, 13, 489), (19, 15, 14, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c17_pass :
    ∀ e ∈ tableRppWLin_19_s21_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 354), (19, 16, 1, 354), (19, 16, 2, 354), (19, 16, 3, 354), (19, 16, 4, 354),
   (19, 16, 5, 354), (19, 16, 6, 354), (19, 16, 7, 354), (19, 16, 8, 354), (19, 16, 9, 354),
   (19, 16, 10, 354), (19, 16, 11, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c18_pass :
    ∀ e ∈ tableRppWLin_19_s21_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c18 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 354), (19, 16, 13, 354), (19, 16, 14, 313), (19, 16, 15, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c19_pass :
    ∀ e ∈ tableRppWLin_19_s21_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c19 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c20_pass :
    ∀ e ∈ tableRppWLin_19_s21_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c20 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s21_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 167), (19, 17, 14, 160), (19, 17, 15, 139), (19, 17, 16, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s21_c21_pass :
    ∀ e ∈ tableRppWLin_19_s21_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s21_c21 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [23/10, 29/10]`, `M = 256`. -/
def tableRppWLin_19_s21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s21_c0, tableRppWLin_19_s21_c1, tableRppWLin_19_s21_c2, tableRppWLin_19_s21_c3, tableRppWLin_19_s21_c4, tableRppWLin_19_s21_c5, tableRppWLin_19_s21_c6, tableRppWLin_19_s21_c7, tableRppWLin_19_s21_c8, tableRppWLin_19_s21_c9, tableRppWLin_19_s21_c10, tableRppWLin_19_s21_c11, tableRppWLin_19_s21_c12, tableRppWLin_19_s21_c13, tableRppWLin_19_s21_c14, tableRppWLin_19_s21_c15, tableRppWLin_19_s21_c16, tableRppWLin_19_s21_c17, tableRppWLin_19_s21_c18, tableRppWLin_19_s21_c19, tableRppWLin_19_s21_c20, tableRppWLin_19_s21_c21].flatten

theorem tableRppWLin_19_s21_pass :
    ∀ e ∈ tableRppWLin_19_s21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((29 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s21, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s21_c0_pass e hel
  · exact tableRppWLin_19_s21_c1_pass e hel
  · exact tableRppWLin_19_s21_c2_pass e hel
  · exact tableRppWLin_19_s21_c3_pass e hel
  · exact tableRppWLin_19_s21_c4_pass e hel
  · exact tableRppWLin_19_s21_c5_pass e hel
  · exact tableRppWLin_19_s21_c6_pass e hel
  · exact tableRppWLin_19_s21_c7_pass e hel
  · exact tableRppWLin_19_s21_c8_pass e hel
  · exact tableRppWLin_19_s21_c9_pass e hel
  · exact tableRppWLin_19_s21_c10_pass e hel
  · exact tableRppWLin_19_s21_c11_pass e hel
  · exact tableRppWLin_19_s21_c12_pass e hel
  · exact tableRppWLin_19_s21_c13_pass e hel
  · exact tableRppWLin_19_s21_c14_pass e hel
  · exact tableRppWLin_19_s21_c15_pass e hel
  · exact tableRppWLin_19_s21_c16_pass e hel
  · exact tableRppWLin_19_s21_c17_pass e hel
  · exact tableRppWLin_19_s21_c18_pass e hel
  · exact tableRppWLin_19_s21_c19_pass e hel
  · exact tableRppWLin_19_s21_c20_pass e hel
  · exact tableRppWLin_19_s21_c21_pass e hel

def tableRppWLin_19_s22_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c0_pass :
    ∀ e ∈ tableRppWLin_19_s22_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1317), (19, 2, 1, 926)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c1_pass :
    ∀ e ∈ tableRppWLin_19_s22_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1372), (19, 3, 1, 1372), (19, 3, 2, 1061)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c2_pass :
    ∀ e ∈ tableRppWLin_19_s22_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1407), (19, 4, 1, 1407), (19, 4, 2, 1407), (19, 4, 3, 1116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c3_pass :
    ∀ e ∈ tableRppWLin_19_s22_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1424), (19, 5, 1, 1424), (19, 5, 2, 1424), (19, 5, 3, 1424), (19, 5, 4, 1151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c4_pass :
    ∀ e ∈ tableRppWLin_19_s22_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1405), (19, 6, 1, 1405), (19, 6, 2, 1405), (19, 6, 3, 1405), (19, 6, 4, 1405),
   (19, 6, 5, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c5_pass :
    ∀ e ∈ tableRppWLin_19_s22_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1362), (19, 7, 1, 1362), (19, 7, 2, 1362), (19, 7, 3, 1362), (19, 7, 4, 1362),
   (19, 7, 5, 1362), (19, 7, 6, 1149)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c6_pass :
    ∀ e ∈ tableRppWLin_19_s22_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1295), (19, 8, 1, 1295), (19, 8, 2, 1295), (19, 8, 3, 1295), (19, 8, 4, 1295),
   (19, 8, 5, 1295), (19, 8, 6, 1295), (19, 8, 7, 1106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c7_pass :
    ∀ e ∈ tableRppWLin_19_s22_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1210), (19, 9, 1, 1210), (19, 9, 2, 1210), (19, 9, 3, 1210), (19, 9, 4, 1210),
   (19, 9, 5, 1210), (19, 9, 6, 1210), (19, 9, 7, 1210), (19, 9, 8, 1039)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c8_pass :
    ∀ e ∈ tableRppWLin_19_s22_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1110), (19, 10, 1, 1110), (19, 10, 2, 1110), (19, 10, 3, 1110), (19, 10, 4, 1110),
   (19, 10, 5, 1110), (19, 10, 6, 1110), (19, 10, 7, 1110), (19, 10, 8, 1110), (19, 10, 9, 954)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c9_pass :
    ∀ e ∈ tableRppWLin_19_s22_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 998), (19, 11, 1, 998), (19, 11, 2, 998), (19, 11, 3, 998), (19, 11, 4, 998),
   (19, 11, 5, 998), (19, 11, 6, 998), (19, 11, 7, 998), (19, 11, 8, 998), (19, 11, 9, 998),
   (19, 11, 10, 854)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c10_pass :
    ∀ e ∈ tableRppWLin_19_s22_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 877), (19, 12, 1, 877), (19, 12, 2, 877), (19, 12, 3, 877), (19, 12, 4, 877),
   (19, 12, 5, 877), (19, 12, 6, 877), (19, 12, 7, 877), (19, 12, 8, 877), (19, 12, 9, 877),
   (19, 12, 10, 877), (19, 12, 11, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c11_pass :
    ∀ e ∈ tableRppWLin_19_s22_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 748), (19, 13, 1, 748), (19, 13, 2, 748), (19, 13, 3, 748), (19, 13, 4, 748),
   (19, 13, 5, 748), (19, 13, 6, 748), (19, 13, 7, 748), (19, 13, 8, 748), (19, 13, 9, 748),
   (19, 13, 10, 748), (19, 13, 11, 748)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c12_pass :
    ∀ e ∈ tableRppWLin_19_s22_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 621)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c13_pass :
    ∀ e ∈ tableRppWLin_19_s22_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 614), (19, 14, 1, 614), (19, 14, 2, 614), (19, 14, 3, 614), (19, 14, 4, 614),
   (19, 14, 5, 614), (19, 14, 6, 614), (19, 14, 7, 614), (19, 14, 8, 614), (19, 14, 9, 614),
   (19, 14, 10, 614), (19, 14, 11, 614)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c14_pass :
    ∀ e ∈ tableRppWLin_19_s22_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 614), (19, 14, 13, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c15_pass :
    ∀ e ∈ tableRppWLin_19_s22_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 477), (19, 15, 1, 477), (19, 15, 2, 477), (19, 15, 3, 477), (19, 15, 4, 477),
   (19, 15, 5, 477), (19, 15, 6, 477), (19, 15, 7, 477), (19, 15, 8, 477), (19, 15, 9, 477),
   (19, 15, 10, 477), (19, 15, 11, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c16_pass :
    ∀ e ∈ tableRppWLin_19_s22_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 477), (19, 15, 13, 477), (19, 15, 14, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c17_pass :
    ∀ e ∈ tableRppWLin_19_s22_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 341), (19, 16, 1, 341), (19, 16, 2, 341), (19, 16, 3, 341), (19, 16, 4, 341),
   (19, 16, 5, 341), (19, 16, 6, 341), (19, 16, 7, 341), (19, 16, 8, 341), (19, 16, 9, 341),
   (19, 16, 10, 341), (19, 16, 11, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c18_pass :
    ∀ e ∈ tableRppWLin_19_s22_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c18 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 341), (19, 16, 13, 341), (19, 16, 14, 301), (19, 16, 15, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c19_pass :
    ∀ e ∈ tableRppWLin_19_s22_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c19 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c20_pass :
    ∀ e ∈ tableRppWLin_19_s22_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c20 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_19_s22_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 167), (19, 17, 13, 159), (19, 17, 14, 147), (19, 17, 15, 126), (19, 17, 16, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s22_c21_pass :
    ∀ e ∈ tableRppWLin_19_s22_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s22_c21 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [27/10, 9/2]`, `M = 256`. -/
def tableRppWLin_19_s22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s22_c0, tableRppWLin_19_s22_c1, tableRppWLin_19_s22_c2, tableRppWLin_19_s22_c3, tableRppWLin_19_s22_c4, tableRppWLin_19_s22_c5, tableRppWLin_19_s22_c6, tableRppWLin_19_s22_c7, tableRppWLin_19_s22_c8, tableRppWLin_19_s22_c9, tableRppWLin_19_s22_c10, tableRppWLin_19_s22_c11, tableRppWLin_19_s22_c12, tableRppWLin_19_s22_c13, tableRppWLin_19_s22_c14, tableRppWLin_19_s22_c15, tableRppWLin_19_s22_c16, tableRppWLin_19_s22_c17, tableRppWLin_19_s22_c18, tableRppWLin_19_s22_c19, tableRppWLin_19_s22_c20, tableRppWLin_19_s22_c21].flatten

theorem tableRppWLin_19_s22_pass :
    ∀ e ∈ tableRppWLin_19_s22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_19_s22, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s22_c0_pass e hel
  · exact tableRppWLin_19_s22_c1_pass e hel
  · exact tableRppWLin_19_s22_c2_pass e hel
  · exact tableRppWLin_19_s22_c3_pass e hel
  · exact tableRppWLin_19_s22_c4_pass e hel
  · exact tableRppWLin_19_s22_c5_pass e hel
  · exact tableRppWLin_19_s22_c6_pass e hel
  · exact tableRppWLin_19_s22_c7_pass e hel
  · exact tableRppWLin_19_s22_c8_pass e hel
  · exact tableRppWLin_19_s22_c9_pass e hel
  · exact tableRppWLin_19_s22_c10_pass e hel
  · exact tableRppWLin_19_s22_c11_pass e hel
  · exact tableRppWLin_19_s22_c12_pass e hel
  · exact tableRppWLin_19_s22_c13_pass e hel
  · exact tableRppWLin_19_s22_c14_pass e hel
  · exact tableRppWLin_19_s22_c15_pass e hel
  · exact tableRppWLin_19_s22_c16_pass e hel
  · exact tableRppWLin_19_s22_c17_pass e hel
  · exact tableRppWLin_19_s22_c18_pass e hel
  · exact tableRppWLin_19_s22_c19_pass e hel
  · exact tableRppWLin_19_s22_c20_pass e hel
  · exact tableRppWLin_19_s22_c21_pass e hel

def tableRppWLin_19_s23_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c0_pass :
    ∀ e ∈ tableRppWLin_19_s23_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1326), (19, 2, 1, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c1_pass :
    ∀ e ∈ tableRppWLin_19_s23_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1384), (19, 3, 1, 1384), (19, 3, 2, 1070)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c2_pass :
    ∀ e ∈ tableRppWLin_19_s23_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1407), (19, 4, 1, 1407), (19, 4, 2, 1407), (19, 4, 3, 1128)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c3_pass :
    ∀ e ∈ tableRppWLin_19_s23_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1424), (19, 5, 1, 1424), (19, 5, 2, 1424), (19, 5, 3, 1424), (19, 5, 4, 1151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c4_pass :
    ∀ e ∈ tableRppWLin_19_s23_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1405), (19, 6, 1, 1405), (19, 6, 2, 1405), (19, 6, 3, 1405), (19, 6, 4, 1405),
   (19, 6, 5, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c5_pass :
    ∀ e ∈ tableRppWLin_19_s23_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1359), (19, 7, 1, 1359), (19, 7, 2, 1359), (19, 7, 3, 1359), (19, 7, 4, 1359),
   (19, 7, 5, 1359), (19, 7, 6, 1149)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c6_pass :
    ∀ e ∈ tableRppWLin_19_s23_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1293), (19, 8, 1, 1293), (19, 8, 2, 1293), (19, 8, 3, 1293), (19, 8, 4, 1293),
   (19, 8, 5, 1293), (19, 8, 6, 1293), (19, 8, 7, 1103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c7_pass :
    ∀ e ∈ tableRppWLin_19_s23_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1208), (19, 9, 1, 1208), (19, 9, 2, 1208), (19, 9, 3, 1208), (19, 9, 4, 1208),
   (19, 9, 5, 1208), (19, 9, 6, 1208), (19, 9, 7, 1208), (19, 9, 8, 1037)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c8_pass :
    ∀ e ∈ tableRppWLin_19_s23_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1108), (19, 10, 1, 1108), (19, 10, 2, 1108), (19, 10, 3, 1108), (19, 10, 4, 1108),
   (19, 10, 5, 1108), (19, 10, 6, 1108), (19, 10, 7, 1108), (19, 10, 8, 1108), (19, 10, 9, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c9_pass :
    ∀ e ∈ tableRppWLin_19_s23_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 996), (19, 11, 1, 996), (19, 11, 2, 996), (19, 11, 3, 996), (19, 11, 4, 996),
   (19, 11, 5, 996), (19, 11, 6, 996), (19, 11, 7, 996), (19, 11, 8, 996), (19, 11, 9, 996),
   (19, 11, 10, 852)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c10_pass :
    ∀ e ∈ tableRppWLin_19_s23_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 874), (19, 12, 1, 874), (19, 12, 2, 874), (19, 12, 3, 874), (19, 12, 4, 874),
   (19, 12, 5, 874), (19, 12, 6, 874), (19, 12, 7, 874), (19, 12, 8, 874), (19, 12, 9, 874),
   (19, 12, 10, 874), (19, 12, 11, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c11_pass :
    ∀ e ∈ tableRppWLin_19_s23_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 745), (19, 13, 1, 745), (19, 13, 2, 745), (19, 13, 3, 745), (19, 13, 4, 745),
   (19, 13, 5, 745), (19, 13, 6, 745), (19, 13, 7, 745), (19, 13, 8, 745), (19, 13, 9, 745),
   (19, 13, 10, 745), (19, 13, 11, 745)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c12_pass :
    ∀ e ∈ tableRppWLin_19_s23_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 618)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c13_pass :
    ∀ e ∈ tableRppWLin_19_s23_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 611), (19, 14, 1, 611), (19, 14, 2, 611), (19, 14, 3, 611), (19, 14, 4, 611),
   (19, 14, 5, 611), (19, 14, 6, 611), (19, 14, 7, 611), (19, 14, 8, 611), (19, 14, 9, 611),
   (19, 14, 10, 611), (19, 14, 11, 611)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c14_pass :
    ∀ e ∈ tableRppWLin_19_s23_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 611), (19, 14, 13, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c15_pass :
    ∀ e ∈ tableRppWLin_19_s23_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 474), (19, 15, 1, 474), (19, 15, 2, 474), (19, 15, 3, 474), (19, 15, 4, 474),
   (19, 15, 5, 474), (19, 15, 6, 474), (19, 15, 7, 474), (19, 15, 8, 474), (19, 15, 9, 474),
   (19, 15, 10, 474), (19, 15, 11, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c16_pass :
    ∀ e ∈ tableRppWLin_19_s23_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 474), (19, 15, 13, 474), (19, 15, 14, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c17_pass :
    ∀ e ∈ tableRppWLin_19_s23_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 337), (19, 16, 1, 337), (19, 16, 2, 337), (19, 16, 3, 337), (19, 16, 4, 337),
   (19, 16, 5, 337), (19, 16, 6, 337), (19, 16, 7, 337), (19, 16, 8, 337), (19, 16, 9, 337),
   (19, 16, 10, 337), (19, 16, 11, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c18_pass :
    ∀ e ∈ tableRppWLin_19_s23_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c18 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 337), (19, 16, 13, 337), (19, 16, 14, 297), (19, 16, 15, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c19_pass :
    ∀ e ∈ tableRppWLin_19_s23_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c19 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 167),
   (19, 17, 10, 167), (19, 17, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c20_pass :
    ∀ e ∈ tableRppWLin_19_s23_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c20 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_19_s23_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 163), (19, 17, 13, 155), (19, 17, 14, 142), (19, 17, 15, 122), (19, 17, 16, 81)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s23_c21_pass :
    ∀ e ∈ tableRppWLin_19_s23_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s23_c21 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [29/10, 5/1]`, `M = 256`. -/
def tableRppWLin_19_s23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s23_c0, tableRppWLin_19_s23_c1, tableRppWLin_19_s23_c2, tableRppWLin_19_s23_c3, tableRppWLin_19_s23_c4, tableRppWLin_19_s23_c5, tableRppWLin_19_s23_c6, tableRppWLin_19_s23_c7, tableRppWLin_19_s23_c8, tableRppWLin_19_s23_c9, tableRppWLin_19_s23_c10, tableRppWLin_19_s23_c11, tableRppWLin_19_s23_c12, tableRppWLin_19_s23_c13, tableRppWLin_19_s23_c14, tableRppWLin_19_s23_c15, tableRppWLin_19_s23_c16, tableRppWLin_19_s23_c17, tableRppWLin_19_s23_c18, tableRppWLin_19_s23_c19, tableRppWLin_19_s23_c20, tableRppWLin_19_s23_c21].flatten

theorem tableRppWLin_19_s23_pass :
    ∀ e ∈ tableRppWLin_19_s23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_19_s23, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s23_c0_pass e hel
  · exact tableRppWLin_19_s23_c1_pass e hel
  · exact tableRppWLin_19_s23_c2_pass e hel
  · exact tableRppWLin_19_s23_c3_pass e hel
  · exact tableRppWLin_19_s23_c4_pass e hel
  · exact tableRppWLin_19_s23_c5_pass e hel
  · exact tableRppWLin_19_s23_c6_pass e hel
  · exact tableRppWLin_19_s23_c7_pass e hel
  · exact tableRppWLin_19_s23_c8_pass e hel
  · exact tableRppWLin_19_s23_c9_pass e hel
  · exact tableRppWLin_19_s23_c10_pass e hel
  · exact tableRppWLin_19_s23_c11_pass e hel
  · exact tableRppWLin_19_s23_c12_pass e hel
  · exact tableRppWLin_19_s23_c13_pass e hel
  · exact tableRppWLin_19_s23_c14_pass e hel
  · exact tableRppWLin_19_s23_c15_pass e hel
  · exact tableRppWLin_19_s23_c16_pass e hel
  · exact tableRppWLin_19_s23_c17_pass e hel
  · exact tableRppWLin_19_s23_c18_pass e hel
  · exact tableRppWLin_19_s23_c19_pass e hel
  · exact tableRppWLin_19_s23_c20_pass e hel
  · exact tableRppWLin_19_s23_c21_pass e hel

def tableRppWLin_19_s24_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c0_pass :
    ∀ e ∈ tableRppWLin_19_s24_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1366), (19, 2, 1, 940)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c1_pass :
    ∀ e ∈ tableRppWLin_19_s24_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1441), (19, 3, 1, 1441), (19, 3, 2, 1110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c2_pass :
    ∀ e ∈ tableRppWLin_19_s24_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1459), (19, 4, 1, 1459), (19, 4, 2, 1459), (19, 4, 3, 1185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c3_pass :
    ∀ e ∈ tableRppWLin_19_s24_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1441), (19, 5, 1, 1441), (19, 5, 2, 1441), (19, 5, 3, 1441), (19, 5, 4, 1203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c4_pass :
    ∀ e ∈ tableRppWLin_19_s24_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1405), (19, 6, 1, 1405), (19, 6, 2, 1405), (19, 6, 3, 1405), (19, 6, 4, 1405),
   (19, 6, 5, 1185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c5_pass :
    ∀ e ∈ tableRppWLin_19_s24_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1358), (19, 7, 1, 1358), (19, 7, 2, 1358), (19, 7, 3, 1358), (19, 7, 4, 1358),
   (19, 7, 5, 1358), (19, 7, 6, 1149)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c6_pass :
    ∀ e ∈ tableRppWLin_19_s24_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1287), (19, 8, 1, 1287), (19, 8, 2, 1287), (19, 8, 3, 1287), (19, 8, 4, 1287),
   (19, 8, 5, 1287), (19, 8, 6, 1287), (19, 8, 7, 1102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c7_pass :
    ∀ e ∈ tableRppWLin_19_s24_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1198), (19, 9, 1, 1198), (19, 9, 2, 1198), (19, 9, 3, 1198), (19, 9, 4, 1198),
   (19, 9, 5, 1198), (19, 9, 6, 1198), (19, 9, 7, 1198), (19, 9, 8, 1031)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c8_pass :
    ∀ e ∈ tableRppWLin_19_s24_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1098), (19, 10, 1, 1098), (19, 10, 2, 1098), (19, 10, 3, 1098), (19, 10, 4, 1098),
   (19, 10, 5, 1098), (19, 10, 6, 1098), (19, 10, 7, 1098), (19, 10, 8, 1098), (19, 10, 9, 942)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c9_pass :
    ∀ e ∈ tableRppWLin_19_s24_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 985), (19, 11, 1, 985), (19, 11, 2, 985), (19, 11, 3, 985), (19, 11, 4, 985),
   (19, 11, 5, 985), (19, 11, 6, 985), (19, 11, 7, 985), (19, 11, 8, 985), (19, 11, 9, 985),
   (19, 11, 10, 842)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c10_pass :
    ∀ e ∈ tableRppWLin_19_s24_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 863), (19, 12, 1, 863), (19, 12, 2, 863), (19, 12, 3, 863), (19, 12, 4, 863),
   (19, 12, 5, 863), (19, 12, 6, 863), (19, 12, 7, 863), (19, 12, 8, 863), (19, 12, 9, 863),
   (19, 12, 10, 863), (19, 12, 11, 729)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c11_pass :
    ∀ e ∈ tableRppWLin_19_s24_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 733), (19, 13, 1, 733), (19, 13, 2, 733), (19, 13, 3, 733), (19, 13, 4, 733),
   (19, 13, 5, 733), (19, 13, 6, 733), (19, 13, 7, 733), (19, 13, 8, 733), (19, 13, 9, 733),
   (19, 13, 10, 733), (19, 13, 11, 733)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c12_pass :
    ∀ e ∈ tableRppWLin_19_s24_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 607)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c13_pass :
    ∀ e ∈ tableRppWLin_19_s24_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 598), (19, 14, 1, 598), (19, 14, 2, 598), (19, 14, 3, 598), (19, 14, 4, 598),
   (19, 14, 5, 598), (19, 14, 6, 598), (19, 14, 7, 598), (19, 14, 8, 598), (19, 14, 9, 598),
   (19, 14, 10, 598), (19, 14, 11, 598)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c14_pass :
    ∀ e ∈ tableRppWLin_19_s24_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 598), (19, 14, 13, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c15_pass :
    ∀ e ∈ tableRppWLin_19_s24_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 460), (19, 15, 1, 460), (19, 15, 2, 460), (19, 15, 3, 460), (19, 15, 4, 460),
   (19, 15, 5, 460), (19, 15, 6, 460), (19, 15, 7, 460), (19, 15, 8, 460), (19, 15, 9, 460),
   (19, 15, 10, 460), (19, 15, 11, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c16_pass :
    ∀ e ∈ tableRppWLin_19_s24_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 460), (19, 15, 13, 460), (19, 15, 14, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c17_pass :
    ∀ e ∈ tableRppWLin_19_s24_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 322), (19, 16, 1, 322), (19, 16, 2, 322), (19, 16, 3, 322), (19, 16, 4, 322),
   (19, 16, 5, 322), (19, 16, 6, 322), (19, 16, 7, 322), (19, 16, 8, 322), (19, 16, 9, 322),
   (19, 16, 10, 322), (19, 16, 11, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c18_pass :
    ∀ e ∈ tableRppWLin_19_s24_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 322), (19, 16, 13, 322), (19, 16, 14, 282), (19, 16, 15, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c19_pass :
    ∀ e ∈ tableRppWLin_19_s24_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 167), (19, 17, 4, 167),
   (19, 17, 5, 167), (19, 17, 6, 167), (19, 17, 7, 167), (19, 17, 8, 167), (19, 17, 9, 164),
   (19, 17, 10, 160), (19, 17, 11, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c20_pass :
    ∀ e ∈ tableRppWLin_19_s24_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c20 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_19_s24_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 149), (19, 17, 13, 140), (19, 17, 14, 127), (19, 17, 15, 106), (19, 17, 16, 66)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s24_c21_pass :
    ∀ e ∈ tableRppWLin_19_s24_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s24_c21 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [9/2, 7/1]`, `M = 256`. -/
def tableRppWLin_19_s24 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s24_c0, tableRppWLin_19_s24_c1, tableRppWLin_19_s24_c2, tableRppWLin_19_s24_c3, tableRppWLin_19_s24_c4, tableRppWLin_19_s24_c5, tableRppWLin_19_s24_c6, tableRppWLin_19_s24_c7, tableRppWLin_19_s24_c8, tableRppWLin_19_s24_c9, tableRppWLin_19_s24_c10, tableRppWLin_19_s24_c11, tableRppWLin_19_s24_c12, tableRppWLin_19_s24_c13, tableRppWLin_19_s24_c14, tableRppWLin_19_s24_c15, tableRppWLin_19_s24_c16, tableRppWLin_19_s24_c17, tableRppWLin_19_s24_c18, tableRppWLin_19_s24_c19, tableRppWLin_19_s24_c20, tableRppWLin_19_s24_c21].flatten

theorem tableRppWLin_19_s24_pass :
    ∀ e ∈ tableRppWLin_19_s24, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((7 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_19_s24, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s24_c0_pass e hel
  · exact tableRppWLin_19_s24_c1_pass e hel
  · exact tableRppWLin_19_s24_c2_pass e hel
  · exact tableRppWLin_19_s24_c3_pass e hel
  · exact tableRppWLin_19_s24_c4_pass e hel
  · exact tableRppWLin_19_s24_c5_pass e hel
  · exact tableRppWLin_19_s24_c6_pass e hel
  · exact tableRppWLin_19_s24_c7_pass e hel
  · exact tableRppWLin_19_s24_c8_pass e hel
  · exact tableRppWLin_19_s24_c9_pass e hel
  · exact tableRppWLin_19_s24_c10_pass e hel
  · exact tableRppWLin_19_s24_c11_pass e hel
  · exact tableRppWLin_19_s24_c12_pass e hel
  · exact tableRppWLin_19_s24_c13_pass e hel
  · exact tableRppWLin_19_s24_c14_pass e hel
  · exact tableRppWLin_19_s24_c15_pass e hel
  · exact tableRppWLin_19_s24_c16_pass e hel
  · exact tableRppWLin_19_s24_c17_pass e hel
  · exact tableRppWLin_19_s24_c18_pass e hel
  · exact tableRppWLin_19_s24_c19_pass e hel
  · exact tableRppWLin_19_s24_c20_pass e hel
  · exact tableRppWLin_19_s24_c21_pass e hel

def tableRppWLin_19_s25_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c0_pass :
    ∀ e ∈ tableRppWLin_19_s25_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1371), (19, 2, 1, 921)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c1_pass :
    ∀ e ∈ tableRppWLin_19_s25_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1451), (19, 3, 1, 1451), (19, 3, 2, 1115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c2_pass :
    ∀ e ∈ tableRppWLin_19_s25_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1472), (19, 4, 1, 1472), (19, 4, 2, 1472), (19, 4, 3, 1195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c3_pass :
    ∀ e ∈ tableRppWLin_19_s25_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1453), (19, 5, 1, 1453), (19, 5, 2, 1453), (19, 5, 3, 1453), (19, 5, 4, 1216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c4_pass :
    ∀ e ∈ tableRppWLin_19_s25_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1410), (19, 6, 1, 1410), (19, 6, 2, 1410), (19, 6, 3, 1410), (19, 6, 4, 1410),
   (19, 6, 5, 1197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c5_pass :
    ∀ e ∈ tableRppWLin_19_s25_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1358), (19, 7, 1, 1358), (19, 7, 2, 1358), (19, 7, 3, 1358), (19, 7, 4, 1358),
   (19, 7, 5, 1358), (19, 7, 6, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c6_pass :
    ∀ e ∈ tableRppWLin_19_s25_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1287), (19, 8, 1, 1287), (19, 8, 2, 1287), (19, 8, 3, 1287), (19, 8, 4, 1287),
   (19, 8, 5, 1287), (19, 8, 6, 1287), (19, 8, 7, 1102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c7_pass :
    ∀ e ∈ tableRppWLin_19_s25_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1197), (19, 9, 1, 1197), (19, 9, 2, 1197), (19, 9, 3, 1197), (19, 9, 4, 1197),
   (19, 9, 5, 1197), (19, 9, 6, 1197), (19, 9, 7, 1197), (19, 9, 8, 1031)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c8_pass :
    ∀ e ∈ tableRppWLin_19_s25_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1090), (19, 10, 1, 1090), (19, 10, 2, 1090), (19, 10, 3, 1090), (19, 10, 4, 1090),
   (19, 10, 5, 1090), (19, 10, 6, 1090), (19, 10, 7, 1090), (19, 10, 8, 1090), (19, 10, 9, 941)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c9_pass :
    ∀ e ∈ tableRppWLin_19_s25_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 968), (19, 11, 1, 968), (19, 11, 2, 968), (19, 11, 3, 968), (19, 11, 4, 968),
   (19, 11, 5, 968), (19, 11, 6, 968), (19, 11, 7, 968), (19, 11, 8, 968), (19, 11, 9, 968),
   (19, 11, 10, 834)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c10_pass :
    ∀ e ∈ tableRppWLin_19_s25_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 842), (19, 12, 1, 842), (19, 12, 2, 842), (19, 12, 3, 842), (19, 12, 4, 842),
   (19, 12, 5, 842), (19, 12, 6, 842), (19, 12, 7, 842), (19, 12, 8, 842), (19, 12, 9, 842),
   (19, 12, 10, 842), (19, 12, 11, 712)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c11_pass :
    ∀ e ∈ tableRppWLin_19_s25_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 711), (19, 13, 1, 711), (19, 13, 2, 711), (19, 13, 3, 711), (19, 13, 4, 711),
   (19, 13, 5, 711), (19, 13, 6, 711), (19, 13, 7, 711), (19, 13, 8, 711), (19, 13, 9, 711),
   (19, 13, 10, 711), (19, 13, 11, 711)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c12_pass :
    ∀ e ∈ tableRppWLin_19_s25_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 586)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c13_pass :
    ∀ e ∈ tableRppWLin_19_s25_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 574), (19, 14, 1, 574), (19, 14, 2, 574), (19, 14, 3, 574), (19, 14, 4, 574),
   (19, 14, 5, 574), (19, 14, 6, 574), (19, 14, 7, 574), (19, 14, 8, 574), (19, 14, 9, 574),
   (19, 14, 10, 574), (19, 14, 11, 574)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c14_pass :
    ∀ e ∈ tableRppWLin_19_s25_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 574), (19, 14, 13, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c15_pass :
    ∀ e ∈ tableRppWLin_19_s25_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 435), (19, 15, 1, 435), (19, 15, 2, 435), (19, 15, 3, 435), (19, 15, 4, 435),
   (19, 15, 5, 435), (19, 15, 6, 435), (19, 15, 7, 435), (19, 15, 8, 435), (19, 15, 9, 435),
   (19, 15, 10, 435), (19, 15, 11, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c16_pass :
    ∀ e ∈ tableRppWLin_19_s25_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 435), (19, 15, 13, 435), (19, 15, 14, 318)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c17_pass :
    ∀ e ∈ tableRppWLin_19_s25_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 303), (19, 16, 1, 303), (19, 16, 2, 303), (19, 16, 3, 303), (19, 16, 4, 303),
   (19, 16, 5, 303), (19, 16, 6, 303), (19, 16, 7, 303), (19, 16, 8, 303), (19, 16, 9, 303),
   (19, 16, 10, 303), (19, 16, 11, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c18_pass :
    ∀ e ∈ tableRppWLin_19_s25_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c18 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 303), (19, 16, 13, 303), (19, 16, 14, 260), (19, 16, 15, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c19_pass :
    ∀ e ∈ tableRppWLin_19_s25_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c19 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 167), (19, 17, 2, 167), (19, 17, 3, 165), (19, 17, 4, 163),
   (19, 17, 5, 162), (19, 17, 6, 160), (19, 17, 7, 158), (19, 17, 8, 155), (19, 17, 9, 152),
   (19, 17, 10, 148), (19, 17, 11, 143)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c20_pass :
    ∀ e ∈ tableRppWLin_19_s25_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c20 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_19_s25_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 136), (19, 17, 13, 127), (19, 17, 14, 113), (19, 17, 15, 90), (19, 17, 16, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s25_c21_pass :
    ∀ e ∈ tableRppWLin_19_s25_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s25_c21 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [5/1, 11/1]`, `M = 256`. -/
def tableRppWLin_19_s25 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s25_c0, tableRppWLin_19_s25_c1, tableRppWLin_19_s25_c2, tableRppWLin_19_s25_c3, tableRppWLin_19_s25_c4, tableRppWLin_19_s25_c5, tableRppWLin_19_s25_c6, tableRppWLin_19_s25_c7, tableRppWLin_19_s25_c8, tableRppWLin_19_s25_c9, tableRppWLin_19_s25_c10, tableRppWLin_19_s25_c11, tableRppWLin_19_s25_c12, tableRppWLin_19_s25_c13, tableRppWLin_19_s25_c14, tableRppWLin_19_s25_c15, tableRppWLin_19_s25_c16, tableRppWLin_19_s25_c17, tableRppWLin_19_s25_c18, tableRppWLin_19_s25_c19, tableRppWLin_19_s25_c20, tableRppWLin_19_s25_c21].flatten

theorem tableRppWLin_19_s25_pass :
    ∀ e ∈ tableRppWLin_19_s25, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((11 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_19_s25, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s25_c0_pass e hel
  · exact tableRppWLin_19_s25_c1_pass e hel
  · exact tableRppWLin_19_s25_c2_pass e hel
  · exact tableRppWLin_19_s25_c3_pass e hel
  · exact tableRppWLin_19_s25_c4_pass e hel
  · exact tableRppWLin_19_s25_c5_pass e hel
  · exact tableRppWLin_19_s25_c6_pass e hel
  · exact tableRppWLin_19_s25_c7_pass e hel
  · exact tableRppWLin_19_s25_c8_pass e hel
  · exact tableRppWLin_19_s25_c9_pass e hel
  · exact tableRppWLin_19_s25_c10_pass e hel
  · exact tableRppWLin_19_s25_c11_pass e hel
  · exact tableRppWLin_19_s25_c12_pass e hel
  · exact tableRppWLin_19_s25_c13_pass e hel
  · exact tableRppWLin_19_s25_c14_pass e hel
  · exact tableRppWLin_19_s25_c15_pass e hel
  · exact tableRppWLin_19_s25_c16_pass e hel
  · exact tableRppWLin_19_s25_c17_pass e hel
  · exact tableRppWLin_19_s25_c18_pass e hel
  · exact tableRppWLin_19_s25_c19_pass e hel
  · exact tableRppWLin_19_s25_c20_pass e hel
  · exact tableRppWLin_19_s25_c21_pass e hel

def tableRppWLin_19_s26_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c0_pass :
    ∀ e ∈ tableRppWLin_19_s26_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1365), (19, 2, 1, 909)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c1_pass :
    ∀ e ∈ tableRppWLin_19_s26_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1471), (19, 3, 1, 1471), (19, 3, 2, 1109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c2_pass :
    ∀ e ∈ tableRppWLin_19_s26_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1501), (19, 4, 1, 1501), (19, 4, 2, 1501), (19, 4, 3, 1215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c3_pass :
    ∀ e ∈ tableRppWLin_19_s26_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1486), (19, 5, 1, 1486), (19, 5, 2, 1486), (19, 5, 3, 1486), (19, 5, 4, 1245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c4_pass :
    ∀ e ∈ tableRppWLin_19_s26_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1440), (19, 6, 1, 1440), (19, 6, 2, 1440), (19, 6, 3, 1440), (19, 6, 4, 1440),
   (19, 6, 5, 1230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c5_pass :
    ∀ e ∈ tableRppWLin_19_s26_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1372), (19, 7, 1, 1372), (19, 7, 2, 1372), (19, 7, 3, 1372), (19, 7, 4, 1372),
   (19, 7, 5, 1372), (19, 7, 6, 1184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c6_pass :
    ∀ e ∈ tableRppWLin_19_s26_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1289), (19, 8, 1, 1289), (19, 8, 2, 1289), (19, 8, 3, 1289), (19, 8, 4, 1289),
   (19, 8, 5, 1289), (19, 8, 6, 1289), (19, 8, 7, 1116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c7_pass :
    ∀ e ∈ tableRppWLin_19_s26_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1197), (19, 9, 1, 1197), (19, 9, 2, 1197), (19, 9, 3, 1197), (19, 9, 4, 1197),
   (19, 9, 5, 1197), (19, 9, 6, 1197), (19, 9, 7, 1197), (19, 9, 8, 1033)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c8_pass :
    ∀ e ∈ tableRppWLin_19_s26_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1089), (19, 10, 1, 1089), (19, 10, 2, 1089), (19, 10, 3, 1089), (19, 10, 4, 1089),
   (19, 10, 5, 1089), (19, 10, 6, 1089), (19, 10, 7, 1089), (19, 10, 8, 1089), (19, 10, 9, 941)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c9_pass :
    ∀ e ∈ tableRppWLin_19_s26_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 964), (19, 11, 1, 964), (19, 11, 2, 964), (19, 11, 3, 964), (19, 11, 4, 964),
   (19, 11, 5, 964), (19, 11, 6, 964), (19, 11, 7, 964), (19, 11, 8, 964), (19, 11, 9, 964),
   (19, 11, 10, 833)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c10_pass :
    ∀ e ∈ tableRppWLin_19_s26_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 833), (19, 12, 1, 833), (19, 12, 2, 833), (19, 12, 3, 833), (19, 12, 4, 833),
   (19, 12, 5, 833), (19, 12, 6, 833), (19, 12, 7, 833), (19, 12, 8, 833), (19, 12, 9, 833),
   (19, 12, 10, 833), (19, 12, 11, 708)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c11_pass :
    ∀ e ∈ tableRppWLin_19_s26_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 698), (19, 13, 1, 698), (19, 13, 2, 698), (19, 13, 3, 698), (19, 13, 4, 698),
   (19, 13, 5, 698), (19, 13, 6, 698), (19, 13, 7, 698), (19, 13, 8, 698), (19, 13, 9, 698),
   (19, 13, 10, 698), (19, 13, 11, 698)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c12_pass :
    ∀ e ∈ tableRppWLin_19_s26_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 577)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c13_pass :
    ∀ e ∈ tableRppWLin_19_s26_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 562), (19, 14, 1, 562), (19, 14, 2, 562), (19, 14, 3, 562), (19, 14, 4, 562),
   (19, 14, 5, 562), (19, 14, 6, 562), (19, 14, 7, 562), (19, 14, 8, 562), (19, 14, 9, 562),
   (19, 14, 10, 562), (19, 14, 11, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c14_pass :
    ∀ e ∈ tableRppWLin_19_s26_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 562), (19, 14, 13, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c15_pass :
    ∀ e ∈ tableRppWLin_19_s26_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 426), (19, 15, 1, 426), (19, 15, 2, 426), (19, 15, 3, 426), (19, 15, 4, 426),
   (19, 15, 5, 426), (19, 15, 6, 426), (19, 15, 7, 426), (19, 15, 8, 426), (19, 15, 9, 426),
   (19, 15, 10, 426), (19, 15, 11, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c16_pass :
    ∀ e ∈ tableRppWLin_19_s26_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 426), (19, 15, 13, 426), (19, 15, 14, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c17_pass :
    ∀ e ∈ tableRppWLin_19_s26_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 297), (19, 16, 1, 297), (19, 16, 2, 297), (19, 16, 3, 297), (19, 16, 4, 297),
   (19, 16, 5, 297), (19, 16, 6, 297), (19, 16, 7, 297), (19, 16, 8, 297), (19, 16, 9, 297),
   (19, 16, 10, 297), (19, 16, 11, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c18_pass :
    ∀ e ∈ tableRppWLin_19_s26_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 297), (19, 16, 13, 297), (19, 16, 14, 254), (19, 16, 15, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c19_pass :
    ∀ e ∈ tableRppWLin_19_s26_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 164), (19, 17, 2, 163), (19, 17, 3, 161), (19, 17, 4, 160),
   (19, 17, 5, 158), (19, 17, 6, 157), (19, 17, 7, 154), (19, 17, 8, 152), (19, 17, 9, 148),
   (19, 17, 10, 144), (19, 17, 11, 139)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c20_pass :
    ∀ e ∈ tableRppWLin_19_s26_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s26_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 132), (19, 17, 13, 123), (19, 17, 14, 109), (19, 17, 15, 86), (19, 17, 16, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s26_c21_pass :
    ∀ e ∈ tableRppWLin_19_s26_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s26_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [7/1, 133/10]`, `M = 256`. -/
def tableRppWLin_19_s26 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s26_c0, tableRppWLin_19_s26_c1, tableRppWLin_19_s26_c2, tableRppWLin_19_s26_c3, tableRppWLin_19_s26_c4, tableRppWLin_19_s26_c5, tableRppWLin_19_s26_c6, tableRppWLin_19_s26_c7, tableRppWLin_19_s26_c8, tableRppWLin_19_s26_c9, tableRppWLin_19_s26_c10, tableRppWLin_19_s26_c11, tableRppWLin_19_s26_c12, tableRppWLin_19_s26_c13, tableRppWLin_19_s26_c14, tableRppWLin_19_s26_c15, tableRppWLin_19_s26_c16, tableRppWLin_19_s26_c17, tableRppWLin_19_s26_c18, tableRppWLin_19_s26_c19, tableRppWLin_19_s26_c20, tableRppWLin_19_s26_c21].flatten

theorem tableRppWLin_19_s26_pass :
    ∀ e ∈ tableRppWLin_19_s26, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((133 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s26, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s26_c0_pass e hel
  · exact tableRppWLin_19_s26_c1_pass e hel
  · exact tableRppWLin_19_s26_c2_pass e hel
  · exact tableRppWLin_19_s26_c3_pass e hel
  · exact tableRppWLin_19_s26_c4_pass e hel
  · exact tableRppWLin_19_s26_c5_pass e hel
  · exact tableRppWLin_19_s26_c6_pass e hel
  · exact tableRppWLin_19_s26_c7_pass e hel
  · exact tableRppWLin_19_s26_c8_pass e hel
  · exact tableRppWLin_19_s26_c9_pass e hel
  · exact tableRppWLin_19_s26_c10_pass e hel
  · exact tableRppWLin_19_s26_c11_pass e hel
  · exact tableRppWLin_19_s26_c12_pass e hel
  · exact tableRppWLin_19_s26_c13_pass e hel
  · exact tableRppWLin_19_s26_c14_pass e hel
  · exact tableRppWLin_19_s26_c15_pass e hel
  · exact tableRppWLin_19_s26_c16_pass e hel
  · exact tableRppWLin_19_s26_c17_pass e hel
  · exact tableRppWLin_19_s26_c18_pass e hel
  · exact tableRppWLin_19_s26_c19_pass e hel
  · exact tableRppWLin_19_s26_c20_pass e hel
  · exact tableRppWLin_19_s26_c21_pass e hel

def tableRppWLin_19_s27_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c0_pass :
    ∀ e ∈ tableRppWLin_19_s27_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1365), (19, 2, 1, 909)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c1_pass :
    ∀ e ∈ tableRppWLin_19_s27_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1471), (19, 3, 1, 1471), (19, 3, 2, 1109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c2_pass :
    ∀ e ∈ tableRppWLin_19_s27_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1511), (19, 4, 1, 1511), (19, 4, 2, 1511), (19, 4, 3, 1215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c3_pass :
    ∀ e ∈ tableRppWLin_19_s27_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1505), (19, 5, 1, 1505), (19, 5, 2, 1505), (19, 5, 3, 1505), (19, 5, 4, 1255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c4_pass :
    ∀ e ∈ tableRppWLin_19_s27_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1463), (19, 6, 1, 1463), (19, 6, 2, 1463), (19, 6, 3, 1463), (19, 6, 4, 1463),
   (19, 6, 5, 1249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c5_pass :
    ∀ e ∈ tableRppWLin_19_s27_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1394), (19, 7, 1, 1394), (19, 7, 2, 1394), (19, 7, 3, 1394), (19, 7, 4, 1394),
   (19, 7, 5, 1394), (19, 7, 6, 1207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c6_pass :
    ∀ e ∈ tableRppWLin_19_s27_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1306), (19, 8, 1, 1306), (19, 8, 2, 1306), (19, 8, 3, 1306), (19, 8, 4, 1306),
   (19, 8, 5, 1306), (19, 8, 6, 1306), (19, 8, 7, 1138)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c7_pass :
    ∀ e ∈ tableRppWLin_19_s27_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1204), (19, 9, 1, 1204), (19, 9, 2, 1204), (19, 9, 3, 1204), (19, 9, 4, 1204),
   (19, 9, 5, 1204), (19, 9, 6, 1204), (19, 9, 7, 1204), (19, 9, 8, 1050)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c8_pass :
    ∀ e ∈ tableRppWLin_19_s27_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 1089), (19, 10, 1, 1089), (19, 10, 2, 1089), (19, 10, 3, 1089), (19, 10, 4, 1089),
   (19, 10, 5, 1089), (19, 10, 6, 1089), (19, 10, 7, 1089), (19, 10, 8, 1089), (19, 10, 9, 948)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c9_pass :
    ∀ e ∈ tableRppWLin_19_s27_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 964), (19, 11, 1, 964), (19, 11, 2, 964), (19, 11, 3, 964), (19, 11, 4, 964),
   (19, 11, 5, 964), (19, 11, 6, 964), (19, 11, 7, 964), (19, 11, 8, 964), (19, 11, 9, 964),
   (19, 11, 10, 833)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c10_pass :
    ∀ e ∈ tableRppWLin_19_s27_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 833), (19, 12, 1, 833), (19, 12, 2, 833), (19, 12, 3, 833), (19, 12, 4, 833),
   (19, 12, 5, 833), (19, 12, 6, 833), (19, 12, 7, 833), (19, 12, 8, 833), (19, 12, 9, 833),
   (19, 12, 10, 833), (19, 12, 11, 708)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c11_pass :
    ∀ e ∈ tableRppWLin_19_s27_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 698), (19, 13, 1, 698), (19, 13, 2, 698), (19, 13, 3, 698), (19, 13, 4, 698),
   (19, 13, 5, 698), (19, 13, 6, 698), (19, 13, 7, 698), (19, 13, 8, 698), (19, 13, 9, 698),
   (19, 13, 10, 698), (19, 13, 11, 698)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c12_pass :
    ∀ e ∈ tableRppWLin_19_s27_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 577)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c13_pass :
    ∀ e ∈ tableRppWLin_19_s27_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 562), (19, 14, 1, 562), (19, 14, 2, 562), (19, 14, 3, 562), (19, 14, 4, 562),
   (19, 14, 5, 562), (19, 14, 6, 562), (19, 14, 7, 562), (19, 14, 8, 562), (19, 14, 9, 562),
   (19, 14, 10, 562), (19, 14, 11, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c14_pass :
    ∀ e ∈ tableRppWLin_19_s27_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 562), (19, 14, 13, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c15_pass :
    ∀ e ∈ tableRppWLin_19_s27_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 426), (19, 15, 1, 426), (19, 15, 2, 426), (19, 15, 3, 426), (19, 15, 4, 426),
   (19, 15, 5, 426), (19, 15, 6, 426), (19, 15, 7, 426), (19, 15, 8, 426), (19, 15, 9, 426),
   (19, 15, 10, 426), (19, 15, 11, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c16_pass :
    ∀ e ∈ tableRppWLin_19_s27_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 426), (19, 15, 13, 426), (19, 15, 14, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c17_pass :
    ∀ e ∈ tableRppWLin_19_s27_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c17 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 297), (19, 16, 1, 297), (19, 16, 2, 297), (19, 16, 3, 297), (19, 16, 4, 297),
   (19, 16, 5, 297), (19, 16, 6, 297), (19, 16, 7, 297), (19, 16, 8, 297), (19, 16, 9, 297),
   (19, 16, 10, 297), (19, 16, 11, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c18_pass :
    ∀ e ∈ tableRppWLin_19_s27_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c18 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 297), (19, 16, 13, 297), (19, 16, 14, 254), (19, 16, 15, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c19_pass :
    ∀ e ∈ tableRppWLin_19_s27_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c19 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 165), (19, 17, 1, 164), (19, 17, 2, 163), (19, 17, 3, 161), (19, 17, 4, 160),
   (19, 17, 5, 158), (19, 17, 6, 157), (19, 17, 7, 154), (19, 17, 8, 152), (19, 17, 9, 148),
   (19, 17, 10, 144), (19, 17, 11, 139)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c20_pass :
    ∀ e ∈ tableRppWLin_19_s27_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c20 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

def tableRppWLin_19_s27_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 132), (19, 17, 13, 123), (19, 17, 14, 109), (19, 17, 15, 86), (19, 17, 16, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_19_s27_c21_pass :
    ∀ e ∈ tableRppWLin_19_s27_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 133 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_19_s27_c21 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((133 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((133 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 19`, `W ∈ [11/1, 133/10]`, `M = 256`. -/
def tableRppWLin_19_s27 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_19_s27_c0, tableRppWLin_19_s27_c1, tableRppWLin_19_s27_c2, tableRppWLin_19_s27_c3, tableRppWLin_19_s27_c4, tableRppWLin_19_s27_c5, tableRppWLin_19_s27_c6, tableRppWLin_19_s27_c7, tableRppWLin_19_s27_c8, tableRppWLin_19_s27_c9, tableRppWLin_19_s27_c10, tableRppWLin_19_s27_c11, tableRppWLin_19_s27_c12, tableRppWLin_19_s27_c13, tableRppWLin_19_s27_c14, tableRppWLin_19_s27_c15, tableRppWLin_19_s27_c16, tableRppWLin_19_s27_c17, tableRppWLin_19_s27_c18, tableRppWLin_19_s27_c19, tableRppWLin_19_s27_c20, tableRppWLin_19_s27_c21].flatten

theorem tableRppWLin_19_s27_pass :
    ∀ e ∈ tableRppWLin_19_s27, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((133 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_19_s27, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s27_c0_pass e hel
  · exact tableRppWLin_19_s27_c1_pass e hel
  · exact tableRppWLin_19_s27_c2_pass e hel
  · exact tableRppWLin_19_s27_c3_pass e hel
  · exact tableRppWLin_19_s27_c4_pass e hel
  · exact tableRppWLin_19_s27_c5_pass e hel
  · exact tableRppWLin_19_s27_c6_pass e hel
  · exact tableRppWLin_19_s27_c7_pass e hel
  · exact tableRppWLin_19_s27_c8_pass e hel
  · exact tableRppWLin_19_s27_c9_pass e hel
  · exact tableRppWLin_19_s27_c10_pass e hel
  · exact tableRppWLin_19_s27_c11_pass e hel
  · exact tableRppWLin_19_s27_c12_pass e hel
  · exact tableRppWLin_19_s27_c13_pass e hel
  · exact tableRppWLin_19_s27_c14_pass e hel
  · exact tableRppWLin_19_s27_c15_pass e hel
  · exact tableRppWLin_19_s27_c16_pass e hel
  · exact tableRppWLin_19_s27_c17_pass e hel
  · exact tableRppWLin_19_s27_c18_pass e hel
  · exact tableRppWLin_19_s27_c19_pass e hel
  · exact tableRppWLin_19_s27_c20_pass e hel
  · exact tableRppWLin_19_s27_c21_pass e hel

/-- Master list of verified `(n, W_lo, W_hi, rows)` linear-metric slices (`n = 19`, `M = 256`). -/
def rppWLinSliceTables : List (ℕ × ℚ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (19, (7 : ℚ) / 10, (1 : ℚ), tableRppWLin_19_s0),
  (19, (1 : ℚ), (23 : ℚ) / 20, tableRppWLin_19_s1),
  (19, (23 : ℚ) / 20, (5 : ℚ) / 4, tableRppWLin_19_s2),
  (19, (5 : ℚ) / 4, (27 : ℚ) / 20, tableRppWLin_19_s3),
  (19, (27 : ℚ) / 20, (7 : ℚ) / 5, tableRppWLin_19_s4),
  (19, (7 : ℚ) / 5, (29 : ℚ) / 20, tableRppWLin_19_s5),
  (19, (29 : ℚ) / 20, (3 : ℚ) / 2, tableRppWLin_19_s6),
  (19, (3 : ℚ) / 2, (31 : ℚ) / 20, tableRppWLin_19_s7),
  (19, (31 : ℚ) / 20, (8 : ℚ) / 5, tableRppWLin_19_s8),
  (19, (8 : ℚ) / 5, (33 : ℚ) / 20, tableRppWLin_19_s9),
  (19, (33 : ℚ) / 20, (17 : ℚ) / 10, tableRppWLin_19_s10),
  (19, (17 : ℚ) / 10, (7 : ℚ) / 4, tableRppWLin_19_s11),
  (19, (17 : ℚ) / 10, (9 : ℚ) / 5, tableRppWLin_19_s12),
  (19, (7 : ℚ) / 4, (37 : ℚ) / 20, tableRppWLin_19_s13),
  (19, (9 : ℚ) / 5, (19 : ℚ) / 10, tableRppWLin_19_s14),
  (19, (37 : ℚ) / 20, (39 : ℚ) / 20, tableRppWLin_19_s15),
  (19, (19 : ℚ) / 10, (41 : ℚ) / 20, tableRppWLin_19_s16),
  (19, (39 : ℚ) / 20, (21 : ℚ) / 10, tableRppWLin_19_s17),
  (19, (41 : ℚ) / 20, (9 : ℚ) / 4, tableRppWLin_19_s18),
  (19, (21 : ℚ) / 10, (23 : ℚ) / 10, tableRppWLin_19_s19),
  (19, (9 : ℚ) / 4, (27 : ℚ) / 10, tableRppWLin_19_s20),
  (19, (23 : ℚ) / 10, (29 : ℚ) / 10, tableRppWLin_19_s21),
  (19, (27 : ℚ) / 10, (9 : ℚ) / 2, tableRppWLin_19_s22),
  (19, (29 : ℚ) / 10, (5 : ℚ), tableRppWLin_19_s23),
  (19, (9 : ℚ) / 2, (7 : ℚ), tableRppWLin_19_s24),
  (19, (5 : ℚ), (11 : ℚ), tableRppWLin_19_s25),
  (19, (7 : ℚ), (133 : ℚ) / 10, tableRppWLin_19_s26),
  (19, (11 : ℚ), (133 : ℚ) / 10, tableRppWLin_19_s27)
]

/-- Global soundness of `rppWLinSliceTables`. -/
theorem rppAllOKWLinQ_table_sound :
    ∀ entry ∈ rppWLinSliceTables, ∀ e ∈ entry.2.2.2,
      RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 entry.2.1 entry.2.2.1 := by
  intro entry hentry e he
  simp only [rppWLinSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_19_s0_pass e he
  · exact tableRppWLin_19_s1_pass e he
  · exact tableRppWLin_19_s2_pass e he
  · exact tableRppWLin_19_s3_pass e he
  · exact tableRppWLin_19_s4_pass e he
  · exact tableRppWLin_19_s5_pass e he
  · exact tableRppWLin_19_s6_pass e he
  · exact tableRppWLin_19_s7_pass e he
  · exact tableRppWLin_19_s8_pass e he
  · exact tableRppWLin_19_s9_pass e he
  · exact tableRppWLin_19_s10_pass e he
  · exact tableRppWLin_19_s11_pass e he
  · exact tableRppWLin_19_s12_pass e he
  · exact tableRppWLin_19_s13_pass e he
  · exact tableRppWLin_19_s14_pass e he
  · exact tableRppWLin_19_s15_pass e he
  · exact tableRppWLin_19_s16_pass e he
  · exact tableRppWLin_19_s17_pass e he
  · exact tableRppWLin_19_s18_pass e he
  · exact tableRppWLin_19_s19_pass e he
  · exact tableRppWLin_19_s20_pass e he
  · exact tableRppWLin_19_s21_pass e he
  · exact tableRppWLin_19_s22_pass e he
  · exact tableRppWLin_19_s23_pass e he
  · exact tableRppWLin_19_s24_pass e he
  · exact tableRppWLin_19_s25_pass e he
  · exact tableRppWLin_19_s26_pass e he
  · exact tableRppWLin_19_s27_pass e he

def lookupRppWLinShift (n j s : ℕ) (W_lo W_hi : ℚ) : Option ℕ :=
  match rppWLinSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_lo && entry.2.2.1 == W_hi) with
  | none => none
  | some entry =>
    match entry.2.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => none
    | some e => some e.2.2.2

theorem rppAllOKWLinQ_of_lookup {n j s a : ℕ} {W_lo W_hi : ℚ}
    (h : lookupRppWLinShift n j s W_lo W_hi = some a) :
    RppAllOKWLinQ 256 2 n j s a 256 W_lo W_hi := by
  unfold lookupRppWLinShift at h
  cases hfind1 : rppWLinSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_lo && entry.2.2.1 == W_hi) with
  | none => rw [hfind1] at h; dsimp only at h; cases h
  | some entry =>
    rw [hfind1] at h; dsimp only at h
    have hentry_mem : entry ∈ rppWLinSliceTables := List.mem_of_find?_eq_some hfind1
    have hentry_pred := List.find?_some hfind1
    simp only [Bool.and_eq_true, beq_iff_eq] at hentry_pred
    cases hfind2 : entry.2.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => rw [hfind2] at h; dsimp only at h; cases h
    | some e =>
      rw [hfind2] at h; dsimp only at h; simp only [Option.some.injEq] at h
      have he_mem : e ∈ entry.2.2.2 := List.mem_of_find?_eq_some hfind2
      have he_pred := List.find?_some hfind2
      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
      have hok := rppAllOKWLinQ_table_sound entry hentry_mem e he_mem
      rw [← hentry_pred.1.2, ← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]
      exact hok

end LonelyRunner.BudgetTablesWLin19
