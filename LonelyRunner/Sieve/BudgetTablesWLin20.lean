module

public import LonelyRunner.Sieve.LinearMetricW

@[expose] public section

/-!
# Kernel-Verified Linear-Metric `Mix(.70, 1.0)` W-Sliced Lemma R++ Budget Tables (`n = 20`, `Q = 256`, `ρmin = 2`, `M = 256`)

Generated deterministically by `tools/wbounds` (`lr-wbounds rpp-w --metric mix70_100`).
Certifies `RppAllOKWLinQ` (with `W_lo` / `u₀ = 1` split for `q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`)
purely in the Lean kernel (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.BudgetTablesWLin20

open LonelyRunner.LinearMetricW

def tableRppWLin_20_s0_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c0_pass :
    ∀ e ∈ tableRppWLin_20_s0_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1275), (20, 2, 1, 802)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c1_pass :
    ∀ e ∈ tableRppWLin_20_s0_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1414), (20, 3, 1, 1414), (20, 3, 2, 1019)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c2_pass :
    ∀ e ∈ tableRppWLin_20_s0_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1493), (20, 4, 1, 1493), (20, 4, 2, 1493), (20, 4, 3, 1158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c3_pass :
    ∀ e ∈ tableRppWLin_20_s0_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1525), (20, 5, 1, 1525), (20, 5, 2, 1525), (20, 5, 3, 1525), (20, 5, 4, 1237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c4_pass :
    ∀ e ∈ tableRppWLin_20_s0_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1520), (20, 6, 1, 1520), (20, 6, 2, 1520), (20, 6, 3, 1520), (20, 6, 4, 1520),
   (20, 6, 5, 1269)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c5_pass :
    ∀ e ∈ tableRppWLin_20_s0_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1485), (20, 7, 1, 1485), (20, 7, 2, 1485), (20, 7, 3, 1485), (20, 7, 4, 1485),
   (20, 7, 5, 1485), (20, 7, 6, 1264)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c6_pass :
    ∀ e ∈ tableRppWLin_20_s0_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1427), (20, 8, 1, 1427), (20, 8, 2, 1427), (20, 8, 3, 1427), (20, 8, 4, 1427),
   (20, 8, 5, 1427), (20, 8, 6, 1427), (20, 8, 7, 1229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c7_pass :
    ∀ e ∈ tableRppWLin_20_s0_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1349), (20, 9, 1, 1349), (20, 9, 2, 1349), (20, 9, 3, 1349), (20, 9, 4, 1349),
   (20, 9, 5, 1349), (20, 9, 6, 1349), (20, 9, 7, 1349), (20, 9, 8, 1171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c8_pass :
    ∀ e ∈ tableRppWLin_20_s0_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1256), (20, 10, 1, 1256), (20, 10, 2, 1256), (20, 10, 3, 1256), (20, 10, 4, 1256),
   (20, 10, 5, 1256), (20, 10, 6, 1256), (20, 10, 7, 1256), (20, 10, 8, 1256), (20, 10, 9, 1093)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c9_pass :
    ∀ e ∈ tableRppWLin_20_s0_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1149), (20, 11, 1, 1149), (20, 11, 2, 1149), (20, 11, 3, 1149), (20, 11, 4, 1149),
   (20, 11, 5, 1149), (20, 11, 6, 1149), (20, 11, 7, 1149), (20, 11, 8, 1149), (20, 11, 9, 1149),
   (20, 11, 10, 1000)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c10_pass :
    ∀ e ∈ tableRppWLin_20_s0_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1032), (20, 12, 1, 1032), (20, 12, 2, 1032), (20, 12, 3, 1032), (20, 12, 4, 1032),
   (20, 12, 5, 1032), (20, 12, 6, 1032), (20, 12, 7, 1032), (20, 12, 8, 1032), (20, 12, 9, 1032),
   (20, 12, 10, 1032), (20, 12, 11, 893)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c11_pass :
    ∀ e ∈ tableRppWLin_20_s0_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 907), (20, 13, 1, 907), (20, 13, 2, 907), (20, 13, 3, 907), (20, 13, 4, 907),
   (20, 13, 5, 907), (20, 13, 6, 907), (20, 13, 7, 907), (20, 13, 8, 907), (20, 13, 9, 907),
   (20, 13, 10, 907), (20, 13, 11, 907)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c12_pass :
    ∀ e ∈ tableRppWLin_20_s0_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 776)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c13_pass :
    ∀ e ∈ tableRppWLin_20_s0_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 776), (20, 14, 1, 776), (20, 14, 2, 776), (20, 14, 3, 776), (20, 14, 4, 776),
   (20, 14, 5, 776), (20, 14, 6, 776), (20, 14, 7, 776), (20, 14, 8, 776), (20, 14, 9, 776),
   (20, 14, 10, 776), (20, 14, 11, 776)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c14_pass :
    ∀ e ∈ tableRppWLin_20_s0_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 776), (20, 14, 13, 651)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c15_pass :
    ∀ e ∈ tableRppWLin_20_s0_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 641), (20, 15, 1, 641), (20, 15, 2, 641), (20, 15, 3, 641), (20, 15, 4, 641),
   (20, 15, 5, 641), (20, 15, 6, 641), (20, 15, 7, 641), (20, 15, 8, 641), (20, 15, 9, 641),
   (20, 15, 10, 641), (20, 15, 11, 641)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c16_pass :
    ∀ e ∈ tableRppWLin_20_s0_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 641), (20, 15, 13, 641), (20, 15, 14, 520)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c17_pass :
    ∀ e ∈ tableRppWLin_20_s0_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 505), (20, 16, 1, 505), (20, 16, 2, 505), (20, 16, 3, 505), (20, 16, 4, 505),
   (20, 16, 5, 505), (20, 16, 6, 505), (20, 16, 7, 505), (20, 16, 8, 505), (20, 16, 9, 505),
   (20, 16, 10, 505), (20, 16, 11, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c18_pass :
    ∀ e ∈ tableRppWLin_20_s0_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 505), (20, 16, 13, 505), (20, 16, 14, 505), (20, 16, 15, 385)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c19_pass :
    ∀ e ∈ tableRppWLin_20_s0_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 371), (20, 17, 1, 371), (20, 17, 2, 371), (20, 17, 3, 371), (20, 17, 4, 371),
   (20, 17, 5, 371), (20, 17, 6, 371), (20, 17, 7, 371), (20, 17, 8, 371), (20, 17, 9, 371),
   (20, 17, 10, 371), (20, 17, 11, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c20_pass :
    ∀ e ∈ tableRppWLin_20_s0_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 371), (20, 17, 13, 371), (20, 17, 14, 371), (20, 17, 15, 329), (20, 17, 16, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c21_pass :
    ∀ e ∈ tableRppWLin_20_s0_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c22_pass :
    ∀ e ∈ tableRppWLin_20_s0_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c22 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_20_s0_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 157),
   (20, 18, 17, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s0_c23_pass :
    ∀ e ∈ tableRppWLin_20_s0_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s0_c23 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [7/10, 1/1]`, `M = 256`. -/
def tableRppWLin_20_s0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s0_c0, tableRppWLin_20_s0_c1, tableRppWLin_20_s0_c2, tableRppWLin_20_s0_c3, tableRppWLin_20_s0_c4, tableRppWLin_20_s0_c5, tableRppWLin_20_s0_c6, tableRppWLin_20_s0_c7, tableRppWLin_20_s0_c8, tableRppWLin_20_s0_c9, tableRppWLin_20_s0_c10, tableRppWLin_20_s0_c11, tableRppWLin_20_s0_c12, tableRppWLin_20_s0_c13, tableRppWLin_20_s0_c14, tableRppWLin_20_s0_c15, tableRppWLin_20_s0_c16, tableRppWLin_20_s0_c17, tableRppWLin_20_s0_c18, tableRppWLin_20_s0_c19, tableRppWLin_20_s0_c20, tableRppWLin_20_s0_c21, tableRppWLin_20_s0_c22, tableRppWLin_20_s0_c23].flatten

theorem tableRppWLin_20_s0_pass :
    ∀ e ∈ tableRppWLin_20_s0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s0_c0_pass e hel
  · exact tableRppWLin_20_s0_c1_pass e hel
  · exact tableRppWLin_20_s0_c2_pass e hel
  · exact tableRppWLin_20_s0_c3_pass e hel
  · exact tableRppWLin_20_s0_c4_pass e hel
  · exact tableRppWLin_20_s0_c5_pass e hel
  · exact tableRppWLin_20_s0_c6_pass e hel
  · exact tableRppWLin_20_s0_c7_pass e hel
  · exact tableRppWLin_20_s0_c8_pass e hel
  · exact tableRppWLin_20_s0_c9_pass e hel
  · exact tableRppWLin_20_s0_c10_pass e hel
  · exact tableRppWLin_20_s0_c11_pass e hel
  · exact tableRppWLin_20_s0_c12_pass e hel
  · exact tableRppWLin_20_s0_c13_pass e hel
  · exact tableRppWLin_20_s0_c14_pass e hel
  · exact tableRppWLin_20_s0_c15_pass e hel
  · exact tableRppWLin_20_s0_c16_pass e hel
  · exact tableRppWLin_20_s0_c17_pass e hel
  · exact tableRppWLin_20_s0_c18_pass e hel
  · exact tableRppWLin_20_s0_c19_pass e hel
  · exact tableRppWLin_20_s0_c20_pass e hel
  · exact tableRppWLin_20_s0_c21_pass e hel
  · exact tableRppWLin_20_s0_c22_pass e hel
  · exact tableRppWLin_20_s0_c23_pass e hel

def tableRppWLin_20_s1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c0_pass :
    ∀ e ∈ tableRppWLin_20_s1_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1275), (20, 2, 1, 858)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c1_pass :
    ∀ e ∈ tableRppWLin_20_s1_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1414), (20, 3, 1, 1414), (20, 3, 2, 1019)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c2_pass :
    ∀ e ∈ tableRppWLin_20_s1_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1492), (20, 4, 1, 1492), (20, 4, 2, 1492), (20, 4, 3, 1158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c3_pass :
    ∀ e ∈ tableRppWLin_20_s1_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1524), (20, 5, 1, 1524), (20, 5, 2, 1524), (20, 5, 3, 1524), (20, 5, 4, 1236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c4_pass :
    ∀ e ∈ tableRppWLin_20_s1_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c4 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1519), (20, 6, 1, 1519), (20, 6, 2, 1519), (20, 6, 3, 1519), (20, 6, 4, 1519),
   (20, 6, 5, 1268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c5_pass :
    ∀ e ∈ tableRppWLin_20_s1_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c5 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1485), (20, 7, 1, 1485), (20, 7, 2, 1485), (20, 7, 3, 1485), (20, 7, 4, 1485),
   (20, 7, 5, 1485), (20, 7, 6, 1263)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c6_pass :
    ∀ e ∈ tableRppWLin_20_s1_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c6 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1426), (20, 8, 1, 1426), (20, 8, 2, 1426), (20, 8, 3, 1426), (20, 8, 4, 1426),
   (20, 8, 5, 1426), (20, 8, 6, 1426), (20, 8, 7, 1229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c7_pass :
    ∀ e ∈ tableRppWLin_20_s1_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c7 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1348), (20, 9, 1, 1348), (20, 9, 2, 1348), (20, 9, 3, 1348), (20, 9, 4, 1348),
   (20, 9, 5, 1348), (20, 9, 6, 1348), (20, 9, 7, 1348), (20, 9, 8, 1170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c8_pass :
    ∀ e ∈ tableRppWLin_20_s1_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c8 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1255), (20, 10, 1, 1255), (20, 10, 2, 1255), (20, 10, 3, 1255), (20, 10, 4, 1255),
   (20, 10, 5, 1255), (20, 10, 6, 1255), (20, 10, 7, 1255), (20, 10, 8, 1255), (20, 10, 9, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c9_pass :
    ∀ e ∈ tableRppWLin_20_s1_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c9 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1148), (20, 11, 1, 1148), (20, 11, 2, 1148), (20, 11, 3, 1148), (20, 11, 4, 1148),
   (20, 11, 5, 1148), (20, 11, 6, 1148), (20, 11, 7, 1148), (20, 11, 8, 1148), (20, 11, 9, 1148),
   (20, 11, 10, 999)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c10_pass :
    ∀ e ∈ tableRppWLin_20_s1_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c10 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1031), (20, 12, 1, 1031), (20, 12, 2, 1031), (20, 12, 3, 1031), (20, 12, 4, 1031),
   (20, 12, 5, 1031), (20, 12, 6, 1031), (20, 12, 7, 1031), (20, 12, 8, 1031), (20, 12, 9, 1031),
   (20, 12, 10, 1031), (20, 12, 11, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c11_pass :
    ∀ e ∈ tableRppWLin_20_s1_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c11 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 906), (20, 13, 1, 906), (20, 13, 2, 906), (20, 13, 3, 906), (20, 13, 4, 906),
   (20, 13, 5, 906), (20, 13, 6, 906), (20, 13, 7, 906), (20, 13, 8, 906), (20, 13, 9, 906),
   (20, 13, 10, 906), (20, 13, 11, 906)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c12_pass :
    ∀ e ∈ tableRppWLin_20_s1_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c12 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 775)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c13_pass :
    ∀ e ∈ tableRppWLin_20_s1_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c13 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 775), (20, 14, 1, 775), (20, 14, 2, 775), (20, 14, 3, 775), (20, 14, 4, 775),
   (20, 14, 5, 775), (20, 14, 6, 775), (20, 14, 7, 775), (20, 14, 8, 775), (20, 14, 9, 775),
   (20, 14, 10, 775), (20, 14, 11, 775)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c14_pass :
    ∀ e ∈ tableRppWLin_20_s1_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c14 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 775), (20, 14, 13, 650)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c15_pass :
    ∀ e ∈ tableRppWLin_20_s1_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c15 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 640), (20, 15, 1, 640), (20, 15, 2, 640), (20, 15, 3, 640), (20, 15, 4, 640),
   (20, 15, 5, 640), (20, 15, 6, 640), (20, 15, 7, 640), (20, 15, 8, 640), (20, 15, 9, 640),
   (20, 15, 10, 640), (20, 15, 11, 640)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c16_pass :
    ∀ e ∈ tableRppWLin_20_s1_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c16 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 640), (20, 15, 13, 640), (20, 15, 14, 519)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c17_pass :
    ∀ e ∈ tableRppWLin_20_s1_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c17 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 504), (20, 16, 1, 504), (20, 16, 2, 504), (20, 16, 3, 504), (20, 16, 4, 504),
   (20, 16, 5, 504), (20, 16, 6, 504), (20, 16, 7, 504), (20, 16, 8, 504), (20, 16, 9, 504),
   (20, 16, 10, 504), (20, 16, 11, 504)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c18_pass :
    ∀ e ∈ tableRppWLin_20_s1_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c18 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 504), (20, 16, 13, 504), (20, 16, 14, 504), (20, 16, 15, 384)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c19_pass :
    ∀ e ∈ tableRppWLin_20_s1_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c19 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 369), (20, 17, 1, 369), (20, 17, 2, 369), (20, 17, 3, 369), (20, 17, 4, 369),
   (20, 17, 5, 369), (20, 17, 6, 369), (20, 17, 7, 369), (20, 17, 8, 369), (20, 17, 9, 369),
   (20, 17, 10, 369), (20, 17, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c20_pass :
    ∀ e ∈ tableRppWLin_20_s1_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c20 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 369), (20, 17, 13, 369), (20, 17, 14, 369), (20, 17, 15, 328), (20, 17, 16, 248)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c21_pass :
    ∀ e ∈ tableRppWLin_20_s1_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c21 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c22_pass :
    ∀ e ∈ tableRppWLin_20_s1_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c22 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s1_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 155),
   (20, 18, 17, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s1_c23_pass :
    ∀ e ∈ tableRppWLin_20_s1_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s1_c23 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [1/1, 23/20]`, `M = 256`. -/
def tableRppWLin_20_s1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s1_c0, tableRppWLin_20_s1_c1, tableRppWLin_20_s1_c2, tableRppWLin_20_s1_c3, tableRppWLin_20_s1_c4, tableRppWLin_20_s1_c5, tableRppWLin_20_s1_c6, tableRppWLin_20_s1_c7, tableRppWLin_20_s1_c8, tableRppWLin_20_s1_c9, tableRppWLin_20_s1_c10, tableRppWLin_20_s1_c11, tableRppWLin_20_s1_c12, tableRppWLin_20_s1_c13, tableRppWLin_20_s1_c14, tableRppWLin_20_s1_c15, tableRppWLin_20_s1_c16, tableRppWLin_20_s1_c17, tableRppWLin_20_s1_c18, tableRppWLin_20_s1_c19, tableRppWLin_20_s1_c20, tableRppWLin_20_s1_c21, tableRppWLin_20_s1_c22, tableRppWLin_20_s1_c23].flatten

theorem tableRppWLin_20_s1_pass :
    ∀ e ∈ tableRppWLin_20_s1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s1, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s1_c0_pass e hel
  · exact tableRppWLin_20_s1_c1_pass e hel
  · exact tableRppWLin_20_s1_c2_pass e hel
  · exact tableRppWLin_20_s1_c3_pass e hel
  · exact tableRppWLin_20_s1_c4_pass e hel
  · exact tableRppWLin_20_s1_c5_pass e hel
  · exact tableRppWLin_20_s1_c6_pass e hel
  · exact tableRppWLin_20_s1_c7_pass e hel
  · exact tableRppWLin_20_s1_c8_pass e hel
  · exact tableRppWLin_20_s1_c9_pass e hel
  · exact tableRppWLin_20_s1_c10_pass e hel
  · exact tableRppWLin_20_s1_c11_pass e hel
  · exact tableRppWLin_20_s1_c12_pass e hel
  · exact tableRppWLin_20_s1_c13_pass e hel
  · exact tableRppWLin_20_s1_c14_pass e hel
  · exact tableRppWLin_20_s1_c15_pass e hel
  · exact tableRppWLin_20_s1_c16_pass e hel
  · exact tableRppWLin_20_s1_c17_pass e hel
  · exact tableRppWLin_20_s1_c18_pass e hel
  · exact tableRppWLin_20_s1_c19_pass e hel
  · exact tableRppWLin_20_s1_c20_pass e hel
  · exact tableRppWLin_20_s1_c21_pass e hel
  · exact tableRppWLin_20_s1_c22_pass e hel
  · exact tableRppWLin_20_s1_c23_pass e hel

def tableRppWLin_20_s2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c0_pass :
    ∀ e ∈ tableRppWLin_20_s2_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1275), (20, 2, 1, 879)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c1_pass :
    ∀ e ∈ tableRppWLin_20_s2_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1413), (20, 3, 1, 1413), (20, 3, 2, 1019)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c2_pass :
    ∀ e ∈ tableRppWLin_20_s2_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1492), (20, 4, 1, 1492), (20, 4, 2, 1492), (20, 4, 3, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c3_pass :
    ∀ e ∈ tableRppWLin_20_s2_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1524), (20, 5, 1, 1524), (20, 5, 2, 1524), (20, 5, 3, 1524), (20, 5, 4, 1236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c4_pass :
    ∀ e ∈ tableRppWLin_20_s2_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1519), (20, 6, 1, 1519), (20, 6, 2, 1519), (20, 6, 3, 1519), (20, 6, 4, 1519),
   (20, 6, 5, 1268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c5_pass :
    ∀ e ∈ tableRppWLin_20_s2_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1484), (20, 7, 1, 1484), (20, 7, 2, 1484), (20, 7, 3, 1484), (20, 7, 4, 1484),
   (20, 7, 5, 1484), (20, 7, 6, 1263)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c6_pass :
    ∀ e ∈ tableRppWLin_20_s2_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1426), (20, 8, 1, 1426), (20, 8, 2, 1426), (20, 8, 3, 1426), (20, 8, 4, 1426),
   (20, 8, 5, 1426), (20, 8, 6, 1426), (20, 8, 7, 1228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c7_pass :
    ∀ e ∈ tableRppWLin_20_s2_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1348), (20, 9, 1, 1348), (20, 9, 2, 1348), (20, 9, 3, 1348), (20, 9, 4, 1348),
   (20, 9, 5, 1348), (20, 9, 6, 1348), (20, 9, 7, 1348), (20, 9, 8, 1170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c8_pass :
    ∀ e ∈ tableRppWLin_20_s2_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1254), (20, 10, 1, 1254), (20, 10, 2, 1254), (20, 10, 3, 1254), (20, 10, 4, 1254),
   (20, 10, 5, 1254), (20, 10, 6, 1254), (20, 10, 7, 1254), (20, 10, 8, 1254), (20, 10, 9, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c9_pass :
    ∀ e ∈ tableRppWLin_20_s2_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1148), (20, 11, 1, 1148), (20, 11, 2, 1148), (20, 11, 3, 1148), (20, 11, 4, 1148),
   (20, 11, 5, 1148), (20, 11, 6, 1148), (20, 11, 7, 1148), (20, 11, 8, 1148), (20, 11, 9, 1148),
   (20, 11, 10, 998)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c10_pass :
    ∀ e ∈ tableRppWLin_20_s2_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1031), (20, 12, 1, 1031), (20, 12, 2, 1031), (20, 12, 3, 1031), (20, 12, 4, 1031),
   (20, 12, 5, 1031), (20, 12, 6, 1031), (20, 12, 7, 1031), (20, 12, 8, 1031), (20, 12, 9, 1031),
   (20, 12, 10, 1031), (20, 12, 11, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c11_pass :
    ∀ e ∈ tableRppWLin_20_s2_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 906), (20, 13, 1, 906), (20, 13, 2, 906), (20, 13, 3, 906), (20, 13, 4, 906),
   (20, 13, 5, 906), (20, 13, 6, 906), (20, 13, 7, 906), (20, 13, 8, 906), (20, 13, 9, 906),
   (20, 13, 10, 906), (20, 13, 11, 906)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c12_pass :
    ∀ e ∈ tableRppWLin_20_s2_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 775)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c13_pass :
    ∀ e ∈ tableRppWLin_20_s2_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 774), (20, 14, 1, 774), (20, 14, 2, 774), (20, 14, 3, 774), (20, 14, 4, 774),
   (20, 14, 5, 774), (20, 14, 6, 774), (20, 14, 7, 774), (20, 14, 8, 774), (20, 14, 9, 774),
   (20, 14, 10, 774), (20, 14, 11, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c14_pass :
    ∀ e ∈ tableRppWLin_20_s2_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 774), (20, 14, 13, 650)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c15_pass :
    ∀ e ∈ tableRppWLin_20_s2_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 639), (20, 15, 1, 639), (20, 15, 2, 639), (20, 15, 3, 639), (20, 15, 4, 639),
   (20, 15, 5, 639), (20, 15, 6, 639), (20, 15, 7, 639), (20, 15, 8, 639), (20, 15, 9, 639),
   (20, 15, 10, 639), (20, 15, 11, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c16_pass :
    ∀ e ∈ tableRppWLin_20_s2_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 639), (20, 15, 13, 639), (20, 15, 14, 518)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c17_pass :
    ∀ e ∈ tableRppWLin_20_s2_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 503), (20, 16, 1, 503), (20, 16, 2, 503), (20, 16, 3, 503), (20, 16, 4, 503),
   (20, 16, 5, 503), (20, 16, 6, 503), (20, 16, 7, 503), (20, 16, 8, 503), (20, 16, 9, 503),
   (20, 16, 10, 503), (20, 16, 11, 503)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c18_pass :
    ∀ e ∈ tableRppWLin_20_s2_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c18 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 503), (20, 16, 13, 503), (20, 16, 14, 503), (20, 16, 15, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c19_pass :
    ∀ e ∈ tableRppWLin_20_s2_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c19 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 368), (20, 17, 1, 368), (20, 17, 2, 368), (20, 17, 3, 368), (20, 17, 4, 368),
   (20, 17, 5, 368), (20, 17, 6, 368), (20, 17, 7, 368), (20, 17, 8, 368), (20, 17, 9, 368),
   (20, 17, 10, 368), (20, 17, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c20_pass :
    ∀ e ∈ tableRppWLin_20_s2_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c20 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 368), (20, 17, 13, 368), (20, 17, 14, 368), (20, 17, 15, 327), (20, 17, 16, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c21_pass :
    ∀ e ∈ tableRppWLin_20_s2_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c21 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c22_pass :
    ∀ e ∈ tableRppWLin_20_s2_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c22 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_20_s2_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 154),
   (20, 18, 17, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s2_c23_pass :
    ∀ e ∈ tableRppWLin_20_s2_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s2_c23 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [23/20, 5/4]`, `M = 256`. -/
def tableRppWLin_20_s2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s2_c0, tableRppWLin_20_s2_c1, tableRppWLin_20_s2_c2, tableRppWLin_20_s2_c3, tableRppWLin_20_s2_c4, tableRppWLin_20_s2_c5, tableRppWLin_20_s2_c6, tableRppWLin_20_s2_c7, tableRppWLin_20_s2_c8, tableRppWLin_20_s2_c9, tableRppWLin_20_s2_c10, tableRppWLin_20_s2_c11, tableRppWLin_20_s2_c12, tableRppWLin_20_s2_c13, tableRppWLin_20_s2_c14, tableRppWLin_20_s2_c15, tableRppWLin_20_s2_c16, tableRppWLin_20_s2_c17, tableRppWLin_20_s2_c18, tableRppWLin_20_s2_c19, tableRppWLin_20_s2_c20, tableRppWLin_20_s2_c21, tableRppWLin_20_s2_c22, tableRppWLin_20_s2_c23].flatten

theorem tableRppWLin_20_s2_pass :
    ∀ e ∈ tableRppWLin_20_s2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_20_s2, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s2_c0_pass e hel
  · exact tableRppWLin_20_s2_c1_pass e hel
  · exact tableRppWLin_20_s2_c2_pass e hel
  · exact tableRppWLin_20_s2_c3_pass e hel
  · exact tableRppWLin_20_s2_c4_pass e hel
  · exact tableRppWLin_20_s2_c5_pass e hel
  · exact tableRppWLin_20_s2_c6_pass e hel
  · exact tableRppWLin_20_s2_c7_pass e hel
  · exact tableRppWLin_20_s2_c8_pass e hel
  · exact tableRppWLin_20_s2_c9_pass e hel
  · exact tableRppWLin_20_s2_c10_pass e hel
  · exact tableRppWLin_20_s2_c11_pass e hel
  · exact tableRppWLin_20_s2_c12_pass e hel
  · exact tableRppWLin_20_s2_c13_pass e hel
  · exact tableRppWLin_20_s2_c14_pass e hel
  · exact tableRppWLin_20_s2_c15_pass e hel
  · exact tableRppWLin_20_s2_c16_pass e hel
  · exact tableRppWLin_20_s2_c17_pass e hel
  · exact tableRppWLin_20_s2_c18_pass e hel
  · exact tableRppWLin_20_s2_c19_pass e hel
  · exact tableRppWLin_20_s2_c20_pass e hel
  · exact tableRppWLin_20_s2_c21_pass e hel
  · exact tableRppWLin_20_s2_c22_pass e hel
  · exact tableRppWLin_20_s2_c23_pass e hel

def tableRppWLin_20_s3_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c0_pass :
    ∀ e ∈ tableRppWLin_20_s3_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1274), (20, 2, 1, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c1_pass :
    ∀ e ∈ tableRppWLin_20_s3_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1413), (20, 3, 1, 1413), (20, 3, 2, 1018)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c2_pass :
    ∀ e ∈ tableRppWLin_20_s3_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1492), (20, 4, 1, 1492), (20, 4, 2, 1492), (20, 4, 3, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c3_pass :
    ∀ e ∈ tableRppWLin_20_s3_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1523), (20, 5, 1, 1523), (20, 5, 2, 1523), (20, 5, 3, 1523), (20, 5, 4, 1236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c4_pass :
    ∀ e ∈ tableRppWLin_20_s3_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1518), (20, 6, 1, 1518), (20, 6, 2, 1518), (20, 6, 3, 1518), (20, 6, 4, 1518),
   (20, 6, 5, 1267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c5_pass :
    ∀ e ∈ tableRppWLin_20_s3_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1484), (20, 7, 1, 1484), (20, 7, 2, 1484), (20, 7, 3, 1484), (20, 7, 4, 1484),
   (20, 7, 5, 1484), (20, 7, 6, 1262)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c6_pass :
    ∀ e ∈ tableRppWLin_20_s3_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1425), (20, 8, 1, 1425), (20, 8, 2, 1425), (20, 8, 3, 1425), (20, 8, 4, 1425),
   (20, 8, 5, 1425), (20, 8, 6, 1425), (20, 8, 7, 1228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c7_pass :
    ∀ e ∈ tableRppWLin_20_s3_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1348), (20, 9, 1, 1348), (20, 9, 2, 1348), (20, 9, 3, 1348), (20, 9, 4, 1348),
   (20, 9, 5, 1348), (20, 9, 6, 1348), (20, 9, 7, 1348), (20, 9, 8, 1169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c8_pass :
    ∀ e ∈ tableRppWLin_20_s3_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1254), (20, 10, 1, 1254), (20, 10, 2, 1254), (20, 10, 3, 1254), (20, 10, 4, 1254),
   (20, 10, 5, 1254), (20, 10, 6, 1254), (20, 10, 7, 1254), (20, 10, 8, 1254), (20, 10, 9, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c9_pass :
    ∀ e ∈ tableRppWLin_20_s3_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1147), (20, 11, 1, 1147), (20, 11, 2, 1147), (20, 11, 3, 1147), (20, 11, 4, 1147),
   (20, 11, 5, 1147), (20, 11, 6, 1147), (20, 11, 7, 1147), (20, 11, 8, 1147), (20, 11, 9, 1147),
   (20, 11, 10, 998)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c10_pass :
    ∀ e ∈ tableRppWLin_20_s3_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1030), (20, 12, 1, 1030), (20, 12, 2, 1030), (20, 12, 3, 1030), (20, 12, 4, 1030),
   (20, 12, 5, 1030), (20, 12, 6, 1030), (20, 12, 7, 1030), (20, 12, 8, 1030), (20, 12, 9, 1030),
   (20, 12, 10, 1030), (20, 12, 11, 891)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c11_pass :
    ∀ e ∈ tableRppWLin_20_s3_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 905), (20, 13, 1, 905), (20, 13, 2, 905), (20, 13, 3, 905), (20, 13, 4, 905),
   (20, 13, 5, 905), (20, 13, 6, 905), (20, 13, 7, 905), (20, 13, 8, 905), (20, 13, 9, 905),
   (20, 13, 10, 905), (20, 13, 11, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c12_pass :
    ∀ e ∈ tableRppWLin_20_s3_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c13_pass :
    ∀ e ∈ tableRppWLin_20_s3_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 774), (20, 14, 1, 774), (20, 14, 2, 774), (20, 14, 3, 774), (20, 14, 4, 774),
   (20, 14, 5, 774), (20, 14, 6, 774), (20, 14, 7, 774), (20, 14, 8, 774), (20, 14, 9, 774),
   (20, 14, 10, 774), (20, 14, 11, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c14_pass :
    ∀ e ∈ tableRppWLin_20_s3_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 774), (20, 14, 13, 649)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c15_pass :
    ∀ e ∈ tableRppWLin_20_s3_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 639), (20, 15, 1, 639), (20, 15, 2, 639), (20, 15, 3, 639), (20, 15, 4, 639),
   (20, 15, 5, 639), (20, 15, 6, 639), (20, 15, 7, 639), (20, 15, 8, 639), (20, 15, 9, 639),
   (20, 15, 10, 639), (20, 15, 11, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c16_pass :
    ∀ e ∈ tableRppWLin_20_s3_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 639), (20, 15, 13, 639), (20, 15, 14, 518)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c17_pass :
    ∀ e ∈ tableRppWLin_20_s3_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 502), (20, 16, 1, 502), (20, 16, 2, 502), (20, 16, 3, 502), (20, 16, 4, 502),
   (20, 16, 5, 502), (20, 16, 6, 502), (20, 16, 7, 502), (20, 16, 8, 502), (20, 16, 9, 502),
   (20, 16, 10, 502), (20, 16, 11, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c18_pass :
    ∀ e ∈ tableRppWLin_20_s3_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c18 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 502), (20, 16, 13, 502), (20, 16, 14, 502), (20, 16, 15, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c19_pass :
    ∀ e ∈ tableRppWLin_20_s3_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c19 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 368), (20, 17, 1, 368), (20, 17, 2, 368), (20, 17, 3, 368), (20, 17, 4, 368),
   (20, 17, 5, 368), (20, 17, 6, 368), (20, 17, 7, 368), (20, 17, 8, 368), (20, 17, 9, 368),
   (20, 17, 10, 368), (20, 17, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c20_pass :
    ∀ e ∈ tableRppWLin_20_s3_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c20 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 368), (20, 17, 13, 368), (20, 17, 14, 368), (20, 17, 15, 327), (20, 17, 16, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c21_pass :
    ∀ e ∈ tableRppWLin_20_s3_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c21 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c22_pass :
    ∀ e ∈ tableRppWLin_20_s3_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c22 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s3_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 153),
   (20, 18, 17, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s3_c23_pass :
    ∀ e ∈ tableRppWLin_20_s3_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s3_c23 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [5/4, 27/20]`, `M = 256`. -/
def tableRppWLin_20_s3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s3_c0, tableRppWLin_20_s3_c1, tableRppWLin_20_s3_c2, tableRppWLin_20_s3_c3, tableRppWLin_20_s3_c4, tableRppWLin_20_s3_c5, tableRppWLin_20_s3_c6, tableRppWLin_20_s3_c7, tableRppWLin_20_s3_c8, tableRppWLin_20_s3_c9, tableRppWLin_20_s3_c10, tableRppWLin_20_s3_c11, tableRppWLin_20_s3_c12, tableRppWLin_20_s3_c13, tableRppWLin_20_s3_c14, tableRppWLin_20_s3_c15, tableRppWLin_20_s3_c16, tableRppWLin_20_s3_c17, tableRppWLin_20_s3_c18, tableRppWLin_20_s3_c19, tableRppWLin_20_s3_c20, tableRppWLin_20_s3_c21, tableRppWLin_20_s3_c22, tableRppWLin_20_s3_c23].flatten

theorem tableRppWLin_20_s3_pass :
    ∀ e ∈ tableRppWLin_20_s3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s3, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s3_c0_pass e hel
  · exact tableRppWLin_20_s3_c1_pass e hel
  · exact tableRppWLin_20_s3_c2_pass e hel
  · exact tableRppWLin_20_s3_c3_pass e hel
  · exact tableRppWLin_20_s3_c4_pass e hel
  · exact tableRppWLin_20_s3_c5_pass e hel
  · exact tableRppWLin_20_s3_c6_pass e hel
  · exact tableRppWLin_20_s3_c7_pass e hel
  · exact tableRppWLin_20_s3_c8_pass e hel
  · exact tableRppWLin_20_s3_c9_pass e hel
  · exact tableRppWLin_20_s3_c10_pass e hel
  · exact tableRppWLin_20_s3_c11_pass e hel
  · exact tableRppWLin_20_s3_c12_pass e hel
  · exact tableRppWLin_20_s3_c13_pass e hel
  · exact tableRppWLin_20_s3_c14_pass e hel
  · exact tableRppWLin_20_s3_c15_pass e hel
  · exact tableRppWLin_20_s3_c16_pass e hel
  · exact tableRppWLin_20_s3_c17_pass e hel
  · exact tableRppWLin_20_s3_c18_pass e hel
  · exact tableRppWLin_20_s3_c19_pass e hel
  · exact tableRppWLin_20_s3_c20_pass e hel
  · exact tableRppWLin_20_s3_c21_pass e hel
  · exact tableRppWLin_20_s3_c22_pass e hel
  · exact tableRppWLin_20_s3_c23_pass e hel

def tableRppWLin_20_s4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c0_pass :
    ∀ e ∈ tableRppWLin_20_s4_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1274), (20, 2, 1, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c1_pass :
    ∀ e ∈ tableRppWLin_20_s4_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1413), (20, 3, 1, 1413), (20, 3, 2, 1018)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c2_pass :
    ∀ e ∈ tableRppWLin_20_s4_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1491), (20, 4, 1, 1491), (20, 4, 2, 1491), (20, 4, 3, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c3_pass :
    ∀ e ∈ tableRppWLin_20_s4_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1523), (20, 5, 1, 1523), (20, 5, 2, 1523), (20, 5, 3, 1523), (20, 5, 4, 1235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c4_pass :
    ∀ e ∈ tableRppWLin_20_s4_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1518), (20, 6, 1, 1518), (20, 6, 2, 1518), (20, 6, 3, 1518), (20, 6, 4, 1518),
   (20, 6, 5, 1267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c5_pass :
    ∀ e ∈ tableRppWLin_20_s4_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1483), (20, 7, 1, 1483), (20, 7, 2, 1483), (20, 7, 3, 1483), (20, 7, 4, 1483),
   (20, 7, 5, 1483), (20, 7, 6, 1262)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c6_pass :
    ∀ e ∈ tableRppWLin_20_s4_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1425), (20, 8, 1, 1425), (20, 8, 2, 1425), (20, 8, 3, 1425), (20, 8, 4, 1425),
   (20, 8, 5, 1425), (20, 8, 6, 1425), (20, 8, 7, 1227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c7_pass :
    ∀ e ∈ tableRppWLin_20_s4_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1347), (20, 9, 1, 1347), (20, 9, 2, 1347), (20, 9, 3, 1347), (20, 9, 4, 1347),
   (20, 9, 5, 1347), (20, 9, 6, 1347), (20, 9, 7, 1347), (20, 9, 8, 1169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c8_pass :
    ∀ e ∈ tableRppWLin_20_s4_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1254), (20, 10, 1, 1254), (20, 10, 2, 1254), (20, 10, 3, 1254), (20, 10, 4, 1254),
   (20, 10, 5, 1254), (20, 10, 6, 1254), (20, 10, 7, 1254), (20, 10, 8, 1254), (20, 10, 9, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c9_pass :
    ∀ e ∈ tableRppWLin_20_s4_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1147), (20, 11, 1, 1147), (20, 11, 2, 1147), (20, 11, 3, 1147), (20, 11, 4, 1147),
   (20, 11, 5, 1147), (20, 11, 6, 1147), (20, 11, 7, 1147), (20, 11, 8, 1147), (20, 11, 9, 1147),
   (20, 11, 10, 998)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c10_pass :
    ∀ e ∈ tableRppWLin_20_s4_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1030), (20, 12, 1, 1030), (20, 12, 2, 1030), (20, 12, 3, 1030), (20, 12, 4, 1030),
   (20, 12, 5, 1030), (20, 12, 6, 1030), (20, 12, 7, 1030), (20, 12, 8, 1030), (20, 12, 9, 1030),
   (20, 12, 10, 1030), (20, 12, 11, 891)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c11_pass :
    ∀ e ∈ tableRppWLin_20_s4_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 905), (20, 13, 1, 905), (20, 13, 2, 905), (20, 13, 3, 905), (20, 13, 4, 905),
   (20, 13, 5, 905), (20, 13, 6, 905), (20, 13, 7, 905), (20, 13, 8, 905), (20, 13, 9, 905),
   (20, 13, 10, 905), (20, 13, 11, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c12_pass :
    ∀ e ∈ tableRppWLin_20_s4_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c13_pass :
    ∀ e ∈ tableRppWLin_20_s4_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 774), (20, 14, 1, 774), (20, 14, 2, 774), (20, 14, 3, 774), (20, 14, 4, 774),
   (20, 14, 5, 774), (20, 14, 6, 774), (20, 14, 7, 774), (20, 14, 8, 774), (20, 14, 9, 774),
   (20, 14, 10, 774), (20, 14, 11, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c14_pass :
    ∀ e ∈ tableRppWLin_20_s4_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 774), (20, 14, 13, 649)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c15_pass :
    ∀ e ∈ tableRppWLin_20_s4_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 638), (20, 15, 1, 638), (20, 15, 2, 638), (20, 15, 3, 638), (20, 15, 4, 638),
   (20, 15, 5, 638), (20, 15, 6, 638), (20, 15, 7, 638), (20, 15, 8, 638), (20, 15, 9, 638),
   (20, 15, 10, 638), (20, 15, 11, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c16_pass :
    ∀ e ∈ tableRppWLin_20_s4_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 638), (20, 15, 13, 638), (20, 15, 14, 518)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c17_pass :
    ∀ e ∈ tableRppWLin_20_s4_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 502), (20, 16, 1, 502), (20, 16, 2, 502), (20, 16, 3, 502), (20, 16, 4, 502),
   (20, 16, 5, 502), (20, 16, 6, 502), (20, 16, 7, 502), (20, 16, 8, 502), (20, 16, 9, 502),
   (20, 16, 10, 502), (20, 16, 11, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c18_pass :
    ∀ e ∈ tableRppWLin_20_s4_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c18 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 502), (20, 16, 13, 502), (20, 16, 14, 502), (20, 16, 15, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c19_pass :
    ∀ e ∈ tableRppWLin_20_s4_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c19 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 367), (20, 17, 1, 367), (20, 17, 2, 367), (20, 17, 3, 367), (20, 17, 4, 367),
   (20, 17, 5, 367), (20, 17, 6, 367), (20, 17, 7, 367), (20, 17, 8, 367), (20, 17, 9, 367),
   (20, 17, 10, 367), (20, 17, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c20_pass :
    ∀ e ∈ tableRppWLin_20_s4_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c20 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 367), (20, 17, 13, 367), (20, 17, 14, 367), (20, 17, 15, 326), (20, 17, 16, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c21_pass :
    ∀ e ∈ tableRppWLin_20_s4_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c21 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c22_pass :
    ∀ e ∈ tableRppWLin_20_s4_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c22 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s4_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 153),
   (20, 18, 17, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s4_c23_pass :
    ∀ e ∈ tableRppWLin_20_s4_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s4_c23 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [27/20, 7/5]`, `M = 256`. -/
def tableRppWLin_20_s4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s4_c0, tableRppWLin_20_s4_c1, tableRppWLin_20_s4_c2, tableRppWLin_20_s4_c3, tableRppWLin_20_s4_c4, tableRppWLin_20_s4_c5, tableRppWLin_20_s4_c6, tableRppWLin_20_s4_c7, tableRppWLin_20_s4_c8, tableRppWLin_20_s4_c9, tableRppWLin_20_s4_c10, tableRppWLin_20_s4_c11, tableRppWLin_20_s4_c12, tableRppWLin_20_s4_c13, tableRppWLin_20_s4_c14, tableRppWLin_20_s4_c15, tableRppWLin_20_s4_c16, tableRppWLin_20_s4_c17, tableRppWLin_20_s4_c18, tableRppWLin_20_s4_c19, tableRppWLin_20_s4_c20, tableRppWLin_20_s4_c21, tableRppWLin_20_s4_c22, tableRppWLin_20_s4_c23].flatten

theorem tableRppWLin_20_s4_pass :
    ∀ e ∈ tableRppWLin_20_s4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_20_s4, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s4_c0_pass e hel
  · exact tableRppWLin_20_s4_c1_pass e hel
  · exact tableRppWLin_20_s4_c2_pass e hel
  · exact tableRppWLin_20_s4_c3_pass e hel
  · exact tableRppWLin_20_s4_c4_pass e hel
  · exact tableRppWLin_20_s4_c5_pass e hel
  · exact tableRppWLin_20_s4_c6_pass e hel
  · exact tableRppWLin_20_s4_c7_pass e hel
  · exact tableRppWLin_20_s4_c8_pass e hel
  · exact tableRppWLin_20_s4_c9_pass e hel
  · exact tableRppWLin_20_s4_c10_pass e hel
  · exact tableRppWLin_20_s4_c11_pass e hel
  · exact tableRppWLin_20_s4_c12_pass e hel
  · exact tableRppWLin_20_s4_c13_pass e hel
  · exact tableRppWLin_20_s4_c14_pass e hel
  · exact tableRppWLin_20_s4_c15_pass e hel
  · exact tableRppWLin_20_s4_c16_pass e hel
  · exact tableRppWLin_20_s4_c17_pass e hel
  · exact tableRppWLin_20_s4_c18_pass e hel
  · exact tableRppWLin_20_s4_c19_pass e hel
  · exact tableRppWLin_20_s4_c20_pass e hel
  · exact tableRppWLin_20_s4_c21_pass e hel
  · exact tableRppWLin_20_s4_c22_pass e hel
  · exact tableRppWLin_20_s4_c23_pass e hel

def tableRppWLin_20_s5_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c0_pass :
    ∀ e ∈ tableRppWLin_20_s5_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1274), (20, 2, 1, 908)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c1_pass :
    ∀ e ∈ tableRppWLin_20_s5_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1413), (20, 3, 1, 1413), (20, 3, 2, 1018)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c2_pass :
    ∀ e ∈ tableRppWLin_20_s5_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1491), (20, 4, 1, 1491), (20, 4, 2, 1491), (20, 4, 3, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c3_pass :
    ∀ e ∈ tableRppWLin_20_s5_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1523), (20, 5, 1, 1523), (20, 5, 2, 1523), (20, 5, 3, 1523), (20, 5, 4, 1235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c4_pass :
    ∀ e ∈ tableRppWLin_20_s5_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1518), (20, 6, 1, 1518), (20, 6, 2, 1518), (20, 6, 3, 1518), (20, 6, 4, 1518),
   (20, 6, 5, 1267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c5_pass :
    ∀ e ∈ tableRppWLin_20_s5_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1483), (20, 7, 1, 1483), (20, 7, 2, 1483), (20, 7, 3, 1483), (20, 7, 4, 1483),
   (20, 7, 5, 1483), (20, 7, 6, 1262)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c6_pass :
    ∀ e ∈ tableRppWLin_20_s5_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1425), (20, 8, 1, 1425), (20, 8, 2, 1425), (20, 8, 3, 1425), (20, 8, 4, 1425),
   (20, 8, 5, 1425), (20, 8, 6, 1425), (20, 8, 7, 1227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c7_pass :
    ∀ e ∈ tableRppWLin_20_s5_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1347), (20, 9, 1, 1347), (20, 9, 2, 1347), (20, 9, 3, 1347), (20, 9, 4, 1347),
   (20, 9, 5, 1347), (20, 9, 6, 1347), (20, 9, 7, 1347), (20, 9, 8, 1169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c8_pass :
    ∀ e ∈ tableRppWLin_20_s5_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1253), (20, 10, 1, 1253), (20, 10, 2, 1253), (20, 10, 3, 1253), (20, 10, 4, 1253),
   (20, 10, 5, 1253), (20, 10, 6, 1253), (20, 10, 7, 1253), (20, 10, 8, 1253), (20, 10, 9, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c9_pass :
    ∀ e ∈ tableRppWLin_20_s5_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1147), (20, 11, 1, 1147), (20, 11, 2, 1147), (20, 11, 3, 1147), (20, 11, 4, 1147),
   (20, 11, 5, 1147), (20, 11, 6, 1147), (20, 11, 7, 1147), (20, 11, 8, 1147), (20, 11, 9, 1147),
   (20, 11, 10, 997)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c10_pass :
    ∀ e ∈ tableRppWLin_20_s5_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1030), (20, 12, 1, 1030), (20, 12, 2, 1030), (20, 12, 3, 1030), (20, 12, 4, 1030),
   (20, 12, 5, 1030), (20, 12, 6, 1030), (20, 12, 7, 1030), (20, 12, 8, 1030), (20, 12, 9, 1030),
   (20, 12, 10, 1030), (20, 12, 11, 891)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c11_pass :
    ∀ e ∈ tableRppWLin_20_s5_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 905), (20, 13, 1, 905), (20, 13, 2, 905), (20, 13, 3, 905), (20, 13, 4, 905),
   (20, 13, 5, 905), (20, 13, 6, 905), (20, 13, 7, 905), (20, 13, 8, 905), (20, 13, 9, 905),
   (20, 13, 10, 905), (20, 13, 11, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c12_pass :
    ∀ e ∈ tableRppWLin_20_s5_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c13_pass :
    ∀ e ∈ tableRppWLin_20_s5_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 773), (20, 14, 1, 773), (20, 14, 2, 773), (20, 14, 3, 773), (20, 14, 4, 773),
   (20, 14, 5, 773), (20, 14, 6, 773), (20, 14, 7, 773), (20, 14, 8, 773), (20, 14, 9, 773),
   (20, 14, 10, 773), (20, 14, 11, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c14_pass :
    ∀ e ∈ tableRppWLin_20_s5_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 773), (20, 14, 13, 649)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c15_pass :
    ∀ e ∈ tableRppWLin_20_s5_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 638), (20, 15, 1, 638), (20, 15, 2, 638), (20, 15, 3, 638), (20, 15, 4, 638),
   (20, 15, 5, 638), (20, 15, 6, 638), (20, 15, 7, 638), (20, 15, 8, 638), (20, 15, 9, 638),
   (20, 15, 10, 638), (20, 15, 11, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c16_pass :
    ∀ e ∈ tableRppWLin_20_s5_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 638), (20, 15, 13, 638), (20, 15, 14, 517)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c17_pass :
    ∀ e ∈ tableRppWLin_20_s5_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 501), (20, 16, 1, 501), (20, 16, 2, 501), (20, 16, 3, 501), (20, 16, 4, 501),
   (20, 16, 5, 501), (20, 16, 6, 501), (20, 16, 7, 501), (20, 16, 8, 501), (20, 16, 9, 501),
   (20, 16, 10, 501), (20, 16, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c18_pass :
    ∀ e ∈ tableRppWLin_20_s5_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 501), (20, 16, 13, 501), (20, 16, 14, 501), (20, 16, 15, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c19_pass :
    ∀ e ∈ tableRppWLin_20_s5_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 367), (20, 17, 1, 367), (20, 17, 2, 367), (20, 17, 3, 367), (20, 17, 4, 367),
   (20, 17, 5, 367), (20, 17, 6, 367), (20, 17, 7, 367), (20, 17, 8, 367), (20, 17, 9, 367),
   (20, 17, 10, 367), (20, 17, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c20_pass :
    ∀ e ∈ tableRppWLin_20_s5_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 367), (20, 17, 13, 367), (20, 17, 14, 367), (20, 17, 15, 326), (20, 17, 16, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c21_pass :
    ∀ e ∈ tableRppWLin_20_s5_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c22_pass :
    ∀ e ∈ tableRppWLin_20_s5_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c22 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s5_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 153),
   (20, 18, 17, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s5_c23_pass :
    ∀ e ∈ tableRppWLin_20_s5_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s5_c23 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [7/5, 29/20]`, `M = 256`. -/
def tableRppWLin_20_s5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s5_c0, tableRppWLin_20_s5_c1, tableRppWLin_20_s5_c2, tableRppWLin_20_s5_c3, tableRppWLin_20_s5_c4, tableRppWLin_20_s5_c5, tableRppWLin_20_s5_c6, tableRppWLin_20_s5_c7, tableRppWLin_20_s5_c8, tableRppWLin_20_s5_c9, tableRppWLin_20_s5_c10, tableRppWLin_20_s5_c11, tableRppWLin_20_s5_c12, tableRppWLin_20_s5_c13, tableRppWLin_20_s5_c14, tableRppWLin_20_s5_c15, tableRppWLin_20_s5_c16, tableRppWLin_20_s5_c17, tableRppWLin_20_s5_c18, tableRppWLin_20_s5_c19, tableRppWLin_20_s5_c20, tableRppWLin_20_s5_c21, tableRppWLin_20_s5_c22, tableRppWLin_20_s5_c23].flatten

theorem tableRppWLin_20_s5_pass :
    ∀ e ∈ tableRppWLin_20_s5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s5, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s5_c0_pass e hel
  · exact tableRppWLin_20_s5_c1_pass e hel
  · exact tableRppWLin_20_s5_c2_pass e hel
  · exact tableRppWLin_20_s5_c3_pass e hel
  · exact tableRppWLin_20_s5_c4_pass e hel
  · exact tableRppWLin_20_s5_c5_pass e hel
  · exact tableRppWLin_20_s5_c6_pass e hel
  · exact tableRppWLin_20_s5_c7_pass e hel
  · exact tableRppWLin_20_s5_c8_pass e hel
  · exact tableRppWLin_20_s5_c9_pass e hel
  · exact tableRppWLin_20_s5_c10_pass e hel
  · exact tableRppWLin_20_s5_c11_pass e hel
  · exact tableRppWLin_20_s5_c12_pass e hel
  · exact tableRppWLin_20_s5_c13_pass e hel
  · exact tableRppWLin_20_s5_c14_pass e hel
  · exact tableRppWLin_20_s5_c15_pass e hel
  · exact tableRppWLin_20_s5_c16_pass e hel
  · exact tableRppWLin_20_s5_c17_pass e hel
  · exact tableRppWLin_20_s5_c18_pass e hel
  · exact tableRppWLin_20_s5_c19_pass e hel
  · exact tableRppWLin_20_s5_c20_pass e hel
  · exact tableRppWLin_20_s5_c21_pass e hel
  · exact tableRppWLin_20_s5_c22_pass e hel
  · exact tableRppWLin_20_s5_c23_pass e hel

def tableRppWLin_20_s6_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c0_pass :
    ∀ e ∈ tableRppWLin_20_s6_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1275), (20, 2, 1, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c1_pass :
    ∀ e ∈ tableRppWLin_20_s6_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1413), (20, 3, 1, 1413), (20, 3, 2, 1019)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c2_pass :
    ∀ e ∈ tableRppWLin_20_s6_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1491), (20, 4, 1, 1491), (20, 4, 2, 1491), (20, 4, 3, 1157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c3_pass :
    ∀ e ∈ tableRppWLin_20_s6_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1523), (20, 5, 1, 1523), (20, 5, 2, 1523), (20, 5, 3, 1523), (20, 5, 4, 1235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c4_pass :
    ∀ e ∈ tableRppWLin_20_s6_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1518), (20, 6, 1, 1518), (20, 6, 2, 1518), (20, 6, 3, 1518), (20, 6, 4, 1518),
   (20, 6, 5, 1267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c5_pass :
    ∀ e ∈ tableRppWLin_20_s6_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1483), (20, 7, 1, 1483), (20, 7, 2, 1483), (20, 7, 3, 1483), (20, 7, 4, 1483),
   (20, 7, 5, 1483), (20, 7, 6, 1262)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c6_pass :
    ∀ e ∈ tableRppWLin_20_s6_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1425), (20, 8, 1, 1425), (20, 8, 2, 1425), (20, 8, 3, 1425), (20, 8, 4, 1425),
   (20, 8, 5, 1425), (20, 8, 6, 1425), (20, 8, 7, 1227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c7_pass :
    ∀ e ∈ tableRppWLin_20_s6_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1347), (20, 9, 1, 1347), (20, 9, 2, 1347), (20, 9, 3, 1347), (20, 9, 4, 1347),
   (20, 9, 5, 1347), (20, 9, 6, 1347), (20, 9, 7, 1347), (20, 9, 8, 1169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c8_pass :
    ∀ e ∈ tableRppWLin_20_s6_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1253), (20, 10, 1, 1253), (20, 10, 2, 1253), (20, 10, 3, 1253), (20, 10, 4, 1253),
   (20, 10, 5, 1253), (20, 10, 6, 1253), (20, 10, 7, 1253), (20, 10, 8, 1253), (20, 10, 9, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c9_pass :
    ∀ e ∈ tableRppWLin_20_s6_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1147), (20, 11, 1, 1147), (20, 11, 2, 1147), (20, 11, 3, 1147), (20, 11, 4, 1147),
   (20, 11, 5, 1147), (20, 11, 6, 1147), (20, 11, 7, 1147), (20, 11, 8, 1147), (20, 11, 9, 1147),
   (20, 11, 10, 997)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c10_pass :
    ∀ e ∈ tableRppWLin_20_s6_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1030), (20, 12, 1, 1030), (20, 12, 2, 1030), (20, 12, 3, 1030), (20, 12, 4, 1030),
   (20, 12, 5, 1030), (20, 12, 6, 1030), (20, 12, 7, 1030), (20, 12, 8, 1030), (20, 12, 9, 1030),
   (20, 12, 10, 1030), (20, 12, 11, 891)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c11_pass :
    ∀ e ∈ tableRppWLin_20_s6_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 904), (20, 13, 1, 904), (20, 13, 2, 904), (20, 13, 3, 904), (20, 13, 4, 904),
   (20, 13, 5, 904), (20, 13, 6, 904), (20, 13, 7, 904), (20, 13, 8, 904), (20, 13, 9, 904),
   (20, 13, 10, 904), (20, 13, 11, 904)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c12_pass :
    ∀ e ∈ tableRppWLin_20_s6_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c13_pass :
    ∀ e ∈ tableRppWLin_20_s6_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 773), (20, 14, 1, 773), (20, 14, 2, 773), (20, 14, 3, 773), (20, 14, 4, 773),
   (20, 14, 5, 773), (20, 14, 6, 773), (20, 14, 7, 773), (20, 14, 8, 773), (20, 14, 9, 773),
   (20, 14, 10, 773), (20, 14, 11, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c14_pass :
    ∀ e ∈ tableRppWLin_20_s6_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 773), (20, 14, 13, 648)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c15_pass :
    ∀ e ∈ tableRppWLin_20_s6_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 638), (20, 15, 1, 638), (20, 15, 2, 638), (20, 15, 3, 638), (20, 15, 4, 638),
   (20, 15, 5, 638), (20, 15, 6, 638), (20, 15, 7, 638), (20, 15, 8, 638), (20, 15, 9, 638),
   (20, 15, 10, 638), (20, 15, 11, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c16_pass :
    ∀ e ∈ tableRppWLin_20_s6_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 638), (20, 15, 13, 638), (20, 15, 14, 517)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c17_pass :
    ∀ e ∈ tableRppWLin_20_s6_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 501), (20, 16, 1, 501), (20, 16, 2, 501), (20, 16, 3, 501), (20, 16, 4, 501),
   (20, 16, 5, 501), (20, 16, 6, 501), (20, 16, 7, 501), (20, 16, 8, 501), (20, 16, 9, 501),
   (20, 16, 10, 501), (20, 16, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c18_pass :
    ∀ e ∈ tableRppWLin_20_s6_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c18 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 501), (20, 16, 13, 501), (20, 16, 14, 501), (20, 16, 15, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c19_pass :
    ∀ e ∈ tableRppWLin_20_s6_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c19 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 366), (20, 17, 1, 366), (20, 17, 2, 366), (20, 17, 3, 366), (20, 17, 4, 366),
   (20, 17, 5, 366), (20, 17, 6, 366), (20, 17, 7, 366), (20, 17, 8, 366), (20, 17, 9, 366),
   (20, 17, 10, 366), (20, 17, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c20_pass :
    ∀ e ∈ tableRppWLin_20_s6_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c20 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 366), (20, 17, 13, 366), (20, 17, 14, 366), (20, 17, 15, 325), (20, 17, 16, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c21_pass :
    ∀ e ∈ tableRppWLin_20_s6_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c21 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c22_pass :
    ∀ e ∈ tableRppWLin_20_s6_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c22 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s6_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 152),
   (20, 18, 17, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s6_c23_pass :
    ∀ e ∈ tableRppWLin_20_s6_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s6_c23 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [29/20, 3/2]`, `M = 256`. -/
def tableRppWLin_20_s6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s6_c0, tableRppWLin_20_s6_c1, tableRppWLin_20_s6_c2, tableRppWLin_20_s6_c3, tableRppWLin_20_s6_c4, tableRppWLin_20_s6_c5, tableRppWLin_20_s6_c6, tableRppWLin_20_s6_c7, tableRppWLin_20_s6_c8, tableRppWLin_20_s6_c9, tableRppWLin_20_s6_c10, tableRppWLin_20_s6_c11, tableRppWLin_20_s6_c12, tableRppWLin_20_s6_c13, tableRppWLin_20_s6_c14, tableRppWLin_20_s6_c15, tableRppWLin_20_s6_c16, tableRppWLin_20_s6_c17, tableRppWLin_20_s6_c18, tableRppWLin_20_s6_c19, tableRppWLin_20_s6_c20, tableRppWLin_20_s6_c21, tableRppWLin_20_s6_c22, tableRppWLin_20_s6_c23].flatten

theorem tableRppWLin_20_s6_pass :
    ∀ e ∈ tableRppWLin_20_s6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_20_s6, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s6_c0_pass e hel
  · exact tableRppWLin_20_s6_c1_pass e hel
  · exact tableRppWLin_20_s6_c2_pass e hel
  · exact tableRppWLin_20_s6_c3_pass e hel
  · exact tableRppWLin_20_s6_c4_pass e hel
  · exact tableRppWLin_20_s6_c5_pass e hel
  · exact tableRppWLin_20_s6_c6_pass e hel
  · exact tableRppWLin_20_s6_c7_pass e hel
  · exact tableRppWLin_20_s6_c8_pass e hel
  · exact tableRppWLin_20_s6_c9_pass e hel
  · exact tableRppWLin_20_s6_c10_pass e hel
  · exact tableRppWLin_20_s6_c11_pass e hel
  · exact tableRppWLin_20_s6_c12_pass e hel
  · exact tableRppWLin_20_s6_c13_pass e hel
  · exact tableRppWLin_20_s6_c14_pass e hel
  · exact tableRppWLin_20_s6_c15_pass e hel
  · exact tableRppWLin_20_s6_c16_pass e hel
  · exact tableRppWLin_20_s6_c17_pass e hel
  · exact tableRppWLin_20_s6_c18_pass e hel
  · exact tableRppWLin_20_s6_c19_pass e hel
  · exact tableRppWLin_20_s6_c20_pass e hel
  · exact tableRppWLin_20_s6_c21_pass e hel
  · exact tableRppWLin_20_s6_c22_pass e hel
  · exact tableRppWLin_20_s6_c23_pass e hel

def tableRppWLin_20_s7_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c0_pass :
    ∀ e ∈ tableRppWLin_20_s7_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1279), (20, 2, 1, 915)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c1_pass :
    ∀ e ∈ tableRppWLin_20_s7_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1412), (20, 3, 1, 1412), (20, 3, 2, 1023)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c2_pass :
    ∀ e ∈ tableRppWLin_20_s7_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1491), (20, 4, 1, 1491), (20, 4, 2, 1491), (20, 4, 3, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c3_pass :
    ∀ e ∈ tableRppWLin_20_s7_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1523), (20, 5, 1, 1523), (20, 5, 2, 1523), (20, 5, 3, 1523), (20, 5, 4, 1235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c4_pass :
    ∀ e ∈ tableRppWLin_20_s7_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1517), (20, 6, 1, 1517), (20, 6, 2, 1517), (20, 6, 3, 1517), (20, 6, 4, 1517),
   (20, 6, 5, 1267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c5_pass :
    ∀ e ∈ tableRppWLin_20_s7_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1483), (20, 7, 1, 1483), (20, 7, 2, 1483), (20, 7, 3, 1483), (20, 7, 4, 1483),
   (20, 7, 5, 1483), (20, 7, 6, 1261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c6_pass :
    ∀ e ∈ tableRppWLin_20_s7_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1424), (20, 8, 1, 1424), (20, 8, 2, 1424), (20, 8, 3, 1424), (20, 8, 4, 1424),
   (20, 8, 5, 1424), (20, 8, 6, 1424), (20, 8, 7, 1227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c7_pass :
    ∀ e ∈ tableRppWLin_20_s7_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1347), (20, 9, 1, 1347), (20, 9, 2, 1347), (20, 9, 3, 1347), (20, 9, 4, 1347),
   (20, 9, 5, 1347), (20, 9, 6, 1347), (20, 9, 7, 1347), (20, 9, 8, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c8_pass :
    ∀ e ∈ tableRppWLin_20_s7_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1253), (20, 10, 1, 1253), (20, 10, 2, 1253), (20, 10, 3, 1253), (20, 10, 4, 1253),
   (20, 10, 5, 1253), (20, 10, 6, 1253), (20, 10, 7, 1253), (20, 10, 8, 1253), (20, 10, 9, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c9_pass :
    ∀ e ∈ tableRppWLin_20_s7_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1146), (20, 11, 1, 1146), (20, 11, 2, 1146), (20, 11, 3, 1146), (20, 11, 4, 1146),
   (20, 11, 5, 1146), (20, 11, 6, 1146), (20, 11, 7, 1146), (20, 11, 8, 1146), (20, 11, 9, 1146),
   (20, 11, 10, 997)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c10_pass :
    ∀ e ∈ tableRppWLin_20_s7_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1029), (20, 12, 1, 1029), (20, 12, 2, 1029), (20, 12, 3, 1029), (20, 12, 4, 1029),
   (20, 12, 5, 1029), (20, 12, 6, 1029), (20, 12, 7, 1029), (20, 12, 8, 1029), (20, 12, 9, 1029),
   (20, 12, 10, 1029), (20, 12, 11, 890)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c11_pass :
    ∀ e ∈ tableRppWLin_20_s7_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 904), (20, 13, 1, 904), (20, 13, 2, 904), (20, 13, 3, 904), (20, 13, 4, 904),
   (20, 13, 5, 904), (20, 13, 6, 904), (20, 13, 7, 904), (20, 13, 8, 904), (20, 13, 9, 904),
   (20, 13, 10, 904), (20, 13, 11, 904)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c12_pass :
    ∀ e ∈ tableRppWLin_20_s7_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c13_pass :
    ∀ e ∈ tableRppWLin_20_s7_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 773), (20, 14, 1, 773), (20, 14, 2, 773), (20, 14, 3, 773), (20, 14, 4, 773),
   (20, 14, 5, 773), (20, 14, 6, 773), (20, 14, 7, 773), (20, 14, 8, 773), (20, 14, 9, 773),
   (20, 14, 10, 773), (20, 14, 11, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c14_pass :
    ∀ e ∈ tableRppWLin_20_s7_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 773), (20, 14, 13, 648)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c15_pass :
    ∀ e ∈ tableRppWLin_20_s7_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c15 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 637), (20, 15, 1, 637), (20, 15, 2, 637), (20, 15, 3, 637), (20, 15, 4, 637),
   (20, 15, 5, 637), (20, 15, 6, 637), (20, 15, 7, 637), (20, 15, 8, 637), (20, 15, 9, 637),
   (20, 15, 10, 637), (20, 15, 11, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c16_pass :
    ∀ e ∈ tableRppWLin_20_s7_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c16 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 637), (20, 15, 13, 637), (20, 15, 14, 517)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c17_pass :
    ∀ e ∈ tableRppWLin_20_s7_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c17 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 501), (20, 16, 1, 501), (20, 16, 2, 501), (20, 16, 3, 501), (20, 16, 4, 501),
   (20, 16, 5, 501), (20, 16, 6, 501), (20, 16, 7, 501), (20, 16, 8, 501), (20, 16, 9, 501),
   (20, 16, 10, 501), (20, 16, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c18_pass :
    ∀ e ∈ tableRppWLin_20_s7_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c18 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 501), (20, 16, 13, 501), (20, 16, 14, 501), (20, 16, 15, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c19_pass :
    ∀ e ∈ tableRppWLin_20_s7_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c19 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 366), (20, 17, 1, 366), (20, 17, 2, 366), (20, 17, 3, 366), (20, 17, 4, 366),
   (20, 17, 5, 366), (20, 17, 6, 366), (20, 17, 7, 366), (20, 17, 8, 366), (20, 17, 9, 366),
   (20, 17, 10, 366), (20, 17, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c20_pass :
    ∀ e ∈ tableRppWLin_20_s7_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c20 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 366), (20, 17, 13, 366), (20, 17, 14, 366), (20, 17, 15, 325), (20, 17, 16, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c21_pass :
    ∀ e ∈ tableRppWLin_20_s7_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c21 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c22_pass :
    ∀ e ∈ tableRppWLin_20_s7_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c22 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s7_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 152),
   (20, 18, 17, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s7_c23_pass :
    ∀ e ∈ tableRppWLin_20_s7_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s7_c23 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [3/2, 31/20]`, `M = 256`. -/
def tableRppWLin_20_s7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s7_c0, tableRppWLin_20_s7_c1, tableRppWLin_20_s7_c2, tableRppWLin_20_s7_c3, tableRppWLin_20_s7_c4, tableRppWLin_20_s7_c5, tableRppWLin_20_s7_c6, tableRppWLin_20_s7_c7, tableRppWLin_20_s7_c8, tableRppWLin_20_s7_c9, tableRppWLin_20_s7_c10, tableRppWLin_20_s7_c11, tableRppWLin_20_s7_c12, tableRppWLin_20_s7_c13, tableRppWLin_20_s7_c14, tableRppWLin_20_s7_c15, tableRppWLin_20_s7_c16, tableRppWLin_20_s7_c17, tableRppWLin_20_s7_c18, tableRppWLin_20_s7_c19, tableRppWLin_20_s7_c20, tableRppWLin_20_s7_c21, tableRppWLin_20_s7_c22, tableRppWLin_20_s7_c23].flatten

theorem tableRppWLin_20_s7_pass :
    ∀ e ∈ tableRppWLin_20_s7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s7, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s7_c0_pass e hel
  · exact tableRppWLin_20_s7_c1_pass e hel
  · exact tableRppWLin_20_s7_c2_pass e hel
  · exact tableRppWLin_20_s7_c3_pass e hel
  · exact tableRppWLin_20_s7_c4_pass e hel
  · exact tableRppWLin_20_s7_c5_pass e hel
  · exact tableRppWLin_20_s7_c6_pass e hel
  · exact tableRppWLin_20_s7_c7_pass e hel
  · exact tableRppWLin_20_s7_c8_pass e hel
  · exact tableRppWLin_20_s7_c9_pass e hel
  · exact tableRppWLin_20_s7_c10_pass e hel
  · exact tableRppWLin_20_s7_c11_pass e hel
  · exact tableRppWLin_20_s7_c12_pass e hel
  · exact tableRppWLin_20_s7_c13_pass e hel
  · exact tableRppWLin_20_s7_c14_pass e hel
  · exact tableRppWLin_20_s7_c15_pass e hel
  · exact tableRppWLin_20_s7_c16_pass e hel
  · exact tableRppWLin_20_s7_c17_pass e hel
  · exact tableRppWLin_20_s7_c18_pass e hel
  · exact tableRppWLin_20_s7_c19_pass e hel
  · exact tableRppWLin_20_s7_c20_pass e hel
  · exact tableRppWLin_20_s7_c21_pass e hel
  · exact tableRppWLin_20_s7_c22_pass e hel
  · exact tableRppWLin_20_s7_c23_pass e hel

def tableRppWLin_20_s8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c0_pass :
    ∀ e ∈ tableRppWLin_20_s8_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1284), (20, 2, 1, 920)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c1_pass :
    ∀ e ∈ tableRppWLin_20_s8_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1412), (20, 3, 1, 1412), (20, 3, 2, 1028)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c2_pass :
    ∀ e ∈ tableRppWLin_20_s8_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1491), (20, 4, 1, 1491), (20, 4, 2, 1491), (20, 4, 3, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c3_pass :
    ∀ e ∈ tableRppWLin_20_s8_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1522), (20, 5, 1, 1522), (20, 5, 2, 1522), (20, 5, 3, 1522), (20, 5, 4, 1235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c4_pass :
    ∀ e ∈ tableRppWLin_20_s8_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1517), (20, 6, 1, 1517), (20, 6, 2, 1517), (20, 6, 3, 1517), (20, 6, 4, 1517),
   (20, 6, 5, 1266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c5_pass :
    ∀ e ∈ tableRppWLin_20_s8_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1483), (20, 7, 1, 1483), (20, 7, 2, 1483), (20, 7, 3, 1483), (20, 7, 4, 1483),
   (20, 7, 5, 1483), (20, 7, 6, 1261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c6_pass :
    ∀ e ∈ tableRppWLin_20_s8_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1424), (20, 8, 1, 1424), (20, 8, 2, 1424), (20, 8, 3, 1424), (20, 8, 4, 1424),
   (20, 8, 5, 1424), (20, 8, 6, 1424), (20, 8, 7, 1227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c7_pass :
    ∀ e ∈ tableRppWLin_20_s8_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1346), (20, 9, 1, 1346), (20, 9, 2, 1346), (20, 9, 3, 1346), (20, 9, 4, 1346),
   (20, 9, 5, 1346), (20, 9, 6, 1346), (20, 9, 7, 1346), (20, 9, 8, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c8_pass :
    ∀ e ∈ tableRppWLin_20_s8_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1253), (20, 10, 1, 1253), (20, 10, 2, 1253), (20, 10, 3, 1253), (20, 10, 4, 1253),
   (20, 10, 5, 1253), (20, 10, 6, 1253), (20, 10, 7, 1253), (20, 10, 8, 1253), (20, 10, 9, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c9_pass :
    ∀ e ∈ tableRppWLin_20_s8_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1146), (20, 11, 1, 1146), (20, 11, 2, 1146), (20, 11, 3, 1146), (20, 11, 4, 1146),
   (20, 11, 5, 1146), (20, 11, 6, 1146), (20, 11, 7, 1146), (20, 11, 8, 1146), (20, 11, 9, 1146),
   (20, 11, 10, 997)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c10_pass :
    ∀ e ∈ tableRppWLin_20_s8_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1029), (20, 12, 1, 1029), (20, 12, 2, 1029), (20, 12, 3, 1029), (20, 12, 4, 1029),
   (20, 12, 5, 1029), (20, 12, 6, 1029), (20, 12, 7, 1029), (20, 12, 8, 1029), (20, 12, 9, 1029),
   (20, 12, 10, 1029), (20, 12, 11, 890)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c11_pass :
    ∀ e ∈ tableRppWLin_20_s8_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 904), (20, 13, 1, 904), (20, 13, 2, 904), (20, 13, 3, 904), (20, 13, 4, 904),
   (20, 13, 5, 904), (20, 13, 6, 904), (20, 13, 7, 904), (20, 13, 8, 904), (20, 13, 9, 904),
   (20, 13, 10, 904), (20, 13, 11, 904)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c12_pass :
    ∀ e ∈ tableRppWLin_20_s8_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c13_pass :
    ∀ e ∈ tableRppWLin_20_s8_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 772), (20, 14, 1, 772), (20, 14, 2, 772), (20, 14, 3, 772), (20, 14, 4, 772),
   (20, 14, 5, 772), (20, 14, 6, 772), (20, 14, 7, 772), (20, 14, 8, 772), (20, 14, 9, 772),
   (20, 14, 10, 772), (20, 14, 11, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c14_pass :
    ∀ e ∈ tableRppWLin_20_s8_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 772), (20, 14, 13, 648)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c15_pass :
    ∀ e ∈ tableRppWLin_20_s8_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 637), (20, 15, 1, 637), (20, 15, 2, 637), (20, 15, 3, 637), (20, 15, 4, 637),
   (20, 15, 5, 637), (20, 15, 6, 637), (20, 15, 7, 637), (20, 15, 8, 637), (20, 15, 9, 637),
   (20, 15, 10, 637), (20, 15, 11, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c16_pass :
    ∀ e ∈ tableRppWLin_20_s8_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 637), (20, 15, 13, 637), (20, 15, 14, 516)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c17_pass :
    ∀ e ∈ tableRppWLin_20_s8_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c17 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 500), (20, 16, 1, 500), (20, 16, 2, 500), (20, 16, 3, 500), (20, 16, 4, 500),
   (20, 16, 5, 500), (20, 16, 6, 500), (20, 16, 7, 500), (20, 16, 8, 500), (20, 16, 9, 500),
   (20, 16, 10, 500), (20, 16, 11, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c18_pass :
    ∀ e ∈ tableRppWLin_20_s8_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c18 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 500), (20, 16, 13, 500), (20, 16, 14, 500), (20, 16, 15, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c19_pass :
    ∀ e ∈ tableRppWLin_20_s8_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c19 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 365), (20, 17, 1, 365), (20, 17, 2, 365), (20, 17, 3, 365), (20, 17, 4, 365),
   (20, 17, 5, 365), (20, 17, 6, 365), (20, 17, 7, 365), (20, 17, 8, 365), (20, 17, 9, 365),
   (20, 17, 10, 365), (20, 17, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c20_pass :
    ∀ e ∈ tableRppWLin_20_s8_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c20 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 365), (20, 17, 13, 365), (20, 17, 14, 365), (20, 17, 15, 325), (20, 17, 16, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c21_pass :
    ∀ e ∈ tableRppWLin_20_s8_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c21 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c22_pass :
    ∀ e ∈ tableRppWLin_20_s8_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c22 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s8_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 151),
   (20, 18, 17, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s8_c23_pass :
    ∀ e ∈ tableRppWLin_20_s8_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s8_c23 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [31/20, 8/5]`, `M = 256`. -/
def tableRppWLin_20_s8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s8_c0, tableRppWLin_20_s8_c1, tableRppWLin_20_s8_c2, tableRppWLin_20_s8_c3, tableRppWLin_20_s8_c4, tableRppWLin_20_s8_c5, tableRppWLin_20_s8_c6, tableRppWLin_20_s8_c7, tableRppWLin_20_s8_c8, tableRppWLin_20_s8_c9, tableRppWLin_20_s8_c10, tableRppWLin_20_s8_c11, tableRppWLin_20_s8_c12, tableRppWLin_20_s8_c13, tableRppWLin_20_s8_c14, tableRppWLin_20_s8_c15, tableRppWLin_20_s8_c16, tableRppWLin_20_s8_c17, tableRppWLin_20_s8_c18, tableRppWLin_20_s8_c19, tableRppWLin_20_s8_c20, tableRppWLin_20_s8_c21, tableRppWLin_20_s8_c22, tableRppWLin_20_s8_c23].flatten

theorem tableRppWLin_20_s8_pass :
    ∀ e ∈ tableRppWLin_20_s8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_20_s8, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s8_c0_pass e hel
  · exact tableRppWLin_20_s8_c1_pass e hel
  · exact tableRppWLin_20_s8_c2_pass e hel
  · exact tableRppWLin_20_s8_c3_pass e hel
  · exact tableRppWLin_20_s8_c4_pass e hel
  · exact tableRppWLin_20_s8_c5_pass e hel
  · exact tableRppWLin_20_s8_c6_pass e hel
  · exact tableRppWLin_20_s8_c7_pass e hel
  · exact tableRppWLin_20_s8_c8_pass e hel
  · exact tableRppWLin_20_s8_c9_pass e hel
  · exact tableRppWLin_20_s8_c10_pass e hel
  · exact tableRppWLin_20_s8_c11_pass e hel
  · exact tableRppWLin_20_s8_c12_pass e hel
  · exact tableRppWLin_20_s8_c13_pass e hel
  · exact tableRppWLin_20_s8_c14_pass e hel
  · exact tableRppWLin_20_s8_c15_pass e hel
  · exact tableRppWLin_20_s8_c16_pass e hel
  · exact tableRppWLin_20_s8_c17_pass e hel
  · exact tableRppWLin_20_s8_c18_pass e hel
  · exact tableRppWLin_20_s8_c19_pass e hel
  · exact tableRppWLin_20_s8_c20_pass e hel
  · exact tableRppWLin_20_s8_c21_pass e hel
  · exact tableRppWLin_20_s8_c22_pass e hel
  · exact tableRppWLin_20_s8_c23_pass e hel

def tableRppWLin_20_s9_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c0_pass :
    ∀ e ∈ tableRppWLin_20_s9_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1289), (20, 2, 1, 924)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c1_pass :
    ∀ e ∈ tableRppWLin_20_s9_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1412), (20, 3, 1, 1412), (20, 3, 2, 1033)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c2_pass :
    ∀ e ∈ tableRppWLin_20_s9_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1490), (20, 4, 1, 1490), (20, 4, 2, 1490), (20, 4, 3, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c3_pass :
    ∀ e ∈ tableRppWLin_20_s9_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1522), (20, 5, 1, 1522), (20, 5, 2, 1522), (20, 5, 3, 1522), (20, 5, 4, 1234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c4_pass :
    ∀ e ∈ tableRppWLin_20_s9_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1517), (20, 6, 1, 1517), (20, 6, 2, 1517), (20, 6, 3, 1517), (20, 6, 4, 1517),
   (20, 6, 5, 1266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c5_pass :
    ∀ e ∈ tableRppWLin_20_s9_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1482), (20, 7, 1, 1482), (20, 7, 2, 1482), (20, 7, 3, 1482), (20, 7, 4, 1482),
   (20, 7, 5, 1482), (20, 7, 6, 1261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c6_pass :
    ∀ e ∈ tableRppWLin_20_s9_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1424), (20, 8, 1, 1424), (20, 8, 2, 1424), (20, 8, 3, 1424), (20, 8, 4, 1424),
   (20, 8, 5, 1424), (20, 8, 6, 1424), (20, 8, 7, 1226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c7_pass :
    ∀ e ∈ tableRppWLin_20_s9_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1346), (20, 9, 1, 1346), (20, 9, 2, 1346), (20, 9, 3, 1346), (20, 9, 4, 1346),
   (20, 9, 5, 1346), (20, 9, 6, 1346), (20, 9, 7, 1346), (20, 9, 8, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c8_pass :
    ∀ e ∈ tableRppWLin_20_s9_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1252), (20, 10, 1, 1252), (20, 10, 2, 1252), (20, 10, 3, 1252), (20, 10, 4, 1252),
   (20, 10, 5, 1252), (20, 10, 6, 1252), (20, 10, 7, 1252), (20, 10, 8, 1252), (20, 10, 9, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c9_pass :
    ∀ e ∈ tableRppWLin_20_s9_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1146), (20, 11, 1, 1146), (20, 11, 2, 1146), (20, 11, 3, 1146), (20, 11, 4, 1146),
   (20, 11, 5, 1146), (20, 11, 6, 1146), (20, 11, 7, 1146), (20, 11, 8, 1146), (20, 11, 9, 1146),
   (20, 11, 10, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c10_pass :
    ∀ e ∈ tableRppWLin_20_s9_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1029), (20, 12, 1, 1029), (20, 12, 2, 1029), (20, 12, 3, 1029), (20, 12, 4, 1029),
   (20, 12, 5, 1029), (20, 12, 6, 1029), (20, 12, 7, 1029), (20, 12, 8, 1029), (20, 12, 9, 1029),
   (20, 12, 10, 1029), (20, 12, 11, 890)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c11_pass :
    ∀ e ∈ tableRppWLin_20_s9_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 903), (20, 13, 1, 903), (20, 13, 2, 903), (20, 13, 3, 903), (20, 13, 4, 903),
   (20, 13, 5, 903), (20, 13, 6, 903), (20, 13, 7, 903), (20, 13, 8, 903), (20, 13, 9, 903),
   (20, 13, 10, 903), (20, 13, 11, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c12_pass :
    ∀ e ∈ tableRppWLin_20_s9_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c13_pass :
    ∀ e ∈ tableRppWLin_20_s9_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 772), (20, 14, 1, 772), (20, 14, 2, 772), (20, 14, 3, 772), (20, 14, 4, 772),
   (20, 14, 5, 772), (20, 14, 6, 772), (20, 14, 7, 772), (20, 14, 8, 772), (20, 14, 9, 772),
   (20, 14, 10, 772), (20, 14, 11, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c14_pass :
    ∀ e ∈ tableRppWLin_20_s9_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 772), (20, 14, 13, 647)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c15_pass :
    ∀ e ∈ tableRppWLin_20_s9_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c15 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 637), (20, 15, 1, 637), (20, 15, 2, 637), (20, 15, 3, 637), (20, 15, 4, 637),
   (20, 15, 5, 637), (20, 15, 6, 637), (20, 15, 7, 637), (20, 15, 8, 637), (20, 15, 9, 637),
   (20, 15, 10, 637), (20, 15, 11, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c16_pass :
    ∀ e ∈ tableRppWLin_20_s9_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c16 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 637), (20, 15, 13, 637), (20, 15, 14, 516)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c17_pass :
    ∀ e ∈ tableRppWLin_20_s9_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c17 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 500), (20, 16, 1, 500), (20, 16, 2, 500), (20, 16, 3, 500), (20, 16, 4, 500),
   (20, 16, 5, 500), (20, 16, 6, 500), (20, 16, 7, 500), (20, 16, 8, 500), (20, 16, 9, 500),
   (20, 16, 10, 500), (20, 16, 11, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c18_pass :
    ∀ e ∈ tableRppWLin_20_s9_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c18 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 500), (20, 16, 13, 500), (20, 16, 14, 500), (20, 16, 15, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c19_pass :
    ∀ e ∈ tableRppWLin_20_s9_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c19 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 365), (20, 17, 1, 365), (20, 17, 2, 365), (20, 17, 3, 365), (20, 17, 4, 365),
   (20, 17, 5, 365), (20, 17, 6, 365), (20, 17, 7, 365), (20, 17, 8, 365), (20, 17, 9, 365),
   (20, 17, 10, 365), (20, 17, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c20_pass :
    ∀ e ∈ tableRppWLin_20_s9_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c20 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 365), (20, 17, 13, 365), (20, 17, 14, 365), (20, 17, 15, 324), (20, 17, 16, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c21_pass :
    ∀ e ∈ tableRppWLin_20_s9_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c21 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c22_pass :
    ∀ e ∈ tableRppWLin_20_s9_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c22 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s9_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 151),
   (20, 18, 17, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s9_c23_pass :
    ∀ e ∈ tableRppWLin_20_s9_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s9_c23 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [8/5, 33/20]`, `M = 256`. -/
def tableRppWLin_20_s9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s9_c0, tableRppWLin_20_s9_c1, tableRppWLin_20_s9_c2, tableRppWLin_20_s9_c3, tableRppWLin_20_s9_c4, tableRppWLin_20_s9_c5, tableRppWLin_20_s9_c6, tableRppWLin_20_s9_c7, tableRppWLin_20_s9_c8, tableRppWLin_20_s9_c9, tableRppWLin_20_s9_c10, tableRppWLin_20_s9_c11, tableRppWLin_20_s9_c12, tableRppWLin_20_s9_c13, tableRppWLin_20_s9_c14, tableRppWLin_20_s9_c15, tableRppWLin_20_s9_c16, tableRppWLin_20_s9_c17, tableRppWLin_20_s9_c18, tableRppWLin_20_s9_c19, tableRppWLin_20_s9_c20, tableRppWLin_20_s9_c21, tableRppWLin_20_s9_c22, tableRppWLin_20_s9_c23].flatten

theorem tableRppWLin_20_s9_pass :
    ∀ e ∈ tableRppWLin_20_s9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s9, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s9_c0_pass e hel
  · exact tableRppWLin_20_s9_c1_pass e hel
  · exact tableRppWLin_20_s9_c2_pass e hel
  · exact tableRppWLin_20_s9_c3_pass e hel
  · exact tableRppWLin_20_s9_c4_pass e hel
  · exact tableRppWLin_20_s9_c5_pass e hel
  · exact tableRppWLin_20_s9_c6_pass e hel
  · exact tableRppWLin_20_s9_c7_pass e hel
  · exact tableRppWLin_20_s9_c8_pass e hel
  · exact tableRppWLin_20_s9_c9_pass e hel
  · exact tableRppWLin_20_s9_c10_pass e hel
  · exact tableRppWLin_20_s9_c11_pass e hel
  · exact tableRppWLin_20_s9_c12_pass e hel
  · exact tableRppWLin_20_s9_c13_pass e hel
  · exact tableRppWLin_20_s9_c14_pass e hel
  · exact tableRppWLin_20_s9_c15_pass e hel
  · exact tableRppWLin_20_s9_c16_pass e hel
  · exact tableRppWLin_20_s9_c17_pass e hel
  · exact tableRppWLin_20_s9_c18_pass e hel
  · exact tableRppWLin_20_s9_c19_pass e hel
  · exact tableRppWLin_20_s9_c20_pass e hel
  · exact tableRppWLin_20_s9_c21_pass e hel
  · exact tableRppWLin_20_s9_c22_pass e hel
  · exact tableRppWLin_20_s9_c23_pass e hel

def tableRppWLin_20_s10_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c0_pass :
    ∀ e ∈ tableRppWLin_20_s10_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1289), (20, 2, 1, 924)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c1_pass :
    ∀ e ∈ tableRppWLin_20_s10_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1412), (20, 3, 1, 1412), (20, 3, 2, 1033)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c2_pass :
    ∀ e ∈ tableRppWLin_20_s10_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1490), (20, 4, 1, 1490), (20, 4, 2, 1490), (20, 4, 3, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c3_pass :
    ∀ e ∈ tableRppWLin_20_s10_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1522), (20, 5, 1, 1522), (20, 5, 2, 1522), (20, 5, 3, 1522), (20, 5, 4, 1234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c4_pass :
    ∀ e ∈ tableRppWLin_20_s10_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1517), (20, 6, 1, 1517), (20, 6, 2, 1517), (20, 6, 3, 1517), (20, 6, 4, 1517),
   (20, 6, 5, 1266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c5_pass :
    ∀ e ∈ tableRppWLin_20_s10_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1482), (20, 7, 1, 1482), (20, 7, 2, 1482), (20, 7, 3, 1482), (20, 7, 4, 1482),
   (20, 7, 5, 1482), (20, 7, 6, 1261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c6_pass :
    ∀ e ∈ tableRppWLin_20_s10_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1424), (20, 8, 1, 1424), (20, 8, 2, 1424), (20, 8, 3, 1424), (20, 8, 4, 1424),
   (20, 8, 5, 1424), (20, 8, 6, 1424), (20, 8, 7, 1226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c7_pass :
    ∀ e ∈ tableRppWLin_20_s10_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1346), (20, 9, 1, 1346), (20, 9, 2, 1346), (20, 9, 3, 1346), (20, 9, 4, 1346),
   (20, 9, 5, 1346), (20, 9, 6, 1346), (20, 9, 7, 1346), (20, 9, 8, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c8_pass :
    ∀ e ∈ tableRppWLin_20_s10_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1252), (20, 10, 1, 1252), (20, 10, 2, 1252), (20, 10, 3, 1252), (20, 10, 4, 1252),
   (20, 10, 5, 1252), (20, 10, 6, 1252), (20, 10, 7, 1252), (20, 10, 8, 1252), (20, 10, 9, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c9_pass :
    ∀ e ∈ tableRppWLin_20_s10_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1145), (20, 11, 1, 1145), (20, 11, 2, 1145), (20, 11, 3, 1145), (20, 11, 4, 1145),
   (20, 11, 5, 1145), (20, 11, 6, 1145), (20, 11, 7, 1145), (20, 11, 8, 1145), (20, 11, 9, 1145),
   (20, 11, 10, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c10_pass :
    ∀ e ∈ tableRppWLin_20_s10_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1028), (20, 12, 1, 1028), (20, 12, 2, 1028), (20, 12, 3, 1028), (20, 12, 4, 1028),
   (20, 12, 5, 1028), (20, 12, 6, 1028), (20, 12, 7, 1028), (20, 12, 8, 1028), (20, 12, 9, 1028),
   (20, 12, 10, 1028), (20, 12, 11, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c11_pass :
    ∀ e ∈ tableRppWLin_20_s10_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 903), (20, 13, 1, 903), (20, 13, 2, 903), (20, 13, 3, 903), (20, 13, 4, 903),
   (20, 13, 5, 903), (20, 13, 6, 903), (20, 13, 7, 903), (20, 13, 8, 903), (20, 13, 9, 903),
   (20, 13, 10, 903), (20, 13, 11, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c12_pass :
    ∀ e ∈ tableRppWLin_20_s10_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c13_pass :
    ∀ e ∈ tableRppWLin_20_s10_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 772), (20, 14, 1, 772), (20, 14, 2, 772), (20, 14, 3, 772), (20, 14, 4, 772),
   (20, 14, 5, 772), (20, 14, 6, 772), (20, 14, 7, 772), (20, 14, 8, 772), (20, 14, 9, 772),
   (20, 14, 10, 772), (20, 14, 11, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c14_pass :
    ∀ e ∈ tableRppWLin_20_s10_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 772), (20, 14, 13, 647)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c15_pass :
    ∀ e ∈ tableRppWLin_20_s10_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c15 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 636), (20, 15, 1, 636), (20, 15, 2, 636), (20, 15, 3, 636), (20, 15, 4, 636),
   (20, 15, 5, 636), (20, 15, 6, 636), (20, 15, 7, 636), (20, 15, 8, 636), (20, 15, 9, 636),
   (20, 15, 10, 636), (20, 15, 11, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c16_pass :
    ∀ e ∈ tableRppWLin_20_s10_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c16 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 636), (20, 15, 13, 636), (20, 15, 14, 516)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c17_pass :
    ∀ e ∈ tableRppWLin_20_s10_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c17 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 499), (20, 16, 1, 499), (20, 16, 2, 499), (20, 16, 3, 499), (20, 16, 4, 499),
   (20, 16, 5, 499), (20, 16, 6, 499), (20, 16, 7, 499), (20, 16, 8, 499), (20, 16, 9, 499),
   (20, 16, 10, 499), (20, 16, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c18_pass :
    ∀ e ∈ tableRppWLin_20_s10_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c18 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 499), (20, 16, 13, 499), (20, 16, 14, 499), (20, 16, 15, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c19_pass :
    ∀ e ∈ tableRppWLin_20_s10_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c19 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 365), (20, 17, 1, 365), (20, 17, 2, 365), (20, 17, 3, 365), (20, 17, 4, 365),
   (20, 17, 5, 365), (20, 17, 6, 365), (20, 17, 7, 365), (20, 17, 8, 365), (20, 17, 9, 365),
   (20, 17, 10, 365), (20, 17, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c20_pass :
    ∀ e ∈ tableRppWLin_20_s10_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c20 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 365), (20, 17, 13, 365), (20, 17, 14, 365), (20, 17, 15, 324), (20, 17, 16, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c21_pass :
    ∀ e ∈ tableRppWLin_20_s10_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c21 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c22_pass :
    ∀ e ∈ tableRppWLin_20_s10_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c22 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s10_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 150),
   (20, 18, 17, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s10_c23_pass :
    ∀ e ∈ tableRppWLin_20_s10_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s10_c23 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [8/5, 17/10]`, `M = 256`. -/
def tableRppWLin_20_s10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s10_c0, tableRppWLin_20_s10_c1, tableRppWLin_20_s10_c2, tableRppWLin_20_s10_c3, tableRppWLin_20_s10_c4, tableRppWLin_20_s10_c5, tableRppWLin_20_s10_c6, tableRppWLin_20_s10_c7, tableRppWLin_20_s10_c8, tableRppWLin_20_s10_c9, tableRppWLin_20_s10_c10, tableRppWLin_20_s10_c11, tableRppWLin_20_s10_c12, tableRppWLin_20_s10_c13, tableRppWLin_20_s10_c14, tableRppWLin_20_s10_c15, tableRppWLin_20_s10_c16, tableRppWLin_20_s10_c17, tableRppWLin_20_s10_c18, tableRppWLin_20_s10_c19, tableRppWLin_20_s10_c20, tableRppWLin_20_s10_c21, tableRppWLin_20_s10_c22, tableRppWLin_20_s10_c23].flatten

theorem tableRppWLin_20_s10_pass :
    ∀ e ∈ tableRppWLin_20_s10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((17 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_20_s10, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s10_c0_pass e hel
  · exact tableRppWLin_20_s10_c1_pass e hel
  · exact tableRppWLin_20_s10_c2_pass e hel
  · exact tableRppWLin_20_s10_c3_pass e hel
  · exact tableRppWLin_20_s10_c4_pass e hel
  · exact tableRppWLin_20_s10_c5_pass e hel
  · exact tableRppWLin_20_s10_c6_pass e hel
  · exact tableRppWLin_20_s10_c7_pass e hel
  · exact tableRppWLin_20_s10_c8_pass e hel
  · exact tableRppWLin_20_s10_c9_pass e hel
  · exact tableRppWLin_20_s10_c10_pass e hel
  · exact tableRppWLin_20_s10_c11_pass e hel
  · exact tableRppWLin_20_s10_c12_pass e hel
  · exact tableRppWLin_20_s10_c13_pass e hel
  · exact tableRppWLin_20_s10_c14_pass e hel
  · exact tableRppWLin_20_s10_c15_pass e hel
  · exact tableRppWLin_20_s10_c16_pass e hel
  · exact tableRppWLin_20_s10_c17_pass e hel
  · exact tableRppWLin_20_s10_c18_pass e hel
  · exact tableRppWLin_20_s10_c19_pass e hel
  · exact tableRppWLin_20_s10_c20_pass e hel
  · exact tableRppWLin_20_s10_c21_pass e hel
  · exact tableRppWLin_20_s10_c22_pass e hel
  · exact tableRppWLin_20_s10_c23_pass e hel

def tableRppWLin_20_s11_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c0_pass :
    ∀ e ∈ tableRppWLin_20_s11_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1294), (20, 2, 1, 928)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c1_pass :
    ∀ e ∈ tableRppWLin_20_s11_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1412), (20, 3, 1, 1412), (20, 3, 2, 1038)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c2_pass :
    ∀ e ∈ tableRppWLin_20_s11_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1490), (20, 4, 1, 1490), (20, 4, 2, 1490), (20, 4, 3, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c3_pass :
    ∀ e ∈ tableRppWLin_20_s11_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1522), (20, 5, 1, 1522), (20, 5, 2, 1522), (20, 5, 3, 1522), (20, 5, 4, 1234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c4_pass :
    ∀ e ∈ tableRppWLin_20_s11_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1517), (20, 6, 1, 1517), (20, 6, 2, 1517), (20, 6, 3, 1517), (20, 6, 4, 1517),
   (20, 6, 5, 1266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c5_pass :
    ∀ e ∈ tableRppWLin_20_s11_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1482), (20, 7, 1, 1482), (20, 7, 2, 1482), (20, 7, 3, 1482), (20, 7, 4, 1482),
   (20, 7, 5, 1482), (20, 7, 6, 1261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c6_pass :
    ∀ e ∈ tableRppWLin_20_s11_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1424), (20, 8, 1, 1424), (20, 8, 2, 1424), (20, 8, 3, 1424), (20, 8, 4, 1424),
   (20, 8, 5, 1424), (20, 8, 6, 1424), (20, 8, 7, 1226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c7_pass :
    ∀ e ∈ tableRppWLin_20_s11_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1346), (20, 9, 1, 1346), (20, 9, 2, 1346), (20, 9, 3, 1346), (20, 9, 4, 1346),
   (20, 9, 5, 1346), (20, 9, 6, 1346), (20, 9, 7, 1346), (20, 9, 8, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c8_pass :
    ∀ e ∈ tableRppWLin_20_s11_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1252), (20, 10, 1, 1252), (20, 10, 2, 1252), (20, 10, 3, 1252), (20, 10, 4, 1252),
   (20, 10, 5, 1252), (20, 10, 6, 1252), (20, 10, 7, 1252), (20, 10, 8, 1252), (20, 10, 9, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c9_pass :
    ∀ e ∈ tableRppWLin_20_s11_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1145), (20, 11, 1, 1145), (20, 11, 2, 1145), (20, 11, 3, 1145), (20, 11, 4, 1145),
   (20, 11, 5, 1145), (20, 11, 6, 1145), (20, 11, 7, 1145), (20, 11, 8, 1145), (20, 11, 9, 1145),
   (20, 11, 10, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c10_pass :
    ∀ e ∈ tableRppWLin_20_s11_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1028), (20, 12, 1, 1028), (20, 12, 2, 1028), (20, 12, 3, 1028), (20, 12, 4, 1028),
   (20, 12, 5, 1028), (20, 12, 6, 1028), (20, 12, 7, 1028), (20, 12, 8, 1028), (20, 12, 9, 1028),
   (20, 12, 10, 1028), (20, 12, 11, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c11_pass :
    ∀ e ∈ tableRppWLin_20_s11_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 903), (20, 13, 1, 903), (20, 13, 2, 903), (20, 13, 3, 903), (20, 13, 4, 903),
   (20, 13, 5, 903), (20, 13, 6, 903), (20, 13, 7, 903), (20, 13, 8, 903), (20, 13, 9, 903),
   (20, 13, 10, 903), (20, 13, 11, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c12_pass :
    ∀ e ∈ tableRppWLin_20_s11_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c13_pass :
    ∀ e ∈ tableRppWLin_20_s11_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 772), (20, 14, 1, 772), (20, 14, 2, 772), (20, 14, 3, 772), (20, 14, 4, 772),
   (20, 14, 5, 772), (20, 14, 6, 772), (20, 14, 7, 772), (20, 14, 8, 772), (20, 14, 9, 772),
   (20, 14, 10, 772), (20, 14, 11, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c14_pass :
    ∀ e ∈ tableRppWLin_20_s11_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 772), (20, 14, 13, 647)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c15_pass :
    ∀ e ∈ tableRppWLin_20_s11_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 636), (20, 15, 1, 636), (20, 15, 2, 636), (20, 15, 3, 636), (20, 15, 4, 636),
   (20, 15, 5, 636), (20, 15, 6, 636), (20, 15, 7, 636), (20, 15, 8, 636), (20, 15, 9, 636),
   (20, 15, 10, 636), (20, 15, 11, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c16_pass :
    ∀ e ∈ tableRppWLin_20_s11_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 636), (20, 15, 13, 636), (20, 15, 14, 516)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c17_pass :
    ∀ e ∈ tableRppWLin_20_s11_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c17 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 499), (20, 16, 1, 499), (20, 16, 2, 499), (20, 16, 3, 499), (20, 16, 4, 499),
   (20, 16, 5, 499), (20, 16, 6, 499), (20, 16, 7, 499), (20, 16, 8, 499), (20, 16, 9, 499),
   (20, 16, 10, 499), (20, 16, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c18_pass :
    ∀ e ∈ tableRppWLin_20_s11_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c18 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 499), (20, 16, 13, 499), (20, 16, 14, 499), (20, 16, 15, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c19_pass :
    ∀ e ∈ tableRppWLin_20_s11_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c19 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 365), (20, 17, 1, 365), (20, 17, 2, 365), (20, 17, 3, 365), (20, 17, 4, 365),
   (20, 17, 5, 365), (20, 17, 6, 365), (20, 17, 7, 365), (20, 17, 8, 365), (20, 17, 9, 365),
   (20, 17, 10, 365), (20, 17, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c20_pass :
    ∀ e ∈ tableRppWLin_20_s11_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c20 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 365), (20, 17, 13, 365), (20, 17, 14, 365), (20, 17, 15, 324), (20, 17, 16, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c21_pass :
    ∀ e ∈ tableRppWLin_20_s11_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c21 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c22_pass :
    ∀ e ∈ tableRppWLin_20_s11_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c22 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s11_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 150),
   (20, 18, 17, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s11_c23_pass :
    ∀ e ∈ tableRppWLin_20_s11_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s11_c23 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [33/20, 17/10]`, `M = 256`. -/
def tableRppWLin_20_s11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s11_c0, tableRppWLin_20_s11_c1, tableRppWLin_20_s11_c2, tableRppWLin_20_s11_c3, tableRppWLin_20_s11_c4, tableRppWLin_20_s11_c5, tableRppWLin_20_s11_c6, tableRppWLin_20_s11_c7, tableRppWLin_20_s11_c8, tableRppWLin_20_s11_c9, tableRppWLin_20_s11_c10, tableRppWLin_20_s11_c11, tableRppWLin_20_s11_c12, tableRppWLin_20_s11_c13, tableRppWLin_20_s11_c14, tableRppWLin_20_s11_c15, tableRppWLin_20_s11_c16, tableRppWLin_20_s11_c17, tableRppWLin_20_s11_c18, tableRppWLin_20_s11_c19, tableRppWLin_20_s11_c20, tableRppWLin_20_s11_c21, tableRppWLin_20_s11_c22, tableRppWLin_20_s11_c23].flatten

theorem tableRppWLin_20_s11_pass :
    ∀ e ∈ tableRppWLin_20_s11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_20_s11, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s11_c0_pass e hel
  · exact tableRppWLin_20_s11_c1_pass e hel
  · exact tableRppWLin_20_s11_c2_pass e hel
  · exact tableRppWLin_20_s11_c3_pass e hel
  · exact tableRppWLin_20_s11_c4_pass e hel
  · exact tableRppWLin_20_s11_c5_pass e hel
  · exact tableRppWLin_20_s11_c6_pass e hel
  · exact tableRppWLin_20_s11_c7_pass e hel
  · exact tableRppWLin_20_s11_c8_pass e hel
  · exact tableRppWLin_20_s11_c9_pass e hel
  · exact tableRppWLin_20_s11_c10_pass e hel
  · exact tableRppWLin_20_s11_c11_pass e hel
  · exact tableRppWLin_20_s11_c12_pass e hel
  · exact tableRppWLin_20_s11_c13_pass e hel
  · exact tableRppWLin_20_s11_c14_pass e hel
  · exact tableRppWLin_20_s11_c15_pass e hel
  · exact tableRppWLin_20_s11_c16_pass e hel
  · exact tableRppWLin_20_s11_c17_pass e hel
  · exact tableRppWLin_20_s11_c18_pass e hel
  · exact tableRppWLin_20_s11_c19_pass e hel
  · exact tableRppWLin_20_s11_c20_pass e hel
  · exact tableRppWLin_20_s11_c21_pass e hel
  · exact tableRppWLin_20_s11_c22_pass e hel
  · exact tableRppWLin_20_s11_c23_pass e hel

def tableRppWLin_20_s12_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c0_pass :
    ∀ e ∈ tableRppWLin_20_s12_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1299), (20, 2, 1, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c1_pass :
    ∀ e ∈ tableRppWLin_20_s12_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1412), (20, 3, 1, 1412), (20, 3, 2, 1043)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c2_pass :
    ∀ e ∈ tableRppWLin_20_s12_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1490), (20, 4, 1, 1490), (20, 4, 2, 1490), (20, 4, 3, 1156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c3_pass :
    ∀ e ∈ tableRppWLin_20_s12_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1521), (20, 5, 1, 1521), (20, 5, 2, 1521), (20, 5, 3, 1521), (20, 5, 4, 1234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c4_pass :
    ∀ e ∈ tableRppWLin_20_s12_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1516), (20, 6, 1, 1516), (20, 6, 2, 1516), (20, 6, 3, 1516), (20, 6, 4, 1516),
   (20, 6, 5, 1265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c5_pass :
    ∀ e ∈ tableRppWLin_20_s12_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1482), (20, 7, 1, 1482), (20, 7, 2, 1482), (20, 7, 3, 1482), (20, 7, 4, 1482),
   (20, 7, 5, 1482), (20, 7, 6, 1260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c6_pass :
    ∀ e ∈ tableRppWLin_20_s12_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1423), (20, 8, 1, 1423), (20, 8, 2, 1423), (20, 8, 3, 1423), (20, 8, 4, 1423),
   (20, 8, 5, 1423), (20, 8, 6, 1423), (20, 8, 7, 1226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c7_pass :
    ∀ e ∈ tableRppWLin_20_s12_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1345), (20, 9, 1, 1345), (20, 9, 2, 1345), (20, 9, 3, 1345), (20, 9, 4, 1345),
   (20, 9, 5, 1345), (20, 9, 6, 1345), (20, 9, 7, 1345), (20, 9, 8, 1167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c8_pass :
    ∀ e ∈ tableRppWLin_20_s12_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1252), (20, 10, 1, 1252), (20, 10, 2, 1252), (20, 10, 3, 1252), (20, 10, 4, 1252),
   (20, 10, 5, 1252), (20, 10, 6, 1252), (20, 10, 7, 1252), (20, 10, 8, 1252), (20, 10, 9, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c9_pass :
    ∀ e ∈ tableRppWLin_20_s12_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1145), (20, 11, 1, 1145), (20, 11, 2, 1145), (20, 11, 3, 1145), (20, 11, 4, 1145),
   (20, 11, 5, 1145), (20, 11, 6, 1145), (20, 11, 7, 1145), (20, 11, 8, 1145), (20, 11, 9, 1145),
   (20, 11, 10, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c10_pass :
    ∀ e ∈ tableRppWLin_20_s12_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1028), (20, 12, 1, 1028), (20, 12, 2, 1028), (20, 12, 3, 1028), (20, 12, 4, 1028),
   (20, 12, 5, 1028), (20, 12, 6, 1028), (20, 12, 7, 1028), (20, 12, 8, 1028), (20, 12, 9, 1028),
   (20, 12, 10, 1028), (20, 12, 11, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c11_pass :
    ∀ e ∈ tableRppWLin_20_s12_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 903), (20, 13, 1, 903), (20, 13, 2, 903), (20, 13, 3, 903), (20, 13, 4, 903),
   (20, 13, 5, 903), (20, 13, 6, 903), (20, 13, 7, 903), (20, 13, 8, 903), (20, 13, 9, 903),
   (20, 13, 10, 903), (20, 13, 11, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c12_pass :
    ∀ e ∈ tableRppWLin_20_s12_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c13_pass :
    ∀ e ∈ tableRppWLin_20_s12_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 771), (20, 14, 1, 771), (20, 14, 2, 771), (20, 14, 3, 771), (20, 14, 4, 771),
   (20, 14, 5, 771), (20, 14, 6, 771), (20, 14, 7, 771), (20, 14, 8, 771), (20, 14, 9, 771),
   (20, 14, 10, 771), (20, 14, 11, 771)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c14_pass :
    ∀ e ∈ tableRppWLin_20_s12_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 771), (20, 14, 13, 647)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c15_pass :
    ∀ e ∈ tableRppWLin_20_s12_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 636), (20, 15, 1, 636), (20, 15, 2, 636), (20, 15, 3, 636), (20, 15, 4, 636),
   (20, 15, 5, 636), (20, 15, 6, 636), (20, 15, 7, 636), (20, 15, 8, 636), (20, 15, 9, 636),
   (20, 15, 10, 636), (20, 15, 11, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c16_pass :
    ∀ e ∈ tableRppWLin_20_s12_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 636), (20, 15, 13, 636), (20, 15, 14, 515)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c17_pass :
    ∀ e ∈ tableRppWLin_20_s12_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c17 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 499), (20, 16, 1, 499), (20, 16, 2, 499), (20, 16, 3, 499), (20, 16, 4, 499),
   (20, 16, 5, 499), (20, 16, 6, 499), (20, 16, 7, 499), (20, 16, 8, 499), (20, 16, 9, 499),
   (20, 16, 10, 499), (20, 16, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c18_pass :
    ∀ e ∈ tableRppWLin_20_s12_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c18 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 499), (20, 16, 13, 499), (20, 16, 14, 499), (20, 16, 15, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c19_pass :
    ∀ e ∈ tableRppWLin_20_s12_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c19 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 364), (20, 17, 1, 364), (20, 17, 2, 364), (20, 17, 3, 364), (20, 17, 4, 364),
   (20, 17, 5, 364), (20, 17, 6, 364), (20, 17, 7, 364), (20, 17, 8, 364), (20, 17, 9, 364),
   (20, 17, 10, 364), (20, 17, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c20_pass :
    ∀ e ∈ tableRppWLin_20_s12_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c20 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 364), (20, 17, 13, 364), (20, 17, 14, 364), (20, 17, 15, 323), (20, 17, 16, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c21_pass :
    ∀ e ∈ tableRppWLin_20_s12_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c21 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c22_pass :
    ∀ e ∈ tableRppWLin_20_s12_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c22 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_20_s12_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 149),
   (20, 18, 17, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s12_c23_pass :
    ∀ e ∈ tableRppWLin_20_s12_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s12_c23 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [17/10, 9/5]`, `M = 256`. -/
def tableRppWLin_20_s12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s12_c0, tableRppWLin_20_s12_c1, tableRppWLin_20_s12_c2, tableRppWLin_20_s12_c3, tableRppWLin_20_s12_c4, tableRppWLin_20_s12_c5, tableRppWLin_20_s12_c6, tableRppWLin_20_s12_c7, tableRppWLin_20_s12_c8, tableRppWLin_20_s12_c9, tableRppWLin_20_s12_c10, tableRppWLin_20_s12_c11, tableRppWLin_20_s12_c12, tableRppWLin_20_s12_c13, tableRppWLin_20_s12_c14, tableRppWLin_20_s12_c15, tableRppWLin_20_s12_c16, tableRppWLin_20_s12_c17, tableRppWLin_20_s12_c18, tableRppWLin_20_s12_c19, tableRppWLin_20_s12_c20, tableRppWLin_20_s12_c21, tableRppWLin_20_s12_c22, tableRppWLin_20_s12_c23].flatten

theorem tableRppWLin_20_s12_pass :
    ∀ e ∈ tableRppWLin_20_s12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_20_s12, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s12_c0_pass e hel
  · exact tableRppWLin_20_s12_c1_pass e hel
  · exact tableRppWLin_20_s12_c2_pass e hel
  · exact tableRppWLin_20_s12_c3_pass e hel
  · exact tableRppWLin_20_s12_c4_pass e hel
  · exact tableRppWLin_20_s12_c5_pass e hel
  · exact tableRppWLin_20_s12_c6_pass e hel
  · exact tableRppWLin_20_s12_c7_pass e hel
  · exact tableRppWLin_20_s12_c8_pass e hel
  · exact tableRppWLin_20_s12_c9_pass e hel
  · exact tableRppWLin_20_s12_c10_pass e hel
  · exact tableRppWLin_20_s12_c11_pass e hel
  · exact tableRppWLin_20_s12_c12_pass e hel
  · exact tableRppWLin_20_s12_c13_pass e hel
  · exact tableRppWLin_20_s12_c14_pass e hel
  · exact tableRppWLin_20_s12_c15_pass e hel
  · exact tableRppWLin_20_s12_c16_pass e hel
  · exact tableRppWLin_20_s12_c17_pass e hel
  · exact tableRppWLin_20_s12_c18_pass e hel
  · exact tableRppWLin_20_s12_c19_pass e hel
  · exact tableRppWLin_20_s12_c20_pass e hel
  · exact tableRppWLin_20_s12_c21_pass e hel
  · exact tableRppWLin_20_s12_c22_pass e hel
  · exact tableRppWLin_20_s12_c23_pass e hel

def tableRppWLin_20_s13_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c0_pass :
    ∀ e ∈ tableRppWLin_20_s13_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1299), (20, 2, 1, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c1_pass :
    ∀ e ∈ tableRppWLin_20_s13_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1411), (20, 3, 1, 1411), (20, 3, 2, 1043)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c2_pass :
    ∀ e ∈ tableRppWLin_20_s13_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1490), (20, 4, 1, 1490), (20, 4, 2, 1490), (20, 4, 3, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c3_pass :
    ∀ e ∈ tableRppWLin_20_s13_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1521), (20, 5, 1, 1521), (20, 5, 2, 1521), (20, 5, 3, 1521), (20, 5, 4, 1234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c4_pass :
    ∀ e ∈ tableRppWLin_20_s13_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1516), (20, 6, 1, 1516), (20, 6, 2, 1516), (20, 6, 3, 1516), (20, 6, 4, 1516),
   (20, 6, 5, 1265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c5_pass :
    ∀ e ∈ tableRppWLin_20_s13_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1481), (20, 7, 1, 1481), (20, 7, 2, 1481), (20, 7, 3, 1481), (20, 7, 4, 1481),
   (20, 7, 5, 1481), (20, 7, 6, 1260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c6_pass :
    ∀ e ∈ tableRppWLin_20_s13_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1423), (20, 8, 1, 1423), (20, 8, 2, 1423), (20, 8, 3, 1423), (20, 8, 4, 1423),
   (20, 8, 5, 1423), (20, 8, 6, 1423), (20, 8, 7, 1225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c7_pass :
    ∀ e ∈ tableRppWLin_20_s13_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1345), (20, 9, 1, 1345), (20, 9, 2, 1345), (20, 9, 3, 1345), (20, 9, 4, 1345),
   (20, 9, 5, 1345), (20, 9, 6, 1345), (20, 9, 7, 1345), (20, 9, 8, 1167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c8_pass :
    ∀ e ∈ tableRppWLin_20_s13_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1251), (20, 10, 1, 1251), (20, 10, 2, 1251), (20, 10, 3, 1251), (20, 10, 4, 1251),
   (20, 10, 5, 1251), (20, 10, 6, 1251), (20, 10, 7, 1251), (20, 10, 8, 1251), (20, 10, 9, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c9_pass :
    ∀ e ∈ tableRppWLin_20_s13_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1145), (20, 11, 1, 1145), (20, 11, 2, 1145), (20, 11, 3, 1145), (20, 11, 4, 1145),
   (20, 11, 5, 1145), (20, 11, 6, 1145), (20, 11, 7, 1145), (20, 11, 8, 1145), (20, 11, 9, 1145),
   (20, 11, 10, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c10_pass :
    ∀ e ∈ tableRppWLin_20_s13_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1028), (20, 12, 1, 1028), (20, 12, 2, 1028), (20, 12, 3, 1028), (20, 12, 4, 1028),
   (20, 12, 5, 1028), (20, 12, 6, 1028), (20, 12, 7, 1028), (20, 12, 8, 1028), (20, 12, 9, 1028),
   (20, 12, 10, 1028), (20, 12, 11, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c11_pass :
    ∀ e ∈ tableRppWLin_20_s13_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 902), (20, 13, 1, 902), (20, 13, 2, 902), (20, 13, 3, 902), (20, 13, 4, 902),
   (20, 13, 5, 902), (20, 13, 6, 902), (20, 13, 7, 902), (20, 13, 8, 902), (20, 13, 9, 902),
   (20, 13, 10, 902), (20, 13, 11, 902)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c12_pass :
    ∀ e ∈ tableRppWLin_20_s13_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c13_pass :
    ∀ e ∈ tableRppWLin_20_s13_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 771), (20, 14, 1, 771), (20, 14, 2, 771), (20, 14, 3, 771), (20, 14, 4, 771),
   (20, 14, 5, 771), (20, 14, 6, 771), (20, 14, 7, 771), (20, 14, 8, 771), (20, 14, 9, 771),
   (20, 14, 10, 771), (20, 14, 11, 771)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c14_pass :
    ∀ e ∈ tableRppWLin_20_s13_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 771), (20, 14, 13, 646)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c15_pass :
    ∀ e ∈ tableRppWLin_20_s13_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 635), (20, 15, 1, 635), (20, 15, 2, 635), (20, 15, 3, 635), (20, 15, 4, 635),
   (20, 15, 5, 635), (20, 15, 6, 635), (20, 15, 7, 635), (20, 15, 8, 635), (20, 15, 9, 635),
   (20, 15, 10, 635), (20, 15, 11, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c16_pass :
    ∀ e ∈ tableRppWLin_20_s13_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 635), (20, 15, 13, 635), (20, 15, 14, 515)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c17_pass :
    ∀ e ∈ tableRppWLin_20_s13_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c17 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 498), (20, 16, 1, 498), (20, 16, 2, 498), (20, 16, 3, 498), (20, 16, 4, 498),
   (20, 16, 5, 498), (20, 16, 6, 498), (20, 16, 7, 498), (20, 16, 8, 498), (20, 16, 9, 498),
   (20, 16, 10, 498), (20, 16, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c18_pass :
    ∀ e ∈ tableRppWLin_20_s13_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c18 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 498), (20, 16, 13, 498), (20, 16, 14, 498), (20, 16, 15, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c19_pass :
    ∀ e ∈ tableRppWLin_20_s13_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c19 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 363), (20, 17, 1, 363), (20, 17, 2, 363), (20, 17, 3, 363), (20, 17, 4, 363),
   (20, 17, 5, 363), (20, 17, 6, 363), (20, 17, 7, 363), (20, 17, 8, 363), (20, 17, 9, 363),
   (20, 17, 10, 363), (20, 17, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c20_pass :
    ∀ e ∈ tableRppWLin_20_s13_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c20 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 363), (20, 17, 13, 363), (20, 17, 14, 363), (20, 17, 15, 323), (20, 17, 16, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c21_pass :
    ∀ e ∈ tableRppWLin_20_s13_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c21 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c22_pass :
    ∀ e ∈ tableRppWLin_20_s13_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c22 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s13_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 149),
   (20, 18, 17, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s13_c23_pass :
    ∀ e ∈ tableRppWLin_20_s13_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s13_c23 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [17/10, 37/20]`, `M = 256`. -/
def tableRppWLin_20_s13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s13_c0, tableRppWLin_20_s13_c1, tableRppWLin_20_s13_c2, tableRppWLin_20_s13_c3, tableRppWLin_20_s13_c4, tableRppWLin_20_s13_c5, tableRppWLin_20_s13_c6, tableRppWLin_20_s13_c7, tableRppWLin_20_s13_c8, tableRppWLin_20_s13_c9, tableRppWLin_20_s13_c10, tableRppWLin_20_s13_c11, tableRppWLin_20_s13_c12, tableRppWLin_20_s13_c13, tableRppWLin_20_s13_c14, tableRppWLin_20_s13_c15, tableRppWLin_20_s13_c16, tableRppWLin_20_s13_c17, tableRppWLin_20_s13_c18, tableRppWLin_20_s13_c19, tableRppWLin_20_s13_c20, tableRppWLin_20_s13_c21, tableRppWLin_20_s13_c22, tableRppWLin_20_s13_c23].flatten

theorem tableRppWLin_20_s13_pass :
    ∀ e ∈ tableRppWLin_20_s13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((37 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s13, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s13_c0_pass e hel
  · exact tableRppWLin_20_s13_c1_pass e hel
  · exact tableRppWLin_20_s13_c2_pass e hel
  · exact tableRppWLin_20_s13_c3_pass e hel
  · exact tableRppWLin_20_s13_c4_pass e hel
  · exact tableRppWLin_20_s13_c5_pass e hel
  · exact tableRppWLin_20_s13_c6_pass e hel
  · exact tableRppWLin_20_s13_c7_pass e hel
  · exact tableRppWLin_20_s13_c8_pass e hel
  · exact tableRppWLin_20_s13_c9_pass e hel
  · exact tableRppWLin_20_s13_c10_pass e hel
  · exact tableRppWLin_20_s13_c11_pass e hel
  · exact tableRppWLin_20_s13_c12_pass e hel
  · exact tableRppWLin_20_s13_c13_pass e hel
  · exact tableRppWLin_20_s13_c14_pass e hel
  · exact tableRppWLin_20_s13_c15_pass e hel
  · exact tableRppWLin_20_s13_c16_pass e hel
  · exact tableRppWLin_20_s13_c17_pass e hel
  · exact tableRppWLin_20_s13_c18_pass e hel
  · exact tableRppWLin_20_s13_c19_pass e hel
  · exact tableRppWLin_20_s13_c20_pass e hel
  · exact tableRppWLin_20_s13_c21_pass e hel
  · exact tableRppWLin_20_s13_c22_pass e hel
  · exact tableRppWLin_20_s13_c23_pass e hel

def tableRppWLin_20_s14_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c0_pass :
    ∀ e ∈ tableRppWLin_20_s14_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1310), (20, 2, 1, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c1_pass :
    ∀ e ∈ tableRppWLin_20_s14_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1411), (20, 3, 1, 1411), (20, 3, 2, 1054)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c2_pass :
    ∀ e ∈ tableRppWLin_20_s14_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1489), (20, 4, 1, 1489), (20, 4, 2, 1489), (20, 4, 3, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c3_pass :
    ∀ e ∈ tableRppWLin_20_s14_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1521), (20, 5, 1, 1521), (20, 5, 2, 1521), (20, 5, 3, 1521), (20, 5, 4, 1233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c4_pass :
    ∀ e ∈ tableRppWLin_20_s14_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1516), (20, 6, 1, 1516), (20, 6, 2, 1516), (20, 6, 3, 1516), (20, 6, 4, 1516),
   (20, 6, 5, 1265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c5_pass :
    ∀ e ∈ tableRppWLin_20_s14_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1481), (20, 7, 1, 1481), (20, 7, 2, 1481), (20, 7, 3, 1481), (20, 7, 4, 1481),
   (20, 7, 5, 1481), (20, 7, 6, 1260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c6_pass :
    ∀ e ∈ tableRppWLin_20_s14_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1423), (20, 8, 1, 1423), (20, 8, 2, 1423), (20, 8, 3, 1423), (20, 8, 4, 1423),
   (20, 8, 5, 1423), (20, 8, 6, 1423), (20, 8, 7, 1225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c7_pass :
    ∀ e ∈ tableRppWLin_20_s14_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1345), (20, 9, 1, 1345), (20, 9, 2, 1345), (20, 9, 3, 1345), (20, 9, 4, 1345),
   (20, 9, 5, 1345), (20, 9, 6, 1345), (20, 9, 7, 1345), (20, 9, 8, 1167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c8_pass :
    ∀ e ∈ tableRppWLin_20_s14_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1251), (20, 10, 1, 1251), (20, 10, 2, 1251), (20, 10, 3, 1251), (20, 10, 4, 1251),
   (20, 10, 5, 1251), (20, 10, 6, 1251), (20, 10, 7, 1251), (20, 10, 8, 1251), (20, 10, 9, 1089)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c9_pass :
    ∀ e ∈ tableRppWLin_20_s14_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1144), (20, 11, 1, 1144), (20, 11, 2, 1144), (20, 11, 3, 1144), (20, 11, 4, 1144),
   (20, 11, 5, 1144), (20, 11, 6, 1144), (20, 11, 7, 1144), (20, 11, 8, 1144), (20, 11, 9, 1144),
   (20, 11, 10, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c10_pass :
    ∀ e ∈ tableRppWLin_20_s14_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1027), (20, 12, 1, 1027), (20, 12, 2, 1027), (20, 12, 3, 1027), (20, 12, 4, 1027),
   (20, 12, 5, 1027), (20, 12, 6, 1027), (20, 12, 7, 1027), (20, 12, 8, 1027), (20, 12, 9, 1027),
   (20, 12, 10, 1027), (20, 12, 11, 888)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c11_pass :
    ∀ e ∈ tableRppWLin_20_s14_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 902), (20, 13, 1, 902), (20, 13, 2, 902), (20, 13, 3, 902), (20, 13, 4, 902),
   (20, 13, 5, 902), (20, 13, 6, 902), (20, 13, 7, 902), (20, 13, 8, 902), (20, 13, 9, 902),
   (20, 13, 10, 902), (20, 13, 11, 902)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c12_pass :
    ∀ e ∈ tableRppWLin_20_s14_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 771)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c13_pass :
    ∀ e ∈ tableRppWLin_20_s14_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 770), (20, 14, 1, 770), (20, 14, 2, 770), (20, 14, 3, 770), (20, 14, 4, 770),
   (20, 14, 5, 770), (20, 14, 6, 770), (20, 14, 7, 770), (20, 14, 8, 770), (20, 14, 9, 770),
   (20, 14, 10, 770), (20, 14, 11, 770)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c14_pass :
    ∀ e ∈ tableRppWLin_20_s14_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 770), (20, 14, 13, 646)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c15_pass :
    ∀ e ∈ tableRppWLin_20_s14_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 635), (20, 15, 1, 635), (20, 15, 2, 635), (20, 15, 3, 635), (20, 15, 4, 635),
   (20, 15, 5, 635), (20, 15, 6, 635), (20, 15, 7, 635), (20, 15, 8, 635), (20, 15, 9, 635),
   (20, 15, 10, 635), (20, 15, 11, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c16_pass :
    ∀ e ∈ tableRppWLin_20_s14_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 635), (20, 15, 13, 635), (20, 15, 14, 514)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c17_pass :
    ∀ e ∈ tableRppWLin_20_s14_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 498), (20, 16, 1, 498), (20, 16, 2, 498), (20, 16, 3, 498), (20, 16, 4, 498),
   (20, 16, 5, 498), (20, 16, 6, 498), (20, 16, 7, 498), (20, 16, 8, 498), (20, 16, 9, 498),
   (20, 16, 10, 498), (20, 16, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c18_pass :
    ∀ e ∈ tableRppWLin_20_s14_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 498), (20, 16, 13, 498), (20, 16, 14, 498), (20, 16, 15, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c19_pass :
    ∀ e ∈ tableRppWLin_20_s14_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 363), (20, 17, 1, 363), (20, 17, 2, 363), (20, 17, 3, 363), (20, 17, 4, 363),
   (20, 17, 5, 363), (20, 17, 6, 363), (20, 17, 7, 363), (20, 17, 8, 363), (20, 17, 9, 363),
   (20, 17, 10, 363), (20, 17, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c20_pass :
    ∀ e ∈ tableRppWLin_20_s14_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c20 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 363), (20, 17, 13, 363), (20, 17, 14, 363), (20, 17, 15, 322), (20, 17, 16, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c21_pass :
    ∀ e ∈ tableRppWLin_20_s14_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c21 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c22_pass :
    ∀ e ∈ tableRppWLin_20_s14_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c22 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s14_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 148),
   (20, 18, 17, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s14_c23_pass :
    ∀ e ∈ tableRppWLin_20_s14_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s14_c23 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [9/5, 39/20]`, `M = 256`. -/
def tableRppWLin_20_s14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s14_c0, tableRppWLin_20_s14_c1, tableRppWLin_20_s14_c2, tableRppWLin_20_s14_c3, tableRppWLin_20_s14_c4, tableRppWLin_20_s14_c5, tableRppWLin_20_s14_c6, tableRppWLin_20_s14_c7, tableRppWLin_20_s14_c8, tableRppWLin_20_s14_c9, tableRppWLin_20_s14_c10, tableRppWLin_20_s14_c11, tableRppWLin_20_s14_c12, tableRppWLin_20_s14_c13, tableRppWLin_20_s14_c14, tableRppWLin_20_s14_c15, tableRppWLin_20_s14_c16, tableRppWLin_20_s14_c17, tableRppWLin_20_s14_c18, tableRppWLin_20_s14_c19, tableRppWLin_20_s14_c20, tableRppWLin_20_s14_c21, tableRppWLin_20_s14_c22, tableRppWLin_20_s14_c23].flatten

theorem tableRppWLin_20_s14_pass :
    ∀ e ∈ tableRppWLin_20_s14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s14, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s14_c0_pass e hel
  · exact tableRppWLin_20_s14_c1_pass e hel
  · exact tableRppWLin_20_s14_c2_pass e hel
  · exact tableRppWLin_20_s14_c3_pass e hel
  · exact tableRppWLin_20_s14_c4_pass e hel
  · exact tableRppWLin_20_s14_c5_pass e hel
  · exact tableRppWLin_20_s14_c6_pass e hel
  · exact tableRppWLin_20_s14_c7_pass e hel
  · exact tableRppWLin_20_s14_c8_pass e hel
  · exact tableRppWLin_20_s14_c9_pass e hel
  · exact tableRppWLin_20_s14_c10_pass e hel
  · exact tableRppWLin_20_s14_c11_pass e hel
  · exact tableRppWLin_20_s14_c12_pass e hel
  · exact tableRppWLin_20_s14_c13_pass e hel
  · exact tableRppWLin_20_s14_c14_pass e hel
  · exact tableRppWLin_20_s14_c15_pass e hel
  · exact tableRppWLin_20_s14_c16_pass e hel
  · exact tableRppWLin_20_s14_c17_pass e hel
  · exact tableRppWLin_20_s14_c18_pass e hel
  · exact tableRppWLin_20_s14_c19_pass e hel
  · exact tableRppWLin_20_s14_c20_pass e hel
  · exact tableRppWLin_20_s14_c21_pass e hel
  · exact tableRppWLin_20_s14_c22_pass e hel
  · exact tableRppWLin_20_s14_c23_pass e hel

def tableRppWLin_20_s15_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c0_pass :
    ∀ e ∈ tableRppWLin_20_s15_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1314), (20, 2, 1, 940)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c1_pass :
    ∀ e ∈ tableRppWLin_20_s15_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1410), (20, 3, 1, 1410), (20, 3, 2, 1058)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c2_pass :
    ∀ e ∈ tableRppWLin_20_s15_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1488), (20, 4, 1, 1488), (20, 4, 2, 1488), (20, 4, 3, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c3_pass :
    ∀ e ∈ tableRppWLin_20_s15_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1519), (20, 5, 1, 1519), (20, 5, 2, 1519), (20, 5, 3, 1519), (20, 5, 4, 1232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c4_pass :
    ∀ e ∈ tableRppWLin_20_s15_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1514), (20, 6, 1, 1514), (20, 6, 2, 1514), (20, 6, 3, 1514), (20, 6, 4, 1514),
   (20, 6, 5, 1263)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c5_pass :
    ∀ e ∈ tableRppWLin_20_s15_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1479), (20, 7, 1, 1479), (20, 7, 2, 1479), (20, 7, 3, 1479), (20, 7, 4, 1479),
   (20, 7, 5, 1479), (20, 7, 6, 1258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c6_pass :
    ∀ e ∈ tableRppWLin_20_s15_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1421), (20, 8, 1, 1421), (20, 8, 2, 1421), (20, 8, 3, 1421), (20, 8, 4, 1421),
   (20, 8, 5, 1421), (20, 8, 6, 1421), (20, 8, 7, 1223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c7_pass :
    ∀ e ∈ tableRppWLin_20_s15_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1343), (20, 9, 1, 1343), (20, 9, 2, 1343), (20, 9, 3, 1343), (20, 9, 4, 1343),
   (20, 9, 5, 1343), (20, 9, 6, 1343), (20, 9, 7, 1343), (20, 9, 8, 1165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c8_pass :
    ∀ e ∈ tableRppWLin_20_s15_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1249), (20, 10, 1, 1249), (20, 10, 2, 1249), (20, 10, 3, 1249), (20, 10, 4, 1249),
   (20, 10, 5, 1249), (20, 10, 6, 1249), (20, 10, 7, 1249), (20, 10, 8, 1249), (20, 10, 9, 1087)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c9_pass :
    ∀ e ∈ tableRppWLin_20_s15_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1142), (20, 11, 1, 1142), (20, 11, 2, 1142), (20, 11, 3, 1142), (20, 11, 4, 1142),
   (20, 11, 5, 1142), (20, 11, 6, 1142), (20, 11, 7, 1142), (20, 11, 8, 1142), (20, 11, 9, 1142),
   (20, 11, 10, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c10_pass :
    ∀ e ∈ tableRppWLin_20_s15_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1025), (20, 12, 1, 1025), (20, 12, 2, 1025), (20, 12, 3, 1025), (20, 12, 4, 1025),
   (20, 12, 5, 1025), (20, 12, 6, 1025), (20, 12, 7, 1025), (20, 12, 8, 1025), (20, 12, 9, 1025),
   (20, 12, 10, 1025), (20, 12, 11, 886)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c11_pass :
    ∀ e ∈ tableRppWLin_20_s15_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 900), (20, 13, 1, 900), (20, 13, 2, 900), (20, 13, 3, 900), (20, 13, 4, 900),
   (20, 13, 5, 900), (20, 13, 6, 900), (20, 13, 7, 900), (20, 13, 8, 900), (20, 13, 9, 900),
   (20, 13, 10, 900), (20, 13, 11, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c12_pass :
    ∀ e ∈ tableRppWLin_20_s15_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 769)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c13_pass :
    ∀ e ∈ tableRppWLin_20_s15_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 768), (20, 14, 1, 768), (20, 14, 2, 768), (20, 14, 3, 768), (20, 14, 4, 768),
   (20, 14, 5, 768), (20, 14, 6, 768), (20, 14, 7, 768), (20, 14, 8, 768), (20, 14, 9, 768),
   (20, 14, 10, 768), (20, 14, 11, 768)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c14_pass :
    ∀ e ∈ tableRppWLin_20_s15_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 768), (20, 14, 13, 644)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c15_pass :
    ∀ e ∈ tableRppWLin_20_s15_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 632), (20, 15, 1, 632), (20, 15, 2, 632), (20, 15, 3, 632), (20, 15, 4, 632),
   (20, 15, 5, 632), (20, 15, 6, 632), (20, 15, 7, 632), (20, 15, 8, 632), (20, 15, 9, 632),
   (20, 15, 10, 632), (20, 15, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c16_pass :
    ∀ e ∈ tableRppWLin_20_s15_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 632), (20, 15, 13, 632), (20, 15, 14, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c17_pass :
    ∀ e ∈ tableRppWLin_20_s15_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c17 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 495), (20, 16, 1, 495), (20, 16, 2, 495), (20, 16, 3, 495), (20, 16, 4, 495),
   (20, 16, 5, 495), (20, 16, 6, 495), (20, 16, 7, 495), (20, 16, 8, 495), (20, 16, 9, 495),
   (20, 16, 10, 495), (20, 16, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c18_pass :
    ∀ e ∈ tableRppWLin_20_s15_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c18 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 495), (20, 16, 13, 495), (20, 16, 14, 495), (20, 16, 15, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c19_pass :
    ∀ e ∈ tableRppWLin_20_s15_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c19 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 360), (20, 17, 1, 360), (20, 17, 2, 360), (20, 17, 3, 360), (20, 17, 4, 360),
   (20, 17, 5, 360), (20, 17, 6, 360), (20, 17, 7, 360), (20, 17, 8, 360), (20, 17, 9, 360),
   (20, 17, 10, 360), (20, 17, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c20_pass :
    ∀ e ∈ tableRppWLin_20_s15_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c20 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 360), (20, 17, 13, 360), (20, 17, 14, 360), (20, 17, 15, 319), (20, 17, 16, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c21_pass :
    ∀ e ∈ tableRppWLin_20_s15_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c21 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c22_pass :
    ∀ e ∈ tableRppWLin_20_s15_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c22 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s15_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 166), (20, 18, 16, 145),
   (20, 18, 17, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s15_c23_pass :
    ∀ e ∈ tableRppWLin_20_s15_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s15_c23 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [37/20, 23/10]`, `M = 256`. -/
def tableRppWLin_20_s15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s15_c0, tableRppWLin_20_s15_c1, tableRppWLin_20_s15_c2, tableRppWLin_20_s15_c3, tableRppWLin_20_s15_c4, tableRppWLin_20_s15_c5, tableRppWLin_20_s15_c6, tableRppWLin_20_s15_c7, tableRppWLin_20_s15_c8, tableRppWLin_20_s15_c9, tableRppWLin_20_s15_c10, tableRppWLin_20_s15_c11, tableRppWLin_20_s15_c12, tableRppWLin_20_s15_c13, tableRppWLin_20_s15_c14, tableRppWLin_20_s15_c15, tableRppWLin_20_s15_c16, tableRppWLin_20_s15_c17, tableRppWLin_20_s15_c18, tableRppWLin_20_s15_c19, tableRppWLin_20_s15_c20, tableRppWLin_20_s15_c21, tableRppWLin_20_s15_c22, tableRppWLin_20_s15_c23].flatten

theorem tableRppWLin_20_s15_pass :
    ∀ e ∈ tableRppWLin_20_s15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((23 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_20_s15, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s15_c0_pass e hel
  · exact tableRppWLin_20_s15_c1_pass e hel
  · exact tableRppWLin_20_s15_c2_pass e hel
  · exact tableRppWLin_20_s15_c3_pass e hel
  · exact tableRppWLin_20_s15_c4_pass e hel
  · exact tableRppWLin_20_s15_c5_pass e hel
  · exact tableRppWLin_20_s15_c6_pass e hel
  · exact tableRppWLin_20_s15_c7_pass e hel
  · exact tableRppWLin_20_s15_c8_pass e hel
  · exact tableRppWLin_20_s15_c9_pass e hel
  · exact tableRppWLin_20_s15_c10_pass e hel
  · exact tableRppWLin_20_s15_c11_pass e hel
  · exact tableRppWLin_20_s15_c12_pass e hel
  · exact tableRppWLin_20_s15_c13_pass e hel
  · exact tableRppWLin_20_s15_c14_pass e hel
  · exact tableRppWLin_20_s15_c15_pass e hel
  · exact tableRppWLin_20_s15_c16_pass e hel
  · exact tableRppWLin_20_s15_c17_pass e hel
  · exact tableRppWLin_20_s15_c18_pass e hel
  · exact tableRppWLin_20_s15_c19_pass e hel
  · exact tableRppWLin_20_s15_c20_pass e hel
  · exact tableRppWLin_20_s15_c21_pass e hel
  · exact tableRppWLin_20_s15_c22_pass e hel
  · exact tableRppWLin_20_s15_c23_pass e hel

def tableRppWLin_20_s16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c0_pass :
    ∀ e ∈ tableRppWLin_20_s16_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1324), (20, 2, 1, 945)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c1_pass :
    ∀ e ∈ tableRppWLin_20_s16_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1411), (20, 3, 1, 1411), (20, 3, 2, 1068)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c2_pass :
    ∀ e ∈ tableRppWLin_20_s16_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1489), (20, 4, 1, 1489), (20, 4, 2, 1489), (20, 4, 3, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c3_pass :
    ∀ e ∈ tableRppWLin_20_s16_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1520), (20, 5, 1, 1520), (20, 5, 2, 1520), (20, 5, 3, 1520), (20, 5, 4, 1233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c4_pass :
    ∀ e ∈ tableRppWLin_20_s16_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1515), (20, 6, 1, 1515), (20, 6, 2, 1515), (20, 6, 3, 1515), (20, 6, 4, 1515),
   (20, 6, 5, 1264)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c5_pass :
    ∀ e ∈ tableRppWLin_20_s16_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1480), (20, 7, 1, 1480), (20, 7, 2, 1480), (20, 7, 3, 1480), (20, 7, 4, 1480),
   (20, 7, 5, 1480), (20, 7, 6, 1259)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c6_pass :
    ∀ e ∈ tableRppWLin_20_s16_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1422), (20, 8, 1, 1422), (20, 8, 2, 1422), (20, 8, 3, 1422), (20, 8, 4, 1422),
   (20, 8, 5, 1422), (20, 8, 6, 1422), (20, 8, 7, 1224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c7_pass :
    ∀ e ∈ tableRppWLin_20_s16_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1344), (20, 9, 1, 1344), (20, 9, 2, 1344), (20, 9, 3, 1344), (20, 9, 4, 1344),
   (20, 9, 5, 1344), (20, 9, 6, 1344), (20, 9, 7, 1344), (20, 9, 8, 1166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c8_pass :
    ∀ e ∈ tableRppWLin_20_s16_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1250), (20, 10, 1, 1250), (20, 10, 2, 1250), (20, 10, 3, 1250), (20, 10, 4, 1250),
   (20, 10, 5, 1250), (20, 10, 6, 1250), (20, 10, 7, 1250), (20, 10, 8, 1250), (20, 10, 9, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c9_pass :
    ∀ e ∈ tableRppWLin_20_s16_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1143), (20, 11, 1, 1143), (20, 11, 2, 1143), (20, 11, 3, 1143), (20, 11, 4, 1143),
   (20, 11, 5, 1143), (20, 11, 6, 1143), (20, 11, 7, 1143), (20, 11, 8, 1143), (20, 11, 9, 1143),
   (20, 11, 10, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c10_pass :
    ∀ e ∈ tableRppWLin_20_s16_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1026), (20, 12, 1, 1026), (20, 12, 2, 1026), (20, 12, 3, 1026), (20, 12, 4, 1026),
   (20, 12, 5, 1026), (20, 12, 6, 1026), (20, 12, 7, 1026), (20, 12, 8, 1026), (20, 12, 9, 1026),
   (20, 12, 10, 1026), (20, 12, 11, 887)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c11_pass :
    ∀ e ∈ tableRppWLin_20_s16_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 901), (20, 13, 1, 901), (20, 13, 2, 901), (20, 13, 3, 901), (20, 13, 4, 901),
   (20, 13, 5, 901), (20, 13, 6, 901), (20, 13, 7, 901), (20, 13, 8, 901), (20, 13, 9, 901),
   (20, 13, 10, 901), (20, 13, 11, 901)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c12_pass :
    ∀ e ∈ tableRppWLin_20_s16_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 770)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c13_pass :
    ∀ e ∈ tableRppWLin_20_s16_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 769), (20, 14, 1, 769), (20, 14, 2, 769), (20, 14, 3, 769), (20, 14, 4, 769),
   (20, 14, 5, 769), (20, 14, 6, 769), (20, 14, 7, 769), (20, 14, 8, 769), (20, 14, 9, 769),
   (20, 14, 10, 769), (20, 14, 11, 769)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c14_pass :
    ∀ e ∈ tableRppWLin_20_s16_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 769), (20, 14, 13, 645)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c15_pass :
    ∀ e ∈ tableRppWLin_20_s16_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 634), (20, 15, 1, 634), (20, 15, 2, 634), (20, 15, 3, 634), (20, 15, 4, 634),
   (20, 15, 5, 634), (20, 15, 6, 634), (20, 15, 7, 634), (20, 15, 8, 634), (20, 15, 9, 634),
   (20, 15, 10, 634), (20, 15, 11, 634)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c16_pass :
    ∀ e ∈ tableRppWLin_20_s16_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 634), (20, 15, 13, 634), (20, 15, 14, 513)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c17_pass :
    ∀ e ∈ tableRppWLin_20_s16_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c17 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 497), (20, 16, 1, 497), (20, 16, 2, 497), (20, 16, 3, 497), (20, 16, 4, 497),
   (20, 16, 5, 497), (20, 16, 6, 497), (20, 16, 7, 497), (20, 16, 8, 497), (20, 16, 9, 497),
   (20, 16, 10, 497), (20, 16, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c18_pass :
    ∀ e ∈ tableRppWLin_20_s16_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c18 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 497), (20, 16, 13, 497), (20, 16, 14, 497), (20, 16, 15, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c19_pass :
    ∀ e ∈ tableRppWLin_20_s16_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c19 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 361), (20, 17, 1, 361), (20, 17, 2, 361), (20, 17, 3, 361), (20, 17, 4, 361),
   (20, 17, 5, 361), (20, 17, 6, 361), (20, 17, 7, 361), (20, 17, 8, 361), (20, 17, 9, 361),
   (20, 17, 10, 361), (20, 17, 11, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c20_pass :
    ∀ e ∈ tableRppWLin_20_s16_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c20 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 361), (20, 17, 13, 361), (20, 17, 14, 361), (20, 17, 15, 321), (20, 17, 16, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c21_pass :
    ∀ e ∈ tableRppWLin_20_s16_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c21 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c22_pass :
    ∀ e ∈ tableRppWLin_20_s16_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c22 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_20_s16_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 167), (20, 18, 16, 147),
   (20, 18, 17, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s16_c23_pass :
    ∀ e ∈ tableRppWLin_20_s16_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s16_c23 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [39/20, 21/10]`, `M = 256`. -/
def tableRppWLin_20_s16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s16_c0, tableRppWLin_20_s16_c1, tableRppWLin_20_s16_c2, tableRppWLin_20_s16_c3, tableRppWLin_20_s16_c4, tableRppWLin_20_s16_c5, tableRppWLin_20_s16_c6, tableRppWLin_20_s16_c7, tableRppWLin_20_s16_c8, tableRppWLin_20_s16_c9, tableRppWLin_20_s16_c10, tableRppWLin_20_s16_c11, tableRppWLin_20_s16_c12, tableRppWLin_20_s16_c13, tableRppWLin_20_s16_c14, tableRppWLin_20_s16_c15, tableRppWLin_20_s16_c16, tableRppWLin_20_s16_c17, tableRppWLin_20_s16_c18, tableRppWLin_20_s16_c19, tableRppWLin_20_s16_c20, tableRppWLin_20_s16_c21, tableRppWLin_20_s16_c22, tableRppWLin_20_s16_c23].flatten

theorem tableRppWLin_20_s16_pass :
    ∀ e ∈ tableRppWLin_20_s16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_20_s16, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s16_c0_pass e hel
  · exact tableRppWLin_20_s16_c1_pass e hel
  · exact tableRppWLin_20_s16_c2_pass e hel
  · exact tableRppWLin_20_s16_c3_pass e hel
  · exact tableRppWLin_20_s16_c4_pass e hel
  · exact tableRppWLin_20_s16_c5_pass e hel
  · exact tableRppWLin_20_s16_c6_pass e hel
  · exact tableRppWLin_20_s16_c7_pass e hel
  · exact tableRppWLin_20_s16_c8_pass e hel
  · exact tableRppWLin_20_s16_c9_pass e hel
  · exact tableRppWLin_20_s16_c10_pass e hel
  · exact tableRppWLin_20_s16_c11_pass e hel
  · exact tableRppWLin_20_s16_c12_pass e hel
  · exact tableRppWLin_20_s16_c13_pass e hel
  · exact tableRppWLin_20_s16_c14_pass e hel
  · exact tableRppWLin_20_s16_c15_pass e hel
  · exact tableRppWLin_20_s16_c16_pass e hel
  · exact tableRppWLin_20_s16_c17_pass e hel
  · exact tableRppWLin_20_s16_c18_pass e hel
  · exact tableRppWLin_20_s16_c19_pass e hel
  · exact tableRppWLin_20_s16_c20_pass e hel
  · exact tableRppWLin_20_s16_c21_pass e hel
  · exact tableRppWLin_20_s16_c22_pass e hel
  · exact tableRppWLin_20_s16_c23_pass e hel

def tableRppWLin_20_s17_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c0_pass :
    ∀ e ∈ tableRppWLin_20_s17_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1336), (20, 2, 1, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c1_pass :
    ∀ e ∈ tableRppWLin_20_s17_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1410), (20, 3, 1, 1410), (20, 3, 2, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c2_pass :
    ∀ e ∈ tableRppWLin_20_s17_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1488), (20, 4, 1, 1488), (20, 4, 2, 1488), (20, 4, 3, 1154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c3_pass :
    ∀ e ∈ tableRppWLin_20_s17_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1519), (20, 5, 1, 1519), (20, 5, 2, 1519), (20, 5, 3, 1519), (20, 5, 4, 1232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c4_pass :
    ∀ e ∈ tableRppWLin_20_s17_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1514), (20, 6, 1, 1514), (20, 6, 2, 1514), (20, 6, 3, 1514), (20, 6, 4, 1514),
   (20, 6, 5, 1263)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c5_pass :
    ∀ e ∈ tableRppWLin_20_s17_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1479), (20, 7, 1, 1479), (20, 7, 2, 1479), (20, 7, 3, 1479), (20, 7, 4, 1479),
   (20, 7, 5, 1479), (20, 7, 6, 1258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c6_pass :
    ∀ e ∈ tableRppWLin_20_s17_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1421), (20, 8, 1, 1421), (20, 8, 2, 1421), (20, 8, 3, 1421), (20, 8, 4, 1421),
   (20, 8, 5, 1421), (20, 8, 6, 1421), (20, 8, 7, 1223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c7_pass :
    ∀ e ∈ tableRppWLin_20_s17_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1343), (20, 9, 1, 1343), (20, 9, 2, 1343), (20, 9, 3, 1343), (20, 9, 4, 1343),
   (20, 9, 5, 1343), (20, 9, 6, 1343), (20, 9, 7, 1343), (20, 9, 8, 1165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c8_pass :
    ∀ e ∈ tableRppWLin_20_s17_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1249), (20, 10, 1, 1249), (20, 10, 2, 1249), (20, 10, 3, 1249), (20, 10, 4, 1249),
   (20, 10, 5, 1249), (20, 10, 6, 1249), (20, 10, 7, 1249), (20, 10, 8, 1249), (20, 10, 9, 1087)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c9_pass :
    ∀ e ∈ tableRppWLin_20_s17_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1142), (20, 11, 1, 1142), (20, 11, 2, 1142), (20, 11, 3, 1142), (20, 11, 4, 1142),
   (20, 11, 5, 1142), (20, 11, 6, 1142), (20, 11, 7, 1142), (20, 11, 8, 1142), (20, 11, 9, 1142),
   (20, 11, 10, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c10_pass :
    ∀ e ∈ tableRppWLin_20_s17_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1025), (20, 12, 1, 1025), (20, 12, 2, 1025), (20, 12, 3, 1025), (20, 12, 4, 1025),
   (20, 12, 5, 1025), (20, 12, 6, 1025), (20, 12, 7, 1025), (20, 12, 8, 1025), (20, 12, 9, 1025),
   (20, 12, 10, 1025), (20, 12, 11, 886)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c11_pass :
    ∀ e ∈ tableRppWLin_20_s17_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c11 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 899), (20, 13, 1, 899), (20, 13, 2, 899), (20, 13, 3, 899), (20, 13, 4, 899),
   (20, 13, 5, 899), (20, 13, 6, 899), (20, 13, 7, 899), (20, 13, 8, 899), (20, 13, 9, 899),
   (20, 13, 10, 899), (20, 13, 11, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c12_pass :
    ∀ e ∈ tableRppWLin_20_s17_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c12 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 769)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c13_pass :
    ∀ e ∈ tableRppWLin_20_s17_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c13 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 768), (20, 14, 1, 768), (20, 14, 2, 768), (20, 14, 3, 768), (20, 14, 4, 768),
   (20, 14, 5, 768), (20, 14, 6, 768), (20, 14, 7, 768), (20, 14, 8, 768), (20, 14, 9, 768),
   (20, 14, 10, 768), (20, 14, 11, 768)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c14_pass :
    ∀ e ∈ tableRppWLin_20_s17_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c14 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 768), (20, 14, 13, 643)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c15_pass :
    ∀ e ∈ tableRppWLin_20_s17_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c15 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 632), (20, 15, 1, 632), (20, 15, 2, 632), (20, 15, 3, 632), (20, 15, 4, 632),
   (20, 15, 5, 632), (20, 15, 6, 632), (20, 15, 7, 632), (20, 15, 8, 632), (20, 15, 9, 632),
   (20, 15, 10, 632), (20, 15, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c16_pass :
    ∀ e ∈ tableRppWLin_20_s17_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c16 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 632), (20, 15, 13, 632), (20, 15, 14, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c17_pass :
    ∀ e ∈ tableRppWLin_20_s17_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c17 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 495), (20, 16, 1, 495), (20, 16, 2, 495), (20, 16, 3, 495), (20, 16, 4, 495),
   (20, 16, 5, 495), (20, 16, 6, 495), (20, 16, 7, 495), (20, 16, 8, 495), (20, 16, 9, 495),
   (20, 16, 10, 495), (20, 16, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c18_pass :
    ∀ e ∈ tableRppWLin_20_s17_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c18 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 495), (20, 16, 13, 495), (20, 16, 14, 495), (20, 16, 15, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c19_pass :
    ∀ e ∈ tableRppWLin_20_s17_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c19 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 359), (20, 17, 1, 359), (20, 17, 2, 359), (20, 17, 3, 359), (20, 17, 4, 359),
   (20, 17, 5, 359), (20, 17, 6, 359), (20, 17, 7, 359), (20, 17, 8, 359), (20, 17, 9, 359),
   (20, 17, 10, 359), (20, 17, 11, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c20_pass :
    ∀ e ∈ tableRppWLin_20_s17_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c20 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 359), (20, 17, 13, 359), (20, 17, 14, 359), (20, 17, 15, 319), (20, 17, 16, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c21_pass :
    ∀ e ∈ tableRppWLin_20_s17_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c21 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c22_pass :
    ∀ e ∈ tableRppWLin_20_s17_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c22 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

def tableRppWLin_20_s17_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 166), (20, 18, 16, 145),
   (20, 18, 17, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s17_c23_pass :
    ∀ e ∈ tableRppWLin_20_s17_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s17_c23 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [21/10, 47/20]`, `M = 256`. -/
def tableRppWLin_20_s17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s17_c0, tableRppWLin_20_s17_c1, tableRppWLin_20_s17_c2, tableRppWLin_20_s17_c3, tableRppWLin_20_s17_c4, tableRppWLin_20_s17_c5, tableRppWLin_20_s17_c6, tableRppWLin_20_s17_c7, tableRppWLin_20_s17_c8, tableRppWLin_20_s17_c9, tableRppWLin_20_s17_c10, tableRppWLin_20_s17_c11, tableRppWLin_20_s17_c12, tableRppWLin_20_s17_c13, tableRppWLin_20_s17_c14, tableRppWLin_20_s17_c15, tableRppWLin_20_s17_c16, tableRppWLin_20_s17_c17, tableRppWLin_20_s17_c18, tableRppWLin_20_s17_c19, tableRppWLin_20_s17_c20, tableRppWLin_20_s17_c21, tableRppWLin_20_s17_c22, tableRppWLin_20_s17_c23].flatten

theorem tableRppWLin_20_s17_pass :
    ∀ e ∈ tableRppWLin_20_s17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((47 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_20_s17, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s17_c0_pass e hel
  · exact tableRppWLin_20_s17_c1_pass e hel
  · exact tableRppWLin_20_s17_c2_pass e hel
  · exact tableRppWLin_20_s17_c3_pass e hel
  · exact tableRppWLin_20_s17_c4_pass e hel
  · exact tableRppWLin_20_s17_c5_pass e hel
  · exact tableRppWLin_20_s17_c6_pass e hel
  · exact tableRppWLin_20_s17_c7_pass e hel
  · exact tableRppWLin_20_s17_c8_pass e hel
  · exact tableRppWLin_20_s17_c9_pass e hel
  · exact tableRppWLin_20_s17_c10_pass e hel
  · exact tableRppWLin_20_s17_c11_pass e hel
  · exact tableRppWLin_20_s17_c12_pass e hel
  · exact tableRppWLin_20_s17_c13_pass e hel
  · exact tableRppWLin_20_s17_c14_pass e hel
  · exact tableRppWLin_20_s17_c15_pass e hel
  · exact tableRppWLin_20_s17_c16_pass e hel
  · exact tableRppWLin_20_s17_c17_pass e hel
  · exact tableRppWLin_20_s17_c18_pass e hel
  · exact tableRppWLin_20_s17_c19_pass e hel
  · exact tableRppWLin_20_s17_c20_pass e hel
  · exact tableRppWLin_20_s17_c21_pass e hel
  · exact tableRppWLin_20_s17_c22_pass e hel
  · exact tableRppWLin_20_s17_c23_pass e hel

def tableRppWLin_20_s18_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c0_pass :
    ∀ e ∈ tableRppWLin_20_s18_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1352), (20, 2, 1, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c1_pass :
    ∀ e ∈ tableRppWLin_20_s18_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1416), (20, 3, 1, 1416), (20, 3, 2, 1096)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c2_pass :
    ∀ e ∈ tableRppWLin_20_s18_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1486), (20, 4, 1, 1486), (20, 4, 2, 1486), (20, 4, 3, 1160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c3_pass :
    ∀ e ∈ tableRppWLin_20_s18_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1515), (20, 5, 1, 1515), (20, 5, 2, 1515), (20, 5, 3, 1515), (20, 5, 4, 1230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c4_pass :
    ∀ e ∈ tableRppWLin_20_s18_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1509), (20, 6, 1, 1509), (20, 6, 2, 1509), (20, 6, 3, 1509), (20, 6, 4, 1509),
   (20, 6, 5, 1259)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c5_pass :
    ∀ e ∈ tableRppWLin_20_s18_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1474), (20, 7, 1, 1474), (20, 7, 2, 1474), (20, 7, 3, 1474), (20, 7, 4, 1474),
   (20, 7, 5, 1474), (20, 7, 6, 1253)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c6_pass :
    ∀ e ∈ tableRppWLin_20_s18_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1415), (20, 8, 1, 1415), (20, 8, 2, 1415), (20, 8, 3, 1415), (20, 8, 4, 1415),
   (20, 8, 5, 1415), (20, 8, 6, 1415), (20, 8, 7, 1218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c7_pass :
    ∀ e ∈ tableRppWLin_20_s18_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1337), (20, 9, 1, 1337), (20, 9, 2, 1337), (20, 9, 3, 1337), (20, 9, 4, 1337),
   (20, 9, 5, 1337), (20, 9, 6, 1337), (20, 9, 7, 1337), (20, 9, 8, 1159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c8_pass :
    ∀ e ∈ tableRppWLin_20_s18_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1243), (20, 10, 1, 1243), (20, 10, 2, 1243), (20, 10, 3, 1243), (20, 10, 4, 1243),
   (20, 10, 5, 1243), (20, 10, 6, 1243), (20, 10, 7, 1243), (20, 10, 8, 1243), (20, 10, 9, 1081)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c9_pass :
    ∀ e ∈ tableRppWLin_20_s18_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1136), (20, 11, 1, 1136), (20, 11, 2, 1136), (20, 11, 3, 1136), (20, 11, 4, 1136),
   (20, 11, 5, 1136), (20, 11, 6, 1136), (20, 11, 7, 1136), (20, 11, 8, 1136), (20, 11, 9, 1136),
   (20, 11, 10, 987)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c10_pass :
    ∀ e ∈ tableRppWLin_20_s18_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1019), (20, 12, 1, 1019), (20, 12, 2, 1019), (20, 12, 3, 1019), (20, 12, 4, 1019),
   (20, 12, 5, 1019), (20, 12, 6, 1019), (20, 12, 7, 1019), (20, 12, 8, 1019), (20, 12, 9, 1019),
   (20, 12, 10, 1019), (20, 12, 11, 880)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c11_pass :
    ∀ e ∈ tableRppWLin_20_s18_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 893), (20, 13, 1, 893), (20, 13, 2, 893), (20, 13, 3, 893), (20, 13, 4, 893),
   (20, 13, 5, 893), (20, 13, 6, 893), (20, 13, 7, 893), (20, 13, 8, 893), (20, 13, 9, 893),
   (20, 13, 10, 893), (20, 13, 11, 893)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c12_pass :
    ∀ e ∈ tableRppWLin_20_s18_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 763)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c13_pass :
    ∀ e ∈ tableRppWLin_20_s18_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 761), (20, 14, 1, 761), (20, 14, 2, 761), (20, 14, 3, 761), (20, 14, 4, 761),
   (20, 14, 5, 761), (20, 14, 6, 761), (20, 14, 7, 761), (20, 14, 8, 761), (20, 14, 9, 761),
   (20, 14, 10, 761), (20, 14, 11, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c14_pass :
    ∀ e ∈ tableRppWLin_20_s18_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 761), (20, 14, 13, 637)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c15_pass :
    ∀ e ∈ tableRppWLin_20_s18_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 624), (20, 15, 1, 624), (20, 15, 2, 624), (20, 15, 3, 624), (20, 15, 4, 624),
   (20, 15, 5, 624), (20, 15, 6, 624), (20, 15, 7, 624), (20, 15, 8, 624), (20, 15, 9, 624),
   (20, 15, 10, 624), (20, 15, 11, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c16_pass :
    ∀ e ∈ tableRppWLin_20_s18_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 624), (20, 15, 13, 624), (20, 15, 14, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c17_pass :
    ∀ e ∈ tableRppWLin_20_s18_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 486), (20, 16, 1, 486), (20, 16, 2, 486), (20, 16, 3, 486), (20, 16, 4, 486),
   (20, 16, 5, 486), (20, 16, 6, 486), (20, 16, 7, 486), (20, 16, 8, 486), (20, 16, 9, 486),
   (20, 16, 10, 486), (20, 16, 11, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c18_pass :
    ∀ e ∈ tableRppWLin_20_s18_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c18 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 486), (20, 16, 13, 486), (20, 16, 14, 486), (20, 16, 15, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c19_pass :
    ∀ e ∈ tableRppWLin_20_s18_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c19 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 350), (20, 17, 1, 350), (20, 17, 2, 350), (20, 17, 3, 350), (20, 17, 4, 350),
   (20, 17, 5, 350), (20, 17, 6, 350), (20, 17, 7, 350), (20, 17, 8, 350), (20, 17, 9, 350),
   (20, 17, 10, 350), (20, 17, 11, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c20_pass :
    ∀ e ∈ tableRppWLin_20_s18_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c20 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 350), (20, 17, 13, 350), (20, 17, 14, 350), (20, 17, 15, 310), (20, 17, 16, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c21_pass :
    ∀ e ∈ tableRppWLin_20_s18_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c21 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c22_pass :
    ∀ e ∈ tableRppWLin_20_s18_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c22 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def tableRppWLin_20_s18_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 155), (20, 18, 16, 135),
   (20, 18, 17, 94)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s18_c23_pass :
    ∀ e ∈ tableRppWLin_20_s18_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s18_c23 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [23/10, 7/2]`, `M = 256`. -/
def tableRppWLin_20_s18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s18_c0, tableRppWLin_20_s18_c1, tableRppWLin_20_s18_c2, tableRppWLin_20_s18_c3, tableRppWLin_20_s18_c4, tableRppWLin_20_s18_c5, tableRppWLin_20_s18_c6, tableRppWLin_20_s18_c7, tableRppWLin_20_s18_c8, tableRppWLin_20_s18_c9, tableRppWLin_20_s18_c10, tableRppWLin_20_s18_c11, tableRppWLin_20_s18_c12, tableRppWLin_20_s18_c13, tableRppWLin_20_s18_c14, tableRppWLin_20_s18_c15, tableRppWLin_20_s18_c16, tableRppWLin_20_s18_c17, tableRppWLin_20_s18_c18, tableRppWLin_20_s18_c19, tableRppWLin_20_s18_c20, tableRppWLin_20_s18_c21, tableRppWLin_20_s18_c22, tableRppWLin_20_s18_c23].flatten

theorem tableRppWLin_20_s18_pass :
    ∀ e ∈ tableRppWLin_20_s18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((7 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_20_s18, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s18_c0_pass e hel
  · exact tableRppWLin_20_s18_c1_pass e hel
  · exact tableRppWLin_20_s18_c2_pass e hel
  · exact tableRppWLin_20_s18_c3_pass e hel
  · exact tableRppWLin_20_s18_c4_pass e hel
  · exact tableRppWLin_20_s18_c5_pass e hel
  · exact tableRppWLin_20_s18_c6_pass e hel
  · exact tableRppWLin_20_s18_c7_pass e hel
  · exact tableRppWLin_20_s18_c8_pass e hel
  · exact tableRppWLin_20_s18_c9_pass e hel
  · exact tableRppWLin_20_s18_c10_pass e hel
  · exact tableRppWLin_20_s18_c11_pass e hel
  · exact tableRppWLin_20_s18_c12_pass e hel
  · exact tableRppWLin_20_s18_c13_pass e hel
  · exact tableRppWLin_20_s18_c14_pass e hel
  · exact tableRppWLin_20_s18_c15_pass e hel
  · exact tableRppWLin_20_s18_c16_pass e hel
  · exact tableRppWLin_20_s18_c17_pass e hel
  · exact tableRppWLin_20_s18_c18_pass e hel
  · exact tableRppWLin_20_s18_c19_pass e hel
  · exact tableRppWLin_20_s18_c20_pass e hel
  · exact tableRppWLin_20_s18_c21_pass e hel
  · exact tableRppWLin_20_s18_c22_pass e hel
  · exact tableRppWLin_20_s18_c23_pass e hel

def tableRppWLin_20_s19_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c0_pass :
    ∀ e ∈ tableRppWLin_20_s19_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1354), (20, 2, 1, 961)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c1_pass :
    ∀ e ∈ tableRppWLin_20_s19_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1419), (20, 3, 1, 1419), (20, 3, 2, 1098)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c2_pass :
    ∀ e ∈ tableRppWLin_20_s19_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1486), (20, 4, 1, 1486), (20, 4, 2, 1486), (20, 4, 3, 1163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c3_pass :
    ∀ e ∈ tableRppWLin_20_s19_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1517), (20, 5, 1, 1517), (20, 5, 2, 1517), (20, 5, 3, 1517), (20, 5, 4, 1230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c4_pass :
    ∀ e ∈ tableRppWLin_20_s19_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1511), (20, 6, 1, 1511), (20, 6, 2, 1511), (20, 6, 3, 1511), (20, 6, 4, 1511),
   (20, 6, 5, 1261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c5_pass :
    ∀ e ∈ tableRppWLin_20_s19_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1476), (20, 7, 1, 1476), (20, 7, 2, 1476), (20, 7, 3, 1476), (20, 7, 4, 1476),
   (20, 7, 5, 1476), (20, 7, 6, 1255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c6_pass :
    ∀ e ∈ tableRppWLin_20_s19_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1418), (20, 8, 1, 1418), (20, 8, 2, 1418), (20, 8, 3, 1418), (20, 8, 4, 1418),
   (20, 8, 5, 1418), (20, 8, 6, 1418), (20, 8, 7, 1220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c7_pass :
    ∀ e ∈ tableRppWLin_20_s19_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1340), (20, 9, 1, 1340), (20, 9, 2, 1340), (20, 9, 3, 1340), (20, 9, 4, 1340),
   (20, 9, 5, 1340), (20, 9, 6, 1340), (20, 9, 7, 1340), (20, 9, 8, 1162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c8_pass :
    ∀ e ∈ tableRppWLin_20_s19_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1246), (20, 10, 1, 1246), (20, 10, 2, 1246), (20, 10, 3, 1246), (20, 10, 4, 1246),
   (20, 10, 5, 1246), (20, 10, 6, 1246), (20, 10, 7, 1246), (20, 10, 8, 1246), (20, 10, 9, 1084)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c9_pass :
    ∀ e ∈ tableRppWLin_20_s19_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1139), (20, 11, 1, 1139), (20, 11, 2, 1139), (20, 11, 3, 1139), (20, 11, 4, 1139),
   (20, 11, 5, 1139), (20, 11, 6, 1139), (20, 11, 7, 1139), (20, 11, 8, 1139), (20, 11, 9, 1139),
   (20, 11, 10, 990)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c10_pass :
    ∀ e ∈ tableRppWLin_20_s19_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c10 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1021), (20, 12, 1, 1021), (20, 12, 2, 1021), (20, 12, 3, 1021), (20, 12, 4, 1021),
   (20, 12, 5, 1021), (20, 12, 6, 1021), (20, 12, 7, 1021), (20, 12, 8, 1021), (20, 12, 9, 1021),
   (20, 12, 10, 1021), (20, 12, 11, 883)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c11_pass :
    ∀ e ∈ tableRppWLin_20_s19_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c11 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 896), (20, 13, 1, 896), (20, 13, 2, 896), (20, 13, 3, 896), (20, 13, 4, 896),
   (20, 13, 5, 896), (20, 13, 6, 896), (20, 13, 7, 896), (20, 13, 8, 896), (20, 13, 9, 896),
   (20, 13, 10, 896), (20, 13, 11, 896)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c12_pass :
    ∀ e ∈ tableRppWLin_20_s19_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c12 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c13_pass :
    ∀ e ∈ tableRppWLin_20_s19_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c13 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 764), (20, 14, 1, 764), (20, 14, 2, 764), (20, 14, 3, 764), (20, 14, 4, 764),
   (20, 14, 5, 764), (20, 14, 6, 764), (20, 14, 7, 764), (20, 14, 8, 764), (20, 14, 9, 764),
   (20, 14, 10, 764), (20, 14, 11, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c14_pass :
    ∀ e ∈ tableRppWLin_20_s19_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c14 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 764), (20, 14, 13, 640)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c15_pass :
    ∀ e ∈ tableRppWLin_20_s19_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c15 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 628), (20, 15, 1, 628), (20, 15, 2, 628), (20, 15, 3, 628), (20, 15, 4, 628),
   (20, 15, 5, 628), (20, 15, 6, 628), (20, 15, 7, 628), (20, 15, 8, 628), (20, 15, 9, 628),
   (20, 15, 10, 628), (20, 15, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c16_pass :
    ∀ e ∈ tableRppWLin_20_s19_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c16 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 628), (20, 15, 13, 628), (20, 15, 14, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c17_pass :
    ∀ e ∈ tableRppWLin_20_s19_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c17 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 490), (20, 16, 1, 490), (20, 16, 2, 490), (20, 16, 3, 490), (20, 16, 4, 490),
   (20, 16, 5, 490), (20, 16, 6, 490), (20, 16, 7, 490), (20, 16, 8, 490), (20, 16, 9, 490),
   (20, 16, 10, 490), (20, 16, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c18_pass :
    ∀ e ∈ tableRppWLin_20_s19_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c18 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 490), (20, 16, 13, 490), (20, 16, 14, 490), (20, 16, 15, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c19_pass :
    ∀ e ∈ tableRppWLin_20_s19_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c19 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 354), (20, 17, 1, 354), (20, 17, 2, 354), (20, 17, 3, 354), (20, 17, 4, 354),
   (20, 17, 5, 354), (20, 17, 6, 354), (20, 17, 7, 354), (20, 17, 8, 354), (20, 17, 9, 354),
   (20, 17, 10, 354), (20, 17, 11, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c20_pass :
    ∀ e ∈ tableRppWLin_20_s19_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c20 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 354), (20, 17, 13, 354), (20, 17, 14, 354), (20, 17, 15, 313), (20, 17, 16, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c21_pass :
    ∀ e ∈ tableRppWLin_20_s19_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c21 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c22_pass :
    ∀ e ∈ tableRppWLin_20_s19_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c22 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def tableRppWLin_20_s19_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 167), (20, 18, 14, 167), (20, 18, 15, 160), (20, 18, 16, 139),
   (20, 18, 17, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s19_c23_pass :
    ∀ e ∈ tableRppWLin_20_s19_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 47 20 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s19_c23 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((47 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [47/20, 3/1]`, `M = 256`. -/
def tableRppWLin_20_s19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s19_c0, tableRppWLin_20_s19_c1, tableRppWLin_20_s19_c2, tableRppWLin_20_s19_c3, tableRppWLin_20_s19_c4, tableRppWLin_20_s19_c5, tableRppWLin_20_s19_c6, tableRppWLin_20_s19_c7, tableRppWLin_20_s19_c8, tableRppWLin_20_s19_c9, tableRppWLin_20_s19_c10, tableRppWLin_20_s19_c11, tableRppWLin_20_s19_c12, tableRppWLin_20_s19_c13, tableRppWLin_20_s19_c14, tableRppWLin_20_s19_c15, tableRppWLin_20_s19_c16, tableRppWLin_20_s19_c17, tableRppWLin_20_s19_c18, tableRppWLin_20_s19_c19, tableRppWLin_20_s19_c20, tableRppWLin_20_s19_c21, tableRppWLin_20_s19_c22, tableRppWLin_20_s19_c23].flatten

theorem tableRppWLin_20_s19_pass :
    ∀ e ∈ tableRppWLin_20_s19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((47 : ℚ) / 20) ((3 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s19, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s19_c0_pass e hel
  · exact tableRppWLin_20_s19_c1_pass e hel
  · exact tableRppWLin_20_s19_c2_pass e hel
  · exact tableRppWLin_20_s19_c3_pass e hel
  · exact tableRppWLin_20_s19_c4_pass e hel
  · exact tableRppWLin_20_s19_c5_pass e hel
  · exact tableRppWLin_20_s19_c6_pass e hel
  · exact tableRppWLin_20_s19_c7_pass e hel
  · exact tableRppWLin_20_s19_c8_pass e hel
  · exact tableRppWLin_20_s19_c9_pass e hel
  · exact tableRppWLin_20_s19_c10_pass e hel
  · exact tableRppWLin_20_s19_c11_pass e hel
  · exact tableRppWLin_20_s19_c12_pass e hel
  · exact tableRppWLin_20_s19_c13_pass e hel
  · exact tableRppWLin_20_s19_c14_pass e hel
  · exact tableRppWLin_20_s19_c15_pass e hel
  · exact tableRppWLin_20_s19_c16_pass e hel
  · exact tableRppWLin_20_s19_c17_pass e hel
  · exact tableRppWLin_20_s19_c18_pass e hel
  · exact tableRppWLin_20_s19_c19_pass e hel
  · exact tableRppWLin_20_s19_c20_pass e hel
  · exact tableRppWLin_20_s19_c21_pass e hel
  · exact tableRppWLin_20_s19_c22_pass e hel
  · exact tableRppWLin_20_s19_c23_pass e hel

def tableRppWLin_20_s20_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c0_pass :
    ∀ e ∈ tableRppWLin_20_s20_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1389), (20, 2, 1, 976)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c1_pass :
    ∀ e ∈ tableRppWLin_20_s20_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1458), (20, 3, 1, 1458), (20, 3, 2, 1133)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c2_pass :
    ∀ e ∈ tableRppWLin_20_s20_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1487), (20, 4, 1, 1487), (20, 4, 2, 1487), (20, 4, 3, 1202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c3_pass :
    ∀ e ∈ tableRppWLin_20_s20_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1514), (20, 5, 1, 1514), (20, 5, 2, 1514), (20, 5, 3, 1514), (20, 5, 4, 1231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c4_pass :
    ∀ e ∈ tableRppWLin_20_s20_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1505), (20, 6, 1, 1505), (20, 6, 2, 1505), (20, 6, 3, 1505), (20, 6, 4, 1505),
   (20, 6, 5, 1258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c5_pass :
    ∀ e ∈ tableRppWLin_20_s20_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1468), (20, 7, 1, 1468), (20, 7, 2, 1468), (20, 7, 3, 1468), (20, 7, 4, 1468),
   (20, 7, 5, 1468), (20, 7, 6, 1249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c6_pass :
    ∀ e ∈ tableRppWLin_20_s20_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1409), (20, 8, 1, 1409), (20, 8, 2, 1409), (20, 8, 3, 1409), (20, 8, 4, 1409),
   (20, 8, 5, 1409), (20, 8, 6, 1409), (20, 8, 7, 1212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c7_pass :
    ∀ e ∈ tableRppWLin_20_s20_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1330), (20, 9, 1, 1330), (20, 9, 2, 1330), (20, 9, 3, 1330), (20, 9, 4, 1330),
   (20, 9, 5, 1330), (20, 9, 6, 1330), (20, 9, 7, 1330), (20, 9, 8, 1153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c8_pass :
    ∀ e ∈ tableRppWLin_20_s20_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1236), (20, 10, 1, 1236), (20, 10, 2, 1236), (20, 10, 3, 1236), (20, 10, 4, 1236),
   (20, 10, 5, 1236), (20, 10, 6, 1236), (20, 10, 7, 1236), (20, 10, 8, 1236), (20, 10, 9, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c9_pass :
    ∀ e ∈ tableRppWLin_20_s20_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1129), (20, 11, 1, 1129), (20, 11, 2, 1129), (20, 11, 3, 1129), (20, 11, 4, 1129),
   (20, 11, 5, 1129), (20, 11, 6, 1129), (20, 11, 7, 1129), (20, 11, 8, 1129), (20, 11, 9, 1129),
   (20, 11, 10, 980)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c10_pass :
    ∀ e ∈ tableRppWLin_20_s20_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1011), (20, 12, 1, 1011), (20, 12, 2, 1011), (20, 12, 3, 1011), (20, 12, 4, 1011),
   (20, 12, 5, 1011), (20, 12, 6, 1011), (20, 12, 7, 1011), (20, 12, 8, 1011), (20, 12, 9, 1011),
   (20, 12, 10, 1011), (20, 12, 11, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c11_pass :
    ∀ e ∈ tableRppWLin_20_s20_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 884), (20, 13, 1, 884), (20, 13, 2, 884), (20, 13, 3, 884), (20, 13, 4, 884),
   (20, 13, 5, 884), (20, 13, 6, 884), (20, 13, 7, 884), (20, 13, 8, 884), (20, 13, 9, 884),
   (20, 13, 10, 884), (20, 13, 11, 884)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c12_pass :
    ∀ e ∈ tableRppWLin_20_s20_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 755)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c13_pass :
    ∀ e ∈ tableRppWLin_20_s20_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 752), (20, 14, 1, 752), (20, 14, 2, 752), (20, 14, 3, 752), (20, 14, 4, 752),
   (20, 14, 5, 752), (20, 14, 6, 752), (20, 14, 7, 752), (20, 14, 8, 752), (20, 14, 9, 752),
   (20, 14, 10, 752), (20, 14, 11, 752)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c14_pass :
    ∀ e ∈ tableRppWLin_20_s20_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 752), (20, 14, 13, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c15_pass :
    ∀ e ∈ tableRppWLin_20_s20_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c15 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 615), (20, 15, 1, 615), (20, 15, 2, 615), (20, 15, 3, 615), (20, 15, 4, 615),
   (20, 15, 5, 615), (20, 15, 6, 615), (20, 15, 7, 615), (20, 15, 8, 615), (20, 15, 9, 615),
   (20, 15, 10, 615), (20, 15, 11, 615)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c16_pass :
    ∀ e ∈ tableRppWLin_20_s20_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c16 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 615), (20, 15, 13, 615), (20, 15, 14, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c17_pass :
    ∀ e ∈ tableRppWLin_20_s20_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c17 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 476), (20, 16, 1, 476), (20, 16, 2, 476), (20, 16, 3, 476), (20, 16, 4, 476),
   (20, 16, 5, 476), (20, 16, 6, 476), (20, 16, 7, 476), (20, 16, 8, 476), (20, 16, 9, 476),
   (20, 16, 10, 476), (20, 16, 11, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c18_pass :
    ∀ e ∈ tableRppWLin_20_s20_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c18 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 476), (20, 16, 13, 476), (20, 16, 14, 476), (20, 16, 15, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c19_pass :
    ∀ e ∈ tableRppWLin_20_s20_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c19 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 338), (20, 17, 1, 338), (20, 17, 2, 338), (20, 17, 3, 338), (20, 17, 4, 338),
   (20, 17, 5, 338), (20, 17, 6, 338), (20, 17, 7, 338), (20, 17, 8, 338), (20, 17, 9, 338),
   (20, 17, 10, 338), (20, 17, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c20_pass :
    ∀ e ∈ tableRppWLin_20_s20_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c20 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 338), (20, 17, 13, 338), (20, 17, 14, 338), (20, 17, 15, 298), (20, 17, 16, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c21_pass :
    ∀ e ∈ tableRppWLin_20_s20_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c21 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c22_pass :
    ∀ e ∈ tableRppWLin_20_s20_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c22 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s20_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 163), (20, 18, 14, 155), (20, 18, 15, 142), (20, 18, 16, 122),
   (20, 18, 17, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s20_c23_pass :
    ∀ e ∈ tableRppWLin_20_s20_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s20_c23 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [3/1, 5/1]`, `M = 256`. -/
def tableRppWLin_20_s20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s20_c0, tableRppWLin_20_s20_c1, tableRppWLin_20_s20_c2, tableRppWLin_20_s20_c3, tableRppWLin_20_s20_c4, tableRppWLin_20_s20_c5, tableRppWLin_20_s20_c6, tableRppWLin_20_s20_c7, tableRppWLin_20_s20_c8, tableRppWLin_20_s20_c9, tableRppWLin_20_s20_c10, tableRppWLin_20_s20_c11, tableRppWLin_20_s20_c12, tableRppWLin_20_s20_c13, tableRppWLin_20_s20_c14, tableRppWLin_20_s20_c15, tableRppWLin_20_s20_c16, tableRppWLin_20_s20_c17, tableRppWLin_20_s20_c18, tableRppWLin_20_s20_c19, tableRppWLin_20_s20_c20, tableRppWLin_20_s20_c21, tableRppWLin_20_s20_c22, tableRppWLin_20_s20_c23].flatten

theorem tableRppWLin_20_s20_pass :
    ∀ e ∈ tableRppWLin_20_s20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ)) ((5 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s20, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s20_c0_pass e hel
  · exact tableRppWLin_20_s20_c1_pass e hel
  · exact tableRppWLin_20_s20_c2_pass e hel
  · exact tableRppWLin_20_s20_c3_pass e hel
  · exact tableRppWLin_20_s20_c4_pass e hel
  · exact tableRppWLin_20_s20_c5_pass e hel
  · exact tableRppWLin_20_s20_c6_pass e hel
  · exact tableRppWLin_20_s20_c7_pass e hel
  · exact tableRppWLin_20_s20_c8_pass e hel
  · exact tableRppWLin_20_s20_c9_pass e hel
  · exact tableRppWLin_20_s20_c10_pass e hel
  · exact tableRppWLin_20_s20_c11_pass e hel
  · exact tableRppWLin_20_s20_c12_pass e hel
  · exact tableRppWLin_20_s20_c13_pass e hel
  · exact tableRppWLin_20_s20_c14_pass e hel
  · exact tableRppWLin_20_s20_c15_pass e hel
  · exact tableRppWLin_20_s20_c16_pass e hel
  · exact tableRppWLin_20_s20_c17_pass e hel
  · exact tableRppWLin_20_s20_c18_pass e hel
  · exact tableRppWLin_20_s20_c19_pass e hel
  · exact tableRppWLin_20_s20_c20_pass e hel
  · exact tableRppWLin_20_s20_c21_pass e hel
  · exact tableRppWLin_20_s20_c22_pass e hel
  · exact tableRppWLin_20_s20_c23_pass e hel

def tableRppWLin_20_s21_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c0_pass :
    ∀ e ∈ tableRppWLin_20_s21_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1406), (20, 2, 1, 983)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c1_pass :
    ∀ e ∈ tableRppWLin_20_s21_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1483), (20, 3, 1, 1483), (20, 3, 2, 1150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c2_pass :
    ∀ e ∈ tableRppWLin_20_s21_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1506), (20, 4, 1, 1506), (20, 4, 2, 1506), (20, 4, 3, 1227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c3_pass :
    ∀ e ∈ tableRppWLin_20_s21_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1514), (20, 5, 1, 1514), (20, 5, 2, 1514), (20, 5, 3, 1514), (20, 5, 4, 1250)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c4_pass :
    ∀ e ∈ tableRppWLin_20_s21_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1505), (20, 6, 1, 1505), (20, 6, 2, 1505), (20, 6, 3, 1505), (20, 6, 4, 1505),
   (20, 6, 5, 1258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c5_pass :
    ∀ e ∈ tableRppWLin_20_s21_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1468), (20, 7, 1, 1468), (20, 7, 2, 1468), (20, 7, 3, 1468), (20, 7, 4, 1468),
   (20, 7, 5, 1468), (20, 7, 6, 1249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c6_pass :
    ∀ e ∈ tableRppWLin_20_s21_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1409), (20, 8, 1, 1409), (20, 8, 2, 1409), (20, 8, 3, 1409), (20, 8, 4, 1409),
   (20, 8, 5, 1409), (20, 8, 6, 1409), (20, 8, 7, 1212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c7_pass :
    ∀ e ∈ tableRppWLin_20_s21_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1330), (20, 9, 1, 1330), (20, 9, 2, 1330), (20, 9, 3, 1330), (20, 9, 4, 1330),
   (20, 9, 5, 1330), (20, 9, 6, 1330), (20, 9, 7, 1330), (20, 9, 8, 1153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c8_pass :
    ∀ e ∈ tableRppWLin_20_s21_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1236), (20, 10, 1, 1236), (20, 10, 2, 1236), (20, 10, 3, 1236), (20, 10, 4, 1236),
   (20, 10, 5, 1236), (20, 10, 6, 1236), (20, 10, 7, 1236), (20, 10, 8, 1236), (20, 10, 9, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c9_pass :
    ∀ e ∈ tableRppWLin_20_s21_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1129), (20, 11, 1, 1129), (20, 11, 2, 1129), (20, 11, 3, 1129), (20, 11, 4, 1129),
   (20, 11, 5, 1129), (20, 11, 6, 1129), (20, 11, 7, 1129), (20, 11, 8, 1129), (20, 11, 9, 1129),
   (20, 11, 10, 980)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c10_pass :
    ∀ e ∈ tableRppWLin_20_s21_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1011), (20, 12, 1, 1011), (20, 12, 2, 1011), (20, 12, 3, 1011), (20, 12, 4, 1011),
   (20, 12, 5, 1011), (20, 12, 6, 1011), (20, 12, 7, 1011), (20, 12, 8, 1011), (20, 12, 9, 1011),
   (20, 12, 10, 1011), (20, 12, 11, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c11_pass :
    ∀ e ∈ tableRppWLin_20_s21_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 884), (20, 13, 1, 884), (20, 13, 2, 884), (20, 13, 3, 884), (20, 13, 4, 884),
   (20, 13, 5, 884), (20, 13, 6, 884), (20, 13, 7, 884), (20, 13, 8, 884), (20, 13, 9, 884),
   (20, 13, 10, 884), (20, 13, 11, 884)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c12_pass :
    ∀ e ∈ tableRppWLin_20_s21_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 755)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c13_pass :
    ∀ e ∈ tableRppWLin_20_s21_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 752), (20, 14, 1, 752), (20, 14, 2, 752), (20, 14, 3, 752), (20, 14, 4, 752),
   (20, 14, 5, 752), (20, 14, 6, 752), (20, 14, 7, 752), (20, 14, 8, 752), (20, 14, 9, 752),
   (20, 14, 10, 752), (20, 14, 11, 752)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c14_pass :
    ∀ e ∈ tableRppWLin_20_s21_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 752), (20, 14, 13, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c15_pass :
    ∀ e ∈ tableRppWLin_20_s21_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 615), (20, 15, 1, 615), (20, 15, 2, 615), (20, 15, 3, 615), (20, 15, 4, 615),
   (20, 15, 5, 615), (20, 15, 6, 615), (20, 15, 7, 615), (20, 15, 8, 615), (20, 15, 9, 615),
   (20, 15, 10, 615), (20, 15, 11, 615)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c16_pass :
    ∀ e ∈ tableRppWLin_20_s21_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 615), (20, 15, 13, 615), (20, 15, 14, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c17_pass :
    ∀ e ∈ tableRppWLin_20_s21_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 476), (20, 16, 1, 476), (20, 16, 2, 476), (20, 16, 3, 476), (20, 16, 4, 476),
   (20, 16, 5, 476), (20, 16, 6, 476), (20, 16, 7, 476), (20, 16, 8, 476), (20, 16, 9, 476),
   (20, 16, 10, 476), (20, 16, 11, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c18_pass :
    ∀ e ∈ tableRppWLin_20_s21_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 476), (20, 16, 13, 476), (20, 16, 14, 476), (20, 16, 15, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c19_pass :
    ∀ e ∈ tableRppWLin_20_s21_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 338), (20, 17, 1, 338), (20, 17, 2, 338), (20, 17, 3, 338), (20, 17, 4, 338),
   (20, 17, 5, 338), (20, 17, 6, 338), (20, 17, 7, 338), (20, 17, 8, 338), (20, 17, 9, 338),
   (20, 17, 10, 338), (20, 17, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c20_pass :
    ∀ e ∈ tableRppWLin_20_s21_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 338), (20, 17, 13, 338), (20, 17, 14, 338), (20, 17, 15, 298), (20, 17, 16, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c21_pass :
    ∀ e ∈ tableRppWLin_20_s21_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 167), (20, 18, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c22_pass :
    ∀ e ∈ tableRppWLin_20_s21_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c22 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_20_s21_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 167), (20, 18, 13, 163), (20, 18, 14, 155), (20, 18, 15, 142), (20, 18, 16, 122),
   (20, 18, 17, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s21_c23_pass :
    ∀ e ∈ tableRppWLin_20_s21_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s21_c23 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [7/2, 5/1]`, `M = 256`. -/
def tableRppWLin_20_s21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s21_c0, tableRppWLin_20_s21_c1, tableRppWLin_20_s21_c2, tableRppWLin_20_s21_c3, tableRppWLin_20_s21_c4, tableRppWLin_20_s21_c5, tableRppWLin_20_s21_c6, tableRppWLin_20_s21_c7, tableRppWLin_20_s21_c8, tableRppWLin_20_s21_c9, tableRppWLin_20_s21_c10, tableRppWLin_20_s21_c11, tableRppWLin_20_s21_c12, tableRppWLin_20_s21_c13, tableRppWLin_20_s21_c14, tableRppWLin_20_s21_c15, tableRppWLin_20_s21_c16, tableRppWLin_20_s21_c17, tableRppWLin_20_s21_c18, tableRppWLin_20_s21_c19, tableRppWLin_20_s21_c20, tableRppWLin_20_s21_c21, tableRppWLin_20_s21_c22, tableRppWLin_20_s21_c23].flatten

theorem tableRppWLin_20_s21_pass :
    ∀ e ∈ tableRppWLin_20_s21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 2) ((5 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s21, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s21_c0_pass e hel
  · exact tableRppWLin_20_s21_c1_pass e hel
  · exact tableRppWLin_20_s21_c2_pass e hel
  · exact tableRppWLin_20_s21_c3_pass e hel
  · exact tableRppWLin_20_s21_c4_pass e hel
  · exact tableRppWLin_20_s21_c5_pass e hel
  · exact tableRppWLin_20_s21_c6_pass e hel
  · exact tableRppWLin_20_s21_c7_pass e hel
  · exact tableRppWLin_20_s21_c8_pass e hel
  · exact tableRppWLin_20_s21_c9_pass e hel
  · exact tableRppWLin_20_s21_c10_pass e hel
  · exact tableRppWLin_20_s21_c11_pass e hel
  · exact tableRppWLin_20_s21_c12_pass e hel
  · exact tableRppWLin_20_s21_c13_pass e hel
  · exact tableRppWLin_20_s21_c14_pass e hel
  · exact tableRppWLin_20_s21_c15_pass e hel
  · exact tableRppWLin_20_s21_c16_pass e hel
  · exact tableRppWLin_20_s21_c17_pass e hel
  · exact tableRppWLin_20_s21_c18_pass e hel
  · exact tableRppWLin_20_s21_c19_pass e hel
  · exact tableRppWLin_20_s21_c20_pass e hel
  · exact tableRppWLin_20_s21_c21_pass e hel
  · exact tableRppWLin_20_s21_c22_pass e hel
  · exact tableRppWLin_20_s21_c23_pass e hel

def tableRppWLin_20_s22_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c0_pass :
    ∀ e ∈ tableRppWLin_20_s22_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1433), (20, 2, 1, 986)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c1_pass :
    ∀ e ∈ tableRppWLin_20_s22_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1526), (20, 3, 1, 1526), (20, 3, 2, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c2_pass :
    ∀ e ∈ tableRppWLin_20_s22_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1556), (20, 4, 1, 1556), (20, 4, 2, 1556), (20, 4, 3, 1270)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c3_pass :
    ∀ e ∈ tableRppWLin_20_s22_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1547), (20, 5, 1, 1547), (20, 5, 2, 1547), (20, 5, 3, 1547), (20, 5, 4, 1300)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c4_pass :
    ∀ e ∈ tableRppWLin_20_s22_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1511), (20, 6, 1, 1511), (20, 6, 2, 1511), (20, 6, 3, 1511), (20, 6, 4, 1511),
   (20, 6, 5, 1291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c5_pass :
    ∀ e ∈ tableRppWLin_20_s22_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1466), (20, 7, 1, 1466), (20, 7, 2, 1466), (20, 7, 3, 1466), (20, 7, 4, 1466),
   (20, 7, 5, 1466), (20, 7, 6, 1255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c6_pass :
    ∀ e ∈ tableRppWLin_20_s22_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1403), (20, 8, 1, 1403), (20, 8, 2, 1403), (20, 8, 3, 1403), (20, 8, 4, 1403),
   (20, 8, 5, 1403), (20, 8, 6, 1403), (20, 8, 7, 1210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c7_pass :
    ∀ e ∈ tableRppWLin_20_s22_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1321), (20, 9, 1, 1321), (20, 9, 2, 1321), (20, 9, 3, 1321), (20, 9, 4, 1321),
   (20, 9, 5, 1321), (20, 9, 6, 1321), (20, 9, 7, 1321), (20, 9, 8, 1147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c8_pass :
    ∀ e ∈ tableRppWLin_20_s22_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1226), (20, 10, 1, 1226), (20, 10, 2, 1226), (20, 10, 3, 1226), (20, 10, 4, 1226),
   (20, 10, 5, 1226), (20, 10, 6, 1226), (20, 10, 7, 1226), (20, 10, 8, 1226), (20, 10, 9, 1065)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c9_pass :
    ∀ e ∈ tableRppWLin_20_s22_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1118), (20, 11, 1, 1118), (20, 11, 2, 1118), (20, 11, 3, 1118), (20, 11, 4, 1118),
   (20, 11, 5, 1118), (20, 11, 6, 1118), (20, 11, 7, 1118), (20, 11, 8, 1118), (20, 11, 9, 1118),
   (20, 11, 10, 970)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c10_pass :
    ∀ e ∈ tableRppWLin_20_s22_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 1000), (20, 12, 1, 1000), (20, 12, 2, 1000), (20, 12, 3, 1000), (20, 12, 4, 1000),
   (20, 12, 5, 1000), (20, 12, 6, 1000), (20, 12, 7, 1000), (20, 12, 8, 1000), (20, 12, 9, 1000),
   (20, 12, 10, 1000), (20, 12, 11, 862)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c11_pass :
    ∀ e ∈ tableRppWLin_20_s22_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 873), (20, 13, 1, 873), (20, 13, 2, 873), (20, 13, 3, 873), (20, 13, 4, 873),
   (20, 13, 5, 873), (20, 13, 6, 873), (20, 13, 7, 873), (20, 13, 8, 873), (20, 13, 9, 873),
   (20, 13, 10, 873), (20, 13, 11, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c12_pass :
    ∀ e ∈ tableRppWLin_20_s22_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 744)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c13_pass :
    ∀ e ∈ tableRppWLin_20_s22_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 740), (20, 14, 1, 740), (20, 14, 2, 740), (20, 14, 3, 740), (20, 14, 4, 740),
   (20, 14, 5, 740), (20, 14, 6, 740), (20, 14, 7, 740), (20, 14, 8, 740), (20, 14, 9, 740),
   (20, 14, 10, 740), (20, 14, 11, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c14_pass :
    ∀ e ∈ tableRppWLin_20_s22_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 740), (20, 14, 13, 617)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c15_pass :
    ∀ e ∈ tableRppWLin_20_s22_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 602), (20, 15, 1, 602), (20, 15, 2, 602), (20, 15, 3, 602), (20, 15, 4, 602),
   (20, 15, 5, 602), (20, 15, 6, 602), (20, 15, 7, 602), (20, 15, 8, 602), (20, 15, 9, 602),
   (20, 15, 10, 602), (20, 15, 11, 602)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c16_pass :
    ∀ e ∈ tableRppWLin_20_s22_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 602), (20, 15, 13, 602), (20, 15, 14, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c17_pass :
    ∀ e ∈ tableRppWLin_20_s22_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 462), (20, 16, 1, 462), (20, 16, 2, 462), (20, 16, 3, 462), (20, 16, 4, 462),
   (20, 16, 5, 462), (20, 16, 6, 462), (20, 16, 7, 462), (20, 16, 8, 462), (20, 16, 9, 462),
   (20, 16, 10, 462), (20, 16, 11, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c18_pass :
    ∀ e ∈ tableRppWLin_20_s22_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c18 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 462), (20, 16, 13, 462), (20, 16, 14, 462), (20, 16, 15, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c19_pass :
    ∀ e ∈ tableRppWLin_20_s22_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c19 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 322), (20, 17, 1, 322), (20, 17, 2, 322), (20, 17, 3, 322), (20, 17, 4, 322),
   (20, 17, 5, 322), (20, 17, 6, 322), (20, 17, 7, 322), (20, 17, 8, 322), (20, 17, 9, 322),
   (20, 17, 10, 322), (20, 17, 11, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c20_pass :
    ∀ e ∈ tableRppWLin_20_s22_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c20 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 322), (20, 17, 13, 322), (20, 17, 14, 322), (20, 17, 15, 283), (20, 17, 16, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c21_pass :
    ∀ e ∈ tableRppWLin_20_s22_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c21 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 167), (20, 18, 8, 167), (20, 18, 9, 167),
   (20, 18, 10, 164), (20, 18, 11, 160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c22_pass :
    ∀ e ∈ tableRppWLin_20_s22_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c22 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def tableRppWLin_20_s22_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 155), (20, 18, 13, 149), (20, 18, 14, 140), (20, 18, 15, 127), (20, 18, 16, 106),
   (20, 18, 17, 66)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s22_c23_pass :
    ∀ e ∈ tableRppWLin_20_s22_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s22_c23 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [5/1, 7/1]`, `M = 256`. -/
def tableRppWLin_20_s22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s22_c0, tableRppWLin_20_s22_c1, tableRppWLin_20_s22_c2, tableRppWLin_20_s22_c3, tableRppWLin_20_s22_c4, tableRppWLin_20_s22_c5, tableRppWLin_20_s22_c6, tableRppWLin_20_s22_c7, tableRppWLin_20_s22_c8, tableRppWLin_20_s22_c9, tableRppWLin_20_s22_c10, tableRppWLin_20_s22_c11, tableRppWLin_20_s22_c12, tableRppWLin_20_s22_c13, tableRppWLin_20_s22_c14, tableRppWLin_20_s22_c15, tableRppWLin_20_s22_c16, tableRppWLin_20_s22_c17, tableRppWLin_20_s22_c18, tableRppWLin_20_s22_c19, tableRppWLin_20_s22_c20, tableRppWLin_20_s22_c21, tableRppWLin_20_s22_c22, tableRppWLin_20_s22_c23].flatten

theorem tableRppWLin_20_s22_pass :
    ∀ e ∈ tableRppWLin_20_s22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((7 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s22, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s22_c0_pass e hel
  · exact tableRppWLin_20_s22_c1_pass e hel
  · exact tableRppWLin_20_s22_c2_pass e hel
  · exact tableRppWLin_20_s22_c3_pass e hel
  · exact tableRppWLin_20_s22_c4_pass e hel
  · exact tableRppWLin_20_s22_c5_pass e hel
  · exact tableRppWLin_20_s22_c6_pass e hel
  · exact tableRppWLin_20_s22_c7_pass e hel
  · exact tableRppWLin_20_s22_c8_pass e hel
  · exact tableRppWLin_20_s22_c9_pass e hel
  · exact tableRppWLin_20_s22_c10_pass e hel
  · exact tableRppWLin_20_s22_c11_pass e hel
  · exact tableRppWLin_20_s22_c12_pass e hel
  · exact tableRppWLin_20_s22_c13_pass e hel
  · exact tableRppWLin_20_s22_c14_pass e hel
  · exact tableRppWLin_20_s22_c15_pass e hel
  · exact tableRppWLin_20_s22_c16_pass e hel
  · exact tableRppWLin_20_s22_c17_pass e hel
  · exact tableRppWLin_20_s22_c18_pass e hel
  · exact tableRppWLin_20_s22_c19_pass e hel
  · exact tableRppWLin_20_s22_c20_pass e hel
  · exact tableRppWLin_20_s22_c21_pass e hel
  · exact tableRppWLin_20_s22_c22_pass e hel
  · exact tableRppWLin_20_s22_c23_pass e hel

def tableRppWLin_20_s23_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c0_pass :
    ∀ e ∈ tableRppWLin_20_s23_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1433), (20, 2, 1, 978)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c1_pass :
    ∀ e ∈ tableRppWLin_20_s23_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1526), (20, 3, 1, 1526), (20, 3, 2, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c2_pass :
    ∀ e ∈ tableRppWLin_20_s23_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1556), (20, 4, 1, 1556), (20, 4, 2, 1556), (20, 4, 3, 1270)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c3_pass :
    ∀ e ∈ tableRppWLin_20_s23_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1547), (20, 5, 1, 1547), (20, 5, 2, 1547), (20, 5, 3, 1547), (20, 5, 4, 1300)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c4_pass :
    ∀ e ∈ tableRppWLin_20_s23_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1511), (20, 6, 1, 1511), (20, 6, 2, 1511), (20, 6, 3, 1511), (20, 6, 4, 1511),
   (20, 6, 5, 1291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c5_pass :
    ∀ e ∈ tableRppWLin_20_s23_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1466), (20, 7, 1, 1466), (20, 7, 2, 1466), (20, 7, 3, 1466), (20, 7, 4, 1466),
   (20, 7, 5, 1466), (20, 7, 6, 1255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c6_pass :
    ∀ e ∈ tableRppWLin_20_s23_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1403), (20, 8, 1, 1403), (20, 8, 2, 1403), (20, 8, 3, 1403), (20, 8, 4, 1403),
   (20, 8, 5, 1403), (20, 8, 6, 1403), (20, 8, 7, 1210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c7_pass :
    ∀ e ∈ tableRppWLin_20_s23_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1320), (20, 9, 1, 1320), (20, 9, 2, 1320), (20, 9, 3, 1320), (20, 9, 4, 1320),
   (20, 9, 5, 1320), (20, 9, 6, 1320), (20, 9, 7, 1320), (20, 9, 8, 1147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c8_pass :
    ∀ e ∈ tableRppWLin_20_s23_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1220), (20, 10, 1, 1220), (20, 10, 2, 1220), (20, 10, 3, 1220), (20, 10, 4, 1220),
   (20, 10, 5, 1220), (20, 10, 6, 1220), (20, 10, 7, 1220), (20, 10, 8, 1220), (20, 10, 9, 1064)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c9_pass :
    ∀ e ∈ tableRppWLin_20_s23_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1108), (20, 11, 1, 1108), (20, 11, 2, 1108), (20, 11, 3, 1108), (20, 11, 4, 1108),
   (20, 11, 5, 1108), (20, 11, 6, 1108), (20, 11, 7, 1108), (20, 11, 8, 1108), (20, 11, 9, 1108),
   (20, 11, 10, 964)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c10_pass :
    ∀ e ∈ tableRppWLin_20_s23_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 990), (20, 12, 1, 990), (20, 12, 2, 990), (20, 12, 3, 990), (20, 12, 4, 990),
   (20, 12, 5, 990), (20, 12, 6, 990), (20, 12, 7, 990), (20, 12, 8, 990), (20, 12, 9, 990),
   (20, 12, 10, 990), (20, 12, 11, 852)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c11_pass :
    ∀ e ∈ tableRppWLin_20_s23_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 862), (20, 13, 1, 862), (20, 13, 2, 862), (20, 13, 3, 862), (20, 13, 4, 862),
   (20, 13, 5, 862), (20, 13, 6, 862), (20, 13, 7, 862), (20, 13, 8, 862), (20, 13, 9, 862),
   (20, 13, 10, 862), (20, 13, 11, 862)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c12_pass :
    ∀ e ∈ tableRppWLin_20_s23_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 734)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c13_pass :
    ∀ e ∈ tableRppWLin_20_s23_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 728), (20, 14, 1, 728), (20, 14, 2, 728), (20, 14, 3, 728), (20, 14, 4, 728),
   (20, 14, 5, 728), (20, 14, 6, 728), (20, 14, 7, 728), (20, 14, 8, 728), (20, 14, 9, 728),
   (20, 14, 10, 728), (20, 14, 11, 728)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c14_pass :
    ∀ e ∈ tableRppWLin_20_s23_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 728), (20, 14, 13, 606)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c15_pass :
    ∀ e ∈ tableRppWLin_20_s23_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 590), (20, 15, 1, 590), (20, 15, 2, 590), (20, 15, 3, 590), (20, 15, 4, 590),
   (20, 15, 5, 590), (20, 15, 6, 590), (20, 15, 7, 590), (20, 15, 8, 590), (20, 15, 9, 590),
   (20, 15, 10, 590), (20, 15, 11, 590)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c16_pass :
    ∀ e ∈ tableRppWLin_20_s23_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 590), (20, 15, 13, 590), (20, 15, 14, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c17_pass :
    ∀ e ∈ tableRppWLin_20_s23_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 448), (20, 16, 1, 448), (20, 16, 2, 448), (20, 16, 3, 448), (20, 16, 4, 448),
   (20, 16, 5, 448), (20, 16, 6, 448), (20, 16, 7, 448), (20, 16, 8, 448), (20, 16, 9, 448),
   (20, 16, 10, 448), (20, 16, 11, 448)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c18_pass :
    ∀ e ∈ tableRppWLin_20_s23_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c18 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 448), (20, 16, 13, 448), (20, 16, 14, 448), (20, 16, 15, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c19_pass :
    ∀ e ∈ tableRppWLin_20_s23_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c19 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 310), (20, 17, 1, 310), (20, 17, 2, 310), (20, 17, 3, 310), (20, 17, 4, 310),
   (20, 17, 5, 310), (20, 17, 6, 310), (20, 17, 7, 310), (20, 17, 8, 310), (20, 17, 9, 310),
   (20, 17, 10, 310), (20, 17, 11, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c20_pass :
    ∀ e ∈ tableRppWLin_20_s23_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c20 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 310), (20, 17, 13, 310), (20, 17, 14, 310), (20, 17, 15, 270), (20, 17, 16, 192)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c21_pass :
    ∀ e ∈ tableRppWLin_20_s23_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c21 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 167),
   (20, 18, 5, 167), (20, 18, 6, 167), (20, 18, 7, 164), (20, 18, 8, 162), (20, 18, 9, 159),
   (20, 18, 10, 156), (20, 18, 11, 152)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c22_pass :
    ∀ e ∈ tableRppWLin_20_s23_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c22 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_20_s23_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 147), (20, 18, 13, 141), (20, 18, 14, 132), (20, 18, 15, 118), (20, 18, 16, 97),
   (20, 18, 17, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s23_c23_pass :
    ∀ e ∈ tableRppWLin_20_s23_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s23_c23 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [5/1, 9/1]`, `M = 256`. -/
def tableRppWLin_20_s23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s23_c0, tableRppWLin_20_s23_c1, tableRppWLin_20_s23_c2, tableRppWLin_20_s23_c3, tableRppWLin_20_s23_c4, tableRppWLin_20_s23_c5, tableRppWLin_20_s23_c6, tableRppWLin_20_s23_c7, tableRppWLin_20_s23_c8, tableRppWLin_20_s23_c9, tableRppWLin_20_s23_c10, tableRppWLin_20_s23_c11, tableRppWLin_20_s23_c12, tableRppWLin_20_s23_c13, tableRppWLin_20_s23_c14, tableRppWLin_20_s23_c15, tableRppWLin_20_s23_c16, tableRppWLin_20_s23_c17, tableRppWLin_20_s23_c18, tableRppWLin_20_s23_c19, tableRppWLin_20_s23_c20, tableRppWLin_20_s23_c21, tableRppWLin_20_s23_c22, tableRppWLin_20_s23_c23].flatten

theorem tableRppWLin_20_s23_pass :
    ∀ e ∈ tableRppWLin_20_s23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((9 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s23, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s23_c0_pass e hel
  · exact tableRppWLin_20_s23_c1_pass e hel
  · exact tableRppWLin_20_s23_c2_pass e hel
  · exact tableRppWLin_20_s23_c3_pass e hel
  · exact tableRppWLin_20_s23_c4_pass e hel
  · exact tableRppWLin_20_s23_c5_pass e hel
  · exact tableRppWLin_20_s23_c6_pass e hel
  · exact tableRppWLin_20_s23_c7_pass e hel
  · exact tableRppWLin_20_s23_c8_pass e hel
  · exact tableRppWLin_20_s23_c9_pass e hel
  · exact tableRppWLin_20_s23_c10_pass e hel
  · exact tableRppWLin_20_s23_c11_pass e hel
  · exact tableRppWLin_20_s23_c12_pass e hel
  · exact tableRppWLin_20_s23_c13_pass e hel
  · exact tableRppWLin_20_s23_c14_pass e hel
  · exact tableRppWLin_20_s23_c15_pass e hel
  · exact tableRppWLin_20_s23_c16_pass e hel
  · exact tableRppWLin_20_s23_c17_pass e hel
  · exact tableRppWLin_20_s23_c18_pass e hel
  · exact tableRppWLin_20_s23_c19_pass e hel
  · exact tableRppWLin_20_s23_c20_pass e hel
  · exact tableRppWLin_20_s23_c21_pass e hel
  · exact tableRppWLin_20_s23_c22_pass e hel
  · exact tableRppWLin_20_s23_c23_pass e hel

def tableRppWLin_20_s24_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c0_pass :
    ∀ e ∈ tableRppWLin_20_s24_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1438), (20, 2, 1, 968)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c1_pass :
    ∀ e ∈ tableRppWLin_20_s24_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1550), (20, 3, 1, 1550), (20, 3, 2, 1182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c2_pass :
    ∀ e ∈ tableRppWLin_20_s24_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1589), (20, 4, 1, 1589), (20, 4, 2, 1589), (20, 4, 3, 1294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c3_pass :
    ∀ e ∈ tableRppWLin_20_s24_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1583), (20, 5, 1, 1583), (20, 5, 2, 1583), (20, 5, 3, 1583), (20, 5, 4, 1333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c4_pass :
    ∀ e ∈ tableRppWLin_20_s24_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1545), (20, 6, 1, 1545), (20, 6, 2, 1545), (20, 6, 3, 1545), (20, 6, 4, 1545),
   (20, 6, 5, 1327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c5_pass :
    ∀ e ∈ tableRppWLin_20_s24_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1484), (20, 7, 1, 1484), (20, 7, 2, 1484), (20, 7, 3, 1484), (20, 7, 4, 1484),
   (20, 7, 5, 1484), (20, 7, 6, 1289)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c6_pass :
    ∀ e ∈ tableRppWLin_20_s24_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1407), (20, 8, 1, 1407), (20, 8, 2, 1407), (20, 8, 3, 1407), (20, 8, 4, 1407),
   (20, 8, 5, 1407), (20, 8, 6, 1407), (20, 8, 7, 1228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c7_pass :
    ∀ e ∈ tableRppWLin_20_s24_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1320), (20, 9, 1, 1320), (20, 9, 2, 1320), (20, 9, 3, 1320), (20, 9, 4, 1320),
   (20, 9, 5, 1320), (20, 9, 6, 1320), (20, 9, 7, 1320), (20, 9, 8, 1151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c8_pass :
    ∀ e ∈ tableRppWLin_20_s24_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1220), (20, 10, 1, 1220), (20, 10, 2, 1220), (20, 10, 3, 1220), (20, 10, 4, 1220),
   (20, 10, 5, 1220), (20, 10, 6, 1220), (20, 10, 7, 1220), (20, 10, 8, 1220), (20, 10, 9, 1064)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c9_pass :
    ∀ e ∈ tableRppWLin_20_s24_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1104), (20, 11, 1, 1104), (20, 11, 2, 1104), (20, 11, 3, 1104), (20, 11, 4, 1104),
   (20, 11, 5, 1104), (20, 11, 6, 1104), (20, 11, 7, 1104), (20, 11, 8, 1104), (20, 11, 9, 1104),
   (20, 11, 10, 964)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c10_pass :
    ∀ e ∈ tableRppWLin_20_s24_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 980), (20, 12, 1, 980), (20, 12, 2, 980), (20, 12, 3, 980), (20, 12, 4, 980),
   (20, 12, 5, 980), (20, 12, 6, 980), (20, 12, 7, 980), (20, 12, 8, 980), (20, 12, 9, 980),
   (20, 12, 10, 980), (20, 12, 11, 848)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c11_pass :
    ∀ e ∈ tableRppWLin_20_s24_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 852), (20, 13, 1, 852), (20, 13, 2, 852), (20, 13, 3, 852), (20, 13, 4, 852),
   (20, 13, 5, 852), (20, 13, 6, 852), (20, 13, 7, 852), (20, 13, 8, 852), (20, 13, 9, 852),
   (20, 13, 10, 852), (20, 13, 11, 852)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c12_pass :
    ∀ e ∈ tableRppWLin_20_s24_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 724)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c13_pass :
    ∀ e ∈ tableRppWLin_20_s24_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 717), (20, 14, 1, 717), (20, 14, 2, 717), (20, 14, 3, 717), (20, 14, 4, 717),
   (20, 14, 5, 717), (20, 14, 6, 717), (20, 14, 7, 717), (20, 14, 8, 717), (20, 14, 9, 717),
   (20, 14, 10, 717), (20, 14, 11, 717)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c14_pass :
    ∀ e ∈ tableRppWLin_20_s24_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 717), (20, 14, 13, 596)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c15_pass :
    ∀ e ∈ tableRppWLin_20_s24_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 578), (20, 15, 1, 578), (20, 15, 2, 578), (20, 15, 3, 578), (20, 15, 4, 578),
   (20, 15, 5, 578), (20, 15, 6, 578), (20, 15, 7, 578), (20, 15, 8, 578), (20, 15, 9, 578),
   (20, 15, 10, 578), (20, 15, 11, 578)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c16_pass :
    ∀ e ∈ tableRppWLin_20_s24_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 578), (20, 15, 13, 578), (20, 15, 14, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c17_pass :
    ∀ e ∈ tableRppWLin_20_s24_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 437), (20, 16, 1, 437), (20, 16, 2, 437), (20, 16, 3, 437), (20, 16, 4, 437),
   (20, 16, 5, 437), (20, 16, 6, 437), (20, 16, 7, 437), (20, 16, 8, 437), (20, 16, 9, 437),
   (20, 16, 10, 437), (20, 16, 11, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c18_pass :
    ∀ e ∈ tableRppWLin_20_s24_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 437), (20, 16, 13, 437), (20, 16, 14, 437), (20, 16, 15, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c19_pass :
    ∀ e ∈ tableRppWLin_20_s24_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 303), (20, 17, 1, 303), (20, 17, 2, 303), (20, 17, 3, 303), (20, 17, 4, 303),
   (20, 17, 5, 303), (20, 17, 6, 303), (20, 17, 7, 303), (20, 17, 8, 303), (20, 17, 9, 303),
   (20, 17, 10, 303), (20, 17, 11, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c20_pass :
    ∀ e ∈ tableRppWLin_20_s24_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c20 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 303), (20, 17, 13, 303), (20, 17, 14, 303), (20, 17, 15, 261), (20, 17, 16, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c21_pass :
    ∀ e ∈ tableRppWLin_20_s24_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c21 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 167), (20, 18, 2, 167), (20, 18, 3, 167), (20, 18, 4, 165),
   (20, 18, 5, 163), (20, 18, 6, 161), (20, 18, 7, 160), (20, 18, 8, 157), (20, 18, 9, 155),
   (20, 18, 10, 152), (20, 18, 11, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c22_pass :
    ∀ e ∈ tableRppWLin_20_s24_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c22 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_20_s24_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 143), (20, 18, 13, 136), (20, 18, 14, 127), (20, 18, 15, 113), (20, 18, 16, 90),
   (20, 18, 17, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s24_c23_pass :
    ∀ e ∈ tableRppWLin_20_s24_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s24_c23 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [7/1, 11/1]`, `M = 256`. -/
def tableRppWLin_20_s24 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s24_c0, tableRppWLin_20_s24_c1, tableRppWLin_20_s24_c2, tableRppWLin_20_s24_c3, tableRppWLin_20_s24_c4, tableRppWLin_20_s24_c5, tableRppWLin_20_s24_c6, tableRppWLin_20_s24_c7, tableRppWLin_20_s24_c8, tableRppWLin_20_s24_c9, tableRppWLin_20_s24_c10, tableRppWLin_20_s24_c11, tableRppWLin_20_s24_c12, tableRppWLin_20_s24_c13, tableRppWLin_20_s24_c14, tableRppWLin_20_s24_c15, tableRppWLin_20_s24_c16, tableRppWLin_20_s24_c17, tableRppWLin_20_s24_c18, tableRppWLin_20_s24_c19, tableRppWLin_20_s24_c20, tableRppWLin_20_s24_c21, tableRppWLin_20_s24_c22, tableRppWLin_20_s24_c23].flatten

theorem tableRppWLin_20_s24_pass :
    ∀ e ∈ tableRppWLin_20_s24, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ)) ((11 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s24, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s24_c0_pass e hel
  · exact tableRppWLin_20_s24_c1_pass e hel
  · exact tableRppWLin_20_s24_c2_pass e hel
  · exact tableRppWLin_20_s24_c3_pass e hel
  · exact tableRppWLin_20_s24_c4_pass e hel
  · exact tableRppWLin_20_s24_c5_pass e hel
  · exact tableRppWLin_20_s24_c6_pass e hel
  · exact tableRppWLin_20_s24_c7_pass e hel
  · exact tableRppWLin_20_s24_c8_pass e hel
  · exact tableRppWLin_20_s24_c9_pass e hel
  · exact tableRppWLin_20_s24_c10_pass e hel
  · exact tableRppWLin_20_s24_c11_pass e hel
  · exact tableRppWLin_20_s24_c12_pass e hel
  · exact tableRppWLin_20_s24_c13_pass e hel
  · exact tableRppWLin_20_s24_c14_pass e hel
  · exact tableRppWLin_20_s24_c15_pass e hel
  · exact tableRppWLin_20_s24_c16_pass e hel
  · exact tableRppWLin_20_s24_c17_pass e hel
  · exact tableRppWLin_20_s24_c18_pass e hel
  · exact tableRppWLin_20_s24_c19_pass e hel
  · exact tableRppWLin_20_s24_c20_pass e hel
  · exact tableRppWLin_20_s24_c21_pass e hel
  · exact tableRppWLin_20_s24_c22_pass e hel
  · exact tableRppWLin_20_s24_c23_pass e hel

def tableRppWLin_20_s25_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c0_pass :
    ∀ e ∈ tableRppWLin_20_s25_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1426), (20, 2, 1, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c1_pass :
    ∀ e ∈ tableRppWLin_20_s25_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1547), (20, 3, 1, 1547), (20, 3, 2, 1170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c2_pass :
    ∀ e ∈ tableRppWLin_20_s25_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1601), (20, 4, 1, 1601), (20, 4, 2, 1601), (20, 4, 3, 1291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c3_pass :
    ∀ e ∈ tableRppWLin_20_s25_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1600), (20, 5, 1, 1600), (20, 5, 2, 1600), (20, 5, 3, 1600), (20, 5, 4, 1345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c4_pass :
    ∀ e ∈ tableRppWLin_20_s25_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1563), (20, 6, 1, 1563), (20, 6, 2, 1563), (20, 6, 3, 1563), (20, 6, 4, 1563),
   (20, 6, 5, 1344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c5_pass :
    ∀ e ∈ tableRppWLin_20_s25_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1502), (20, 7, 1, 1502), (20, 7, 2, 1502), (20, 7, 3, 1502), (20, 7, 4, 1502),
   (20, 7, 5, 1502), (20, 7, 6, 1307)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c6_pass :
    ∀ e ∈ tableRppWLin_20_s25_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1420), (20, 8, 1, 1420), (20, 8, 2, 1420), (20, 8, 3, 1420), (20, 8, 4, 1420),
   (20, 8, 5, 1420), (20, 8, 6, 1420), (20, 8, 7, 1246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c7_pass :
    ∀ e ∈ tableRppWLin_20_s25_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1325), (20, 9, 1, 1325), (20, 9, 2, 1325), (20, 9, 3, 1325), (20, 9, 4, 1325),
   (20, 9, 5, 1325), (20, 9, 6, 1325), (20, 9, 7, 1325), (20, 9, 8, 1164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c8_pass :
    ∀ e ∈ tableRppWLin_20_s25_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1220), (20, 10, 1, 1220), (20, 10, 2, 1220), (20, 10, 3, 1220), (20, 10, 4, 1220),
   (20, 10, 5, 1220), (20, 10, 6, 1220), (20, 10, 7, 1220), (20, 10, 8, 1220), (20, 10, 9, 1069)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c9_pass :
    ∀ e ∈ tableRppWLin_20_s25_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1101), (20, 11, 1, 1101), (20, 11, 2, 1101), (20, 11, 3, 1101), (20, 11, 4, 1101),
   (20, 11, 5, 1101), (20, 11, 6, 1101), (20, 11, 7, 1101), (20, 11, 8, 1101), (20, 11, 9, 1101),
   (20, 11, 10, 964)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c10_pass :
    ∀ e ∈ tableRppWLin_20_s25_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 972), (20, 12, 1, 972), (20, 12, 2, 972), (20, 12, 3, 972), (20, 12, 4, 972),
   (20, 12, 5, 972), (20, 12, 6, 972), (20, 12, 7, 972), (20, 12, 8, 972), (20, 12, 9, 972),
   (20, 12, 10, 972), (20, 12, 11, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c11_pass :
    ∀ e ∈ tableRppWLin_20_s25_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 838), (20, 13, 1, 838), (20, 13, 2, 838), (20, 13, 3, 838), (20, 13, 4, 838),
   (20, 13, 5, 838), (20, 13, 6, 838), (20, 13, 7, 838), (20, 13, 8, 838), (20, 13, 9, 838),
   (20, 13, 10, 838), (20, 13, 11, 838)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c12_pass :
    ∀ e ∈ tableRppWLin_20_s25_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 716)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c13_pass :
    ∀ e ∈ tableRppWLin_20_s25_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 701), (20, 14, 1, 701), (20, 14, 2, 701), (20, 14, 3, 701), (20, 14, 4, 701),
   (20, 14, 5, 701), (20, 14, 6, 701), (20, 14, 7, 701), (20, 14, 8, 701), (20, 14, 9, 701),
   (20, 14, 10, 701), (20, 14, 11, 701)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c14_pass :
    ∀ e ∈ tableRppWLin_20_s25_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 701), (20, 14, 13, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c15_pass :
    ∀ e ∈ tableRppWLin_20_s25_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 562), (20, 15, 1, 562), (20, 15, 2, 562), (20, 15, 3, 562), (20, 15, 4, 562),
   (20, 15, 5, 562), (20, 15, 6, 562), (20, 15, 7, 562), (20, 15, 8, 562), (20, 15, 9, 562),
   (20, 15, 10, 562), (20, 15, 11, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c16_pass :
    ∀ e ∈ tableRppWLin_20_s25_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 562), (20, 15, 13, 562), (20, 15, 14, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c17_pass :
    ∀ e ∈ tableRppWLin_20_s25_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 426), (20, 16, 1, 426), (20, 16, 2, 426), (20, 16, 3, 426), (20, 16, 4, 426),
   (20, 16, 5, 426), (20, 16, 6, 426), (20, 16, 7, 426), (20, 16, 8, 426), (20, 16, 9, 426),
   (20, 16, 10, 426), (20, 16, 11, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c18_pass :
    ∀ e ∈ tableRppWLin_20_s25_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 426), (20, 16, 13, 426), (20, 16, 14, 426), (20, 16, 15, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c19_pass :
    ∀ e ∈ tableRppWLin_20_s25_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 296), (20, 17, 1, 296), (20, 17, 2, 296), (20, 17, 3, 296), (20, 17, 4, 296),
   (20, 17, 5, 296), (20, 17, 6, 296), (20, 17, 7, 296), (20, 17, 8, 296), (20, 17, 9, 296),
   (20, 17, 10, 296), (20, 17, 11, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c20_pass :
    ∀ e ∈ tableRppWLin_20_s25_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c20 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 296), (20, 17, 13, 296), (20, 17, 14, 296), (20, 17, 15, 253), (20, 17, 16, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c21_pass :
    ∀ e ∈ tableRppWLin_20_s25_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c21 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 164), (20, 18, 2, 163), (20, 18, 3, 162), (20, 18, 4, 160),
   (20, 18, 5, 159), (20, 18, 6, 157), (20, 18, 7, 155), (20, 18, 8, 153), (20, 18, 9, 150),
   (20, 18, 10, 147), (20, 18, 11, 143)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c22_pass :
    ∀ e ∈ tableRppWLin_20_s25_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c22 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s25_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 138), (20, 18, 13, 131), (20, 18, 14, 122), (20, 18, 15, 108), (20, 18, 16, 85),
   (20, 18, 17, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s25_c23_pass :
    ∀ e ∈ tableRppWLin_20_s25_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s25_c23 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [9/1, 14/1]`, `M = 256`. -/
def tableRppWLin_20_s25 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s25_c0, tableRppWLin_20_s25_c1, tableRppWLin_20_s25_c2, tableRppWLin_20_s25_c3, tableRppWLin_20_s25_c4, tableRppWLin_20_s25_c5, tableRppWLin_20_s25_c6, tableRppWLin_20_s25_c7, tableRppWLin_20_s25_c8, tableRppWLin_20_s25_c9, tableRppWLin_20_s25_c10, tableRppWLin_20_s25_c11, tableRppWLin_20_s25_c12, tableRppWLin_20_s25_c13, tableRppWLin_20_s25_c14, tableRppWLin_20_s25_c15, tableRppWLin_20_s25_c16, tableRppWLin_20_s25_c17, tableRppWLin_20_s25_c18, tableRppWLin_20_s25_c19, tableRppWLin_20_s25_c20, tableRppWLin_20_s25_c21, tableRppWLin_20_s25_c22, tableRppWLin_20_s25_c23].flatten

theorem tableRppWLin_20_s25_pass :
    ∀ e ∈ tableRppWLin_20_s25, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((14 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s25, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s25_c0_pass e hel
  · exact tableRppWLin_20_s25_c1_pass e hel
  · exact tableRppWLin_20_s25_c2_pass e hel
  · exact tableRppWLin_20_s25_c3_pass e hel
  · exact tableRppWLin_20_s25_c4_pass e hel
  · exact tableRppWLin_20_s25_c5_pass e hel
  · exact tableRppWLin_20_s25_c6_pass e hel
  · exact tableRppWLin_20_s25_c7_pass e hel
  · exact tableRppWLin_20_s25_c8_pass e hel
  · exact tableRppWLin_20_s25_c9_pass e hel
  · exact tableRppWLin_20_s25_c10_pass e hel
  · exact tableRppWLin_20_s25_c11_pass e hel
  · exact tableRppWLin_20_s25_c12_pass e hel
  · exact tableRppWLin_20_s25_c13_pass e hel
  · exact tableRppWLin_20_s25_c14_pass e hel
  · exact tableRppWLin_20_s25_c15_pass e hel
  · exact tableRppWLin_20_s25_c16_pass e hel
  · exact tableRppWLin_20_s25_c17_pass e hel
  · exact tableRppWLin_20_s25_c18_pass e hel
  · exact tableRppWLin_20_s25_c19_pass e hel
  · exact tableRppWLin_20_s25_c20_pass e hel
  · exact tableRppWLin_20_s25_c21_pass e hel
  · exact tableRppWLin_20_s25_c22_pass e hel
  · exact tableRppWLin_20_s25_c23_pass e hel

def tableRppWLin_20_s26_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c0_pass :
    ∀ e ∈ tableRppWLin_20_s26_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1426), (20, 2, 1, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c1_pass :
    ∀ e ∈ tableRppWLin_20_s26_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1547), (20, 3, 1, 1547), (20, 3, 2, 1170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c2_pass :
    ∀ e ∈ tableRppWLin_20_s26_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1601), (20, 4, 1, 1601), (20, 4, 2, 1601), (20, 4, 3, 1291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c3_pass :
    ∀ e ∈ tableRppWLin_20_s26_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1605), (20, 5, 1, 1605), (20, 5, 2, 1605), (20, 5, 3, 1605), (20, 5, 4, 1345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c4_pass :
    ∀ e ∈ tableRppWLin_20_s26_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1572), (20, 6, 1, 1572), (20, 6, 2, 1572), (20, 6, 3, 1572), (20, 6, 4, 1572),
   (20, 6, 5, 1349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c5_pass :
    ∀ e ∈ tableRppWLin_20_s26_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1510), (20, 7, 1, 1510), (20, 7, 2, 1510), (20, 7, 3, 1510), (20, 7, 4, 1510),
   (20, 7, 5, 1510), (20, 7, 6, 1316)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c6_pass :
    ∀ e ∈ tableRppWLin_20_s26_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1429), (20, 8, 1, 1429), (20, 8, 2, 1429), (20, 8, 3, 1429), (20, 8, 4, 1429),
   (20, 8, 5, 1429), (20, 8, 6, 1429), (20, 8, 7, 1254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c7_pass :
    ∀ e ∈ tableRppWLin_20_s26_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1331), (20, 9, 1, 1331), (20, 9, 2, 1331), (20, 9, 3, 1331), (20, 9, 4, 1331),
   (20, 9, 5, 1331), (20, 9, 6, 1331), (20, 9, 7, 1331), (20, 9, 8, 1173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c8_pass :
    ∀ e ∈ tableRppWLin_20_s26_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1222), (20, 10, 1, 1222), (20, 10, 2, 1222), (20, 10, 3, 1222), (20, 10, 4, 1222),
   (20, 10, 5, 1222), (20, 10, 6, 1222), (20, 10, 7, 1222), (20, 10, 8, 1222), (20, 10, 9, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c9_pass :
    ∀ e ∈ tableRppWLin_20_s26_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 1101), (20, 11, 1, 1101), (20, 11, 2, 1101), (20, 11, 3, 1101), (20, 11, 4, 1101),
   (20, 11, 5, 1101), (20, 11, 6, 1101), (20, 11, 7, 1101), (20, 11, 8, 1101), (20, 11, 9, 1101),
   (20, 11, 10, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c10_pass :
    ∀ e ∈ tableRppWLin_20_s26_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 972), (20, 12, 1, 972), (20, 12, 2, 972), (20, 12, 3, 972), (20, 12, 4, 972),
   (20, 12, 5, 972), (20, 12, 6, 972), (20, 12, 7, 972), (20, 12, 8, 972), (20, 12, 9, 972),
   (20, 12, 10, 972), (20, 12, 11, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c11_pass :
    ∀ e ∈ tableRppWLin_20_s26_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 838), (20, 13, 1, 838), (20, 13, 2, 838), (20, 13, 3, 838), (20, 13, 4, 838),
   (20, 13, 5, 838), (20, 13, 6, 838), (20, 13, 7, 838), (20, 13, 8, 838), (20, 13, 9, 838),
   (20, 13, 10, 838), (20, 13, 11, 838)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c12_pass :
    ∀ e ∈ tableRppWLin_20_s26_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 716)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c13_pass :
    ∀ e ∈ tableRppWLin_20_s26_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 701), (20, 14, 1, 701), (20, 14, 2, 701), (20, 14, 3, 701), (20, 14, 4, 701),
   (20, 14, 5, 701), (20, 14, 6, 701), (20, 14, 7, 701), (20, 14, 8, 701), (20, 14, 9, 701),
   (20, 14, 10, 701), (20, 14, 11, 701)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c14_pass :
    ∀ e ∈ tableRppWLin_20_s26_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 701), (20, 14, 13, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c15_pass :
    ∀ e ∈ tableRppWLin_20_s26_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 562), (20, 15, 1, 562), (20, 15, 2, 562), (20, 15, 3, 562), (20, 15, 4, 562),
   (20, 15, 5, 562), (20, 15, 6, 562), (20, 15, 7, 562), (20, 15, 8, 562), (20, 15, 9, 562),
   (20, 15, 10, 562), (20, 15, 11, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c16_pass :
    ∀ e ∈ tableRppWLin_20_s26_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 562), (20, 15, 13, 562), (20, 15, 14, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c17_pass :
    ∀ e ∈ tableRppWLin_20_s26_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c17 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 426), (20, 16, 1, 426), (20, 16, 2, 426), (20, 16, 3, 426), (20, 16, 4, 426),
   (20, 16, 5, 426), (20, 16, 6, 426), (20, 16, 7, 426), (20, 16, 8, 426), (20, 16, 9, 426),
   (20, 16, 10, 426), (20, 16, 11, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c18_pass :
    ∀ e ∈ tableRppWLin_20_s26_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c18 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 426), (20, 16, 13, 426), (20, 16, 14, 426), (20, 16, 15, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c19_pass :
    ∀ e ∈ tableRppWLin_20_s26_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c19 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 296), (20, 17, 1, 296), (20, 17, 2, 296), (20, 17, 3, 296), (20, 17, 4, 296),
   (20, 17, 5, 296), (20, 17, 6, 296), (20, 17, 7, 296), (20, 17, 8, 296), (20, 17, 9, 296),
   (20, 17, 10, 296), (20, 17, 11, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c20_pass :
    ∀ e ∈ tableRppWLin_20_s26_c20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c20 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 296), (20, 17, 13, 296), (20, 17, 14, 296), (20, 17, 15, 253), (20, 17, 16, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c21_pass :
    ∀ e ∈ tableRppWLin_20_s26_c21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c21 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 164), (20, 18, 1, 164), (20, 18, 2, 163), (20, 18, 3, 162), (20, 18, 4, 160),
   (20, 18, 5, 159), (20, 18, 6, 157), (20, 18, 7, 155), (20, 18, 8, 153), (20, 18, 9, 150),
   (20, 18, 10, 147), (20, 18, 11, 143)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c22_pass :
    ∀ e ∈ tableRppWLin_20_s26_c22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c22 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

def tableRppWLin_20_s26_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 138), (20, 18, 13, 131), (20, 18, 14, 122), (20, 18, 15, 108), (20, 18, 16, 85),
   (20, 18, 17, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_20_s26_c23_pass :
    ∀ e ∈ tableRppWLin_20_s26_c23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 14 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_20_s26_c23 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((14 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((14 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 20`, `W ∈ [11/1, 14/1]`, `M = 256`. -/
def tableRppWLin_20_s26 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_20_s26_c0, tableRppWLin_20_s26_c1, tableRppWLin_20_s26_c2, tableRppWLin_20_s26_c3, tableRppWLin_20_s26_c4, tableRppWLin_20_s26_c5, tableRppWLin_20_s26_c6, tableRppWLin_20_s26_c7, tableRppWLin_20_s26_c8, tableRppWLin_20_s26_c9, tableRppWLin_20_s26_c10, tableRppWLin_20_s26_c11, tableRppWLin_20_s26_c12, tableRppWLin_20_s26_c13, tableRppWLin_20_s26_c14, tableRppWLin_20_s26_c15, tableRppWLin_20_s26_c16, tableRppWLin_20_s26_c17, tableRppWLin_20_s26_c18, tableRppWLin_20_s26_c19, tableRppWLin_20_s26_c20, tableRppWLin_20_s26_c21, tableRppWLin_20_s26_c22, tableRppWLin_20_s26_c23].flatten

theorem tableRppWLin_20_s26_pass :
    ∀ e ∈ tableRppWLin_20_s26, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((14 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_20_s26, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s26_c0_pass e hel
  · exact tableRppWLin_20_s26_c1_pass e hel
  · exact tableRppWLin_20_s26_c2_pass e hel
  · exact tableRppWLin_20_s26_c3_pass e hel
  · exact tableRppWLin_20_s26_c4_pass e hel
  · exact tableRppWLin_20_s26_c5_pass e hel
  · exact tableRppWLin_20_s26_c6_pass e hel
  · exact tableRppWLin_20_s26_c7_pass e hel
  · exact tableRppWLin_20_s26_c8_pass e hel
  · exact tableRppWLin_20_s26_c9_pass e hel
  · exact tableRppWLin_20_s26_c10_pass e hel
  · exact tableRppWLin_20_s26_c11_pass e hel
  · exact tableRppWLin_20_s26_c12_pass e hel
  · exact tableRppWLin_20_s26_c13_pass e hel
  · exact tableRppWLin_20_s26_c14_pass e hel
  · exact tableRppWLin_20_s26_c15_pass e hel
  · exact tableRppWLin_20_s26_c16_pass e hel
  · exact tableRppWLin_20_s26_c17_pass e hel
  · exact tableRppWLin_20_s26_c18_pass e hel
  · exact tableRppWLin_20_s26_c19_pass e hel
  · exact tableRppWLin_20_s26_c20_pass e hel
  · exact tableRppWLin_20_s26_c21_pass e hel
  · exact tableRppWLin_20_s26_c22_pass e hel
  · exact tableRppWLin_20_s26_c23_pass e hel

/-- Master list of verified `(n, W_lo, W_hi, rows)` linear-metric slices (`n = 20`, `M = 256`). -/
def rppWLinSliceTables : List (ℕ × ℚ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (20, (7 : ℚ) / 10, (1 : ℚ), tableRppWLin_20_s0),
  (20, (1 : ℚ), (23 : ℚ) / 20, tableRppWLin_20_s1),
  (20, (23 : ℚ) / 20, (5 : ℚ) / 4, tableRppWLin_20_s2),
  (20, (5 : ℚ) / 4, (27 : ℚ) / 20, tableRppWLin_20_s3),
  (20, (27 : ℚ) / 20, (7 : ℚ) / 5, tableRppWLin_20_s4),
  (20, (7 : ℚ) / 5, (29 : ℚ) / 20, tableRppWLin_20_s5),
  (20, (29 : ℚ) / 20, (3 : ℚ) / 2, tableRppWLin_20_s6),
  (20, (3 : ℚ) / 2, (31 : ℚ) / 20, tableRppWLin_20_s7),
  (20, (31 : ℚ) / 20, (8 : ℚ) / 5, tableRppWLin_20_s8),
  (20, (8 : ℚ) / 5, (33 : ℚ) / 20, tableRppWLin_20_s9),
  (20, (8 : ℚ) / 5, (17 : ℚ) / 10, tableRppWLin_20_s10),
  (20, (33 : ℚ) / 20, (17 : ℚ) / 10, tableRppWLin_20_s11),
  (20, (17 : ℚ) / 10, (9 : ℚ) / 5, tableRppWLin_20_s12),
  (20, (17 : ℚ) / 10, (37 : ℚ) / 20, tableRppWLin_20_s13),
  (20, (9 : ℚ) / 5, (39 : ℚ) / 20, tableRppWLin_20_s14),
  (20, (37 : ℚ) / 20, (23 : ℚ) / 10, tableRppWLin_20_s15),
  (20, (39 : ℚ) / 20, (21 : ℚ) / 10, tableRppWLin_20_s16),
  (20, (21 : ℚ) / 10, (47 : ℚ) / 20, tableRppWLin_20_s17),
  (20, (23 : ℚ) / 10, (7 : ℚ) / 2, tableRppWLin_20_s18),
  (20, (47 : ℚ) / 20, (3 : ℚ), tableRppWLin_20_s19),
  (20, (3 : ℚ), (5 : ℚ), tableRppWLin_20_s20),
  (20, (7 : ℚ) / 2, (5 : ℚ), tableRppWLin_20_s21),
  (20, (5 : ℚ), (7 : ℚ), tableRppWLin_20_s22),
  (20, (5 : ℚ), (9 : ℚ), tableRppWLin_20_s23),
  (20, (7 : ℚ), (11 : ℚ), tableRppWLin_20_s24),
  (20, (9 : ℚ), (14 : ℚ), tableRppWLin_20_s25),
  (20, (11 : ℚ), (14 : ℚ), tableRppWLin_20_s26)
]

/-- Global soundness of `rppWLinSliceTables`. -/
theorem rppAllOKWLinQ_table_sound :
    ∀ entry ∈ rppWLinSliceTables, ∀ e ∈ entry.2.2.2,
      RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 entry.2.1 entry.2.2.1 := by
  intro entry hentry e he
  simp only [rppWLinSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_20_s0_pass e he
  · exact tableRppWLin_20_s1_pass e he
  · exact tableRppWLin_20_s2_pass e he
  · exact tableRppWLin_20_s3_pass e he
  · exact tableRppWLin_20_s4_pass e he
  · exact tableRppWLin_20_s5_pass e he
  · exact tableRppWLin_20_s6_pass e he
  · exact tableRppWLin_20_s7_pass e he
  · exact tableRppWLin_20_s8_pass e he
  · exact tableRppWLin_20_s9_pass e he
  · exact tableRppWLin_20_s10_pass e he
  · exact tableRppWLin_20_s11_pass e he
  · exact tableRppWLin_20_s12_pass e he
  · exact tableRppWLin_20_s13_pass e he
  · exact tableRppWLin_20_s14_pass e he
  · exact tableRppWLin_20_s15_pass e he
  · exact tableRppWLin_20_s16_pass e he
  · exact tableRppWLin_20_s17_pass e he
  · exact tableRppWLin_20_s18_pass e he
  · exact tableRppWLin_20_s19_pass e he
  · exact tableRppWLin_20_s20_pass e he
  · exact tableRppWLin_20_s21_pass e he
  · exact tableRppWLin_20_s22_pass e he
  · exact tableRppWLin_20_s23_pass e he
  · exact tableRppWLin_20_s24_pass e he
  · exact tableRppWLin_20_s25_pass e he
  · exact tableRppWLin_20_s26_pass e he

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

end LonelyRunner.BudgetTablesWLin20
