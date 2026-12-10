module

public import LonelyRunner.Sieve.LinearMetricW

@[expose] public section

/-!
# Kernel-Verified Linear-Metric `Mix(.70, 1.0)` W-Sliced Lemma R++ Budget Tables (`n = 17`, `Q = 256`, `ρmin = 2`, `M = 256`)

Generated deterministically by `tools/wbounds` (`lr-wbounds rpp-w --metric mix70_100`).
Certifies `RppAllOKWLinQ` (with `W_lo` / `u₀ = 1` split for `q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`)
purely in the Lean kernel (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.BudgetTablesWLin17

open LonelyRunner.LinearMetricW

def tableRppWLin_17_s0_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c0_pass :
    ∀ e ∈ tableRppWLin_17_s0_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1114), (17, 2, 1, 689)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c1_pass :
    ∀ e ∈ tableRppWLin_17_s0_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1211), (17, 3, 1, 1211), (17, 3, 2, 858)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c2_pass :
    ∀ e ∈ tableRppWLin_17_s0_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1252), (17, 4, 1, 1252), (17, 4, 2, 1252), (17, 4, 3, 955)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c3_pass :
    ∀ e ∈ tableRppWLin_17_s0_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1251), (17, 5, 1, 1251), (17, 5, 2, 1251), (17, 5, 3, 1251), (17, 5, 4, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c4_pass :
    ∀ e ∈ tableRppWLin_17_s0_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1218), (17, 6, 1, 1218), (17, 6, 2, 1218), (17, 6, 3, 1218), (17, 6, 4, 1218),
   (17, 6, 5, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c5_pass :
    ∀ e ∈ tableRppWLin_17_s0_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1158), (17, 7, 1, 1158), (17, 7, 2, 1158), (17, 7, 3, 1158), (17, 7, 4, 1158),
   (17, 7, 5, 1158), (17, 7, 6, 962)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c6_pass :
    ∀ e ∈ tableRppWLin_17_s0_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1078), (17, 8, 1, 1078), (17, 8, 2, 1078), (17, 8, 3, 1078), (17, 8, 4, 1078),
   (17, 8, 5, 1078), (17, 8, 6, 1078), (17, 8, 7, 902)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c7_pass :
    ∀ e ∈ tableRppWLin_17_s0_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 981), (17, 9, 1, 981), (17, 9, 2, 981), (17, 9, 3, 981), (17, 9, 4, 981),
   (17, 9, 5, 981), (17, 9, 6, 981), (17, 9, 7, 981), (17, 9, 8, 822)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c8_pass :
    ∀ e ∈ tableRppWLin_17_s0_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 872), (17, 10, 1, 872), (17, 10, 2, 872), (17, 10, 3, 872), (17, 10, 4, 872),
   (17, 10, 5, 872), (17, 10, 6, 872), (17, 10, 7, 872), (17, 10, 8, 872), (17, 10, 9, 725)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c9_pass :
    ∀ e ∈ tableRppWLin_17_s0_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 753), (17, 11, 1, 753), (17, 11, 2, 753), (17, 11, 3, 753), (17, 11, 4, 753),
   (17, 11, 5, 753), (17, 11, 6, 753), (17, 11, 7, 753), (17, 11, 8, 753), (17, 11, 9, 753),
   (17, 11, 10, 616)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c10_pass :
    ∀ e ∈ tableRppWLin_17_s0_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 627), (17, 12, 1, 627), (17, 12, 2, 627), (17, 12, 3, 627), (17, 12, 4, 627),
   (17, 12, 5, 627), (17, 12, 6, 627), (17, 12, 7, 627), (17, 12, 8, 627), (17, 12, 9, 627),
   (17, 12, 10, 627), (17, 12, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c11_pass :
    ∀ e ∈ tableRppWLin_17_s0_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 498), (17, 13, 1, 498), (17, 13, 2, 498), (17, 13, 3, 498), (17, 13, 4, 498),
   (17, 13, 5, 498), (17, 13, 6, 498), (17, 13, 7, 498), (17, 13, 8, 498), (17, 13, 9, 498),
   (17, 13, 10, 498), (17, 13, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c12_pass :
    ∀ e ∈ tableRppWLin_17_s0_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c13_pass :
    ∀ e ∈ tableRppWLin_17_s0_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 369), (17, 14, 1, 369), (17, 14, 2, 369), (17, 14, 3, 369), (17, 14, 4, 369),
   (17, 14, 5, 369), (17, 14, 6, 369), (17, 14, 7, 369), (17, 14, 8, 369), (17, 14, 9, 369),
   (17, 14, 10, 369), (17, 14, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c14_pass :
    ∀ e ∈ tableRppWLin_17_s0_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 326), (17, 14, 13, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c15_pass :
    ∀ e ∈ tableRppWLin_17_s0_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c16_pass :
    ∀ e ∈ tableRppWLin_17_s0_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s0_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 156), (17, 15, 14, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s0_c17_pass :
    ∀ e ∈ tableRppWLin_17_s0_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s0_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [7/10, 9/10]`, `M = 256`. -/
def tableRppWLin_17_s0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s0_c0, tableRppWLin_17_s0_c1, tableRppWLin_17_s0_c2, tableRppWLin_17_s0_c3, tableRppWLin_17_s0_c4, tableRppWLin_17_s0_c5, tableRppWLin_17_s0_c6, tableRppWLin_17_s0_c7, tableRppWLin_17_s0_c8, tableRppWLin_17_s0_c9, tableRppWLin_17_s0_c10, tableRppWLin_17_s0_c11, tableRppWLin_17_s0_c12, tableRppWLin_17_s0_c13, tableRppWLin_17_s0_c14, tableRppWLin_17_s0_c15, tableRppWLin_17_s0_c16, tableRppWLin_17_s0_c17].flatten

theorem tableRppWLin_17_s0_pass :
    ∀ e ∈ tableRppWLin_17_s0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s0_c0_pass e hel
  · exact tableRppWLin_17_s0_c1_pass e hel
  · exact tableRppWLin_17_s0_c2_pass e hel
  · exact tableRppWLin_17_s0_c3_pass e hel
  · exact tableRppWLin_17_s0_c4_pass e hel
  · exact tableRppWLin_17_s0_c5_pass e hel
  · exact tableRppWLin_17_s0_c6_pass e hel
  · exact tableRppWLin_17_s0_c7_pass e hel
  · exact tableRppWLin_17_s0_c8_pass e hel
  · exact tableRppWLin_17_s0_c9_pass e hel
  · exact tableRppWLin_17_s0_c10_pass e hel
  · exact tableRppWLin_17_s0_c11_pass e hel
  · exact tableRppWLin_17_s0_c12_pass e hel
  · exact tableRppWLin_17_s0_c13_pass e hel
  · exact tableRppWLin_17_s0_c14_pass e hel
  · exact tableRppWLin_17_s0_c15_pass e hel
  · exact tableRppWLin_17_s0_c16_pass e hel
  · exact tableRppWLin_17_s0_c17_pass e hel

def tableRppWLin_17_s1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c0_pass :
    ∀ e ∈ tableRppWLin_17_s1_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1114), (17, 2, 1, 689)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c1_pass :
    ∀ e ∈ tableRppWLin_17_s1_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1211), (17, 3, 1, 1211), (17, 3, 2, 858)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c2_pass :
    ∀ e ∈ tableRppWLin_17_s1_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1252), (17, 4, 1, 1252), (17, 4, 2, 1252), (17, 4, 3, 955)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c3_pass :
    ∀ e ∈ tableRppWLin_17_s1_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1251), (17, 5, 1, 1251), (17, 5, 2, 1251), (17, 5, 3, 1251), (17, 5, 4, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c4_pass :
    ∀ e ∈ tableRppWLin_17_s1_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1217), (17, 6, 1, 1217), (17, 6, 2, 1217), (17, 6, 3, 1217), (17, 6, 4, 1217),
   (17, 6, 5, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c5_pass :
    ∀ e ∈ tableRppWLin_17_s1_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1157), (17, 7, 1, 1157), (17, 7, 2, 1157), (17, 7, 3, 1157), (17, 7, 4, 1157),
   (17, 7, 5, 1157), (17, 7, 6, 961)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c6_pass :
    ∀ e ∈ tableRppWLin_17_s1_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1077), (17, 8, 1, 1077), (17, 8, 2, 1077), (17, 8, 3, 1077), (17, 8, 4, 1077),
   (17, 8, 5, 1077), (17, 8, 6, 1077), (17, 8, 7, 901)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c7_pass :
    ∀ e ∈ tableRppWLin_17_s1_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 981), (17, 9, 1, 981), (17, 9, 2, 981), (17, 9, 3, 981), (17, 9, 4, 981),
   (17, 9, 5, 981), (17, 9, 6, 981), (17, 9, 7, 981), (17, 9, 8, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c8_pass :
    ∀ e ∈ tableRppWLin_17_s1_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 872), (17, 10, 1, 872), (17, 10, 2, 872), (17, 10, 3, 872), (17, 10, 4, 872),
   (17, 10, 5, 872), (17, 10, 6, 872), (17, 10, 7, 872), (17, 10, 8, 872), (17, 10, 9, 725)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c9_pass :
    ∀ e ∈ tableRppWLin_17_s1_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 753), (17, 11, 1, 753), (17, 11, 2, 753), (17, 11, 3, 753), (17, 11, 4, 753),
   (17, 11, 5, 753), (17, 11, 6, 753), (17, 11, 7, 753), (17, 11, 8, 753), (17, 11, 9, 753),
   (17, 11, 10, 616)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c10_pass :
    ∀ e ∈ tableRppWLin_17_s1_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 627), (17, 12, 1, 627), (17, 12, 2, 627), (17, 12, 3, 627), (17, 12, 4, 627),
   (17, 12, 5, 627), (17, 12, 6, 627), (17, 12, 7, 627), (17, 12, 8, 627), (17, 12, 9, 627),
   (17, 12, 10, 627), (17, 12, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c11_pass :
    ∀ e ∈ tableRppWLin_17_s1_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 497), (17, 13, 1, 497), (17, 13, 2, 497), (17, 13, 3, 497), (17, 13, 4, 497),
   (17, 13, 5, 497), (17, 13, 6, 497), (17, 13, 7, 497), (17, 13, 8, 497), (17, 13, 9, 497),
   (17, 13, 10, 497), (17, 13, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c12_pass :
    ∀ e ∈ tableRppWLin_17_s1_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c13_pass :
    ∀ e ∈ tableRppWLin_17_s1_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 368), (17, 14, 1, 368), (17, 14, 2, 368), (17, 14, 3, 368), (17, 14, 4, 368),
   (17, 14, 5, 368), (17, 14, 6, 368), (17, 14, 7, 368), (17, 14, 8, 368), (17, 14, 9, 368),
   (17, 14, 10, 368), (17, 14, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c14_pass :
    ∀ e ∈ tableRppWLin_17_s1_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 325), (17, 14, 13, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c15_pass :
    ∀ e ∈ tableRppWLin_17_s1_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c16_pass :
    ∀ e ∈ tableRppWLin_17_s1_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 155), (17, 15, 14, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s1_c17_pass :
    ∀ e ∈ tableRppWLin_17_s1_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s1_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [7/10, 1/1]`, `M = 256`. -/
def tableRppWLin_17_s1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s1_c0, tableRppWLin_17_s1_c1, tableRppWLin_17_s1_c2, tableRppWLin_17_s1_c3, tableRppWLin_17_s1_c4, tableRppWLin_17_s1_c5, tableRppWLin_17_s1_c6, tableRppWLin_17_s1_c7, tableRppWLin_17_s1_c8, tableRppWLin_17_s1_c9, tableRppWLin_17_s1_c10, tableRppWLin_17_s1_c11, tableRppWLin_17_s1_c12, tableRppWLin_17_s1_c13, tableRppWLin_17_s1_c14, tableRppWLin_17_s1_c15, tableRppWLin_17_s1_c16, tableRppWLin_17_s1_c17].flatten

theorem tableRppWLin_17_s1_pass :
    ∀ e ∈ tableRppWLin_17_s1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_17_s1, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s1_c0_pass e hel
  · exact tableRppWLin_17_s1_c1_pass e hel
  · exact tableRppWLin_17_s1_c2_pass e hel
  · exact tableRppWLin_17_s1_c3_pass e hel
  · exact tableRppWLin_17_s1_c4_pass e hel
  · exact tableRppWLin_17_s1_c5_pass e hel
  · exact tableRppWLin_17_s1_c6_pass e hel
  · exact tableRppWLin_17_s1_c7_pass e hel
  · exact tableRppWLin_17_s1_c8_pass e hel
  · exact tableRppWLin_17_s1_c9_pass e hel
  · exact tableRppWLin_17_s1_c10_pass e hel
  · exact tableRppWLin_17_s1_c11_pass e hel
  · exact tableRppWLin_17_s1_c12_pass e hel
  · exact tableRppWLin_17_s1_c13_pass e hel
  · exact tableRppWLin_17_s1_c14_pass e hel
  · exact tableRppWLin_17_s1_c15_pass e hel
  · exact tableRppWLin_17_s1_c16_pass e hel
  · exact tableRppWLin_17_s1_c17_pass e hel

def tableRppWLin_17_s2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c0_pass :
    ∀ e ∈ tableRppWLin_17_s2_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1114), (17, 2, 1, 721)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c1_pass :
    ∀ e ∈ tableRppWLin_17_s2_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1211), (17, 3, 1, 1211), (17, 3, 2, 858)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c2_pass :
    ∀ e ∈ tableRppWLin_17_s2_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1252), (17, 4, 1, 1252), (17, 4, 2, 1252), (17, 4, 3, 955)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c3_pass :
    ∀ e ∈ tableRppWLin_17_s2_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1251), (17, 5, 1, 1251), (17, 5, 2, 1251), (17, 5, 3, 1251), (17, 5, 4, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c4_pass :
    ∀ e ∈ tableRppWLin_17_s2_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1217), (17, 6, 1, 1217), (17, 6, 2, 1217), (17, 6, 3, 1217), (17, 6, 4, 1217),
   (17, 6, 5, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c5_pass :
    ∀ e ∈ tableRppWLin_17_s2_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1157), (17, 7, 1, 1157), (17, 7, 2, 1157), (17, 7, 3, 1157), (17, 7, 4, 1157),
   (17, 7, 5, 1157), (17, 7, 6, 961)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c6_pass :
    ∀ e ∈ tableRppWLin_17_s2_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1077), (17, 8, 1, 1077), (17, 8, 2, 1077), (17, 8, 3, 1077), (17, 8, 4, 1077),
   (17, 8, 5, 1077), (17, 8, 6, 1077), (17, 8, 7, 901)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c7_pass :
    ∀ e ∈ tableRppWLin_17_s2_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 981), (17, 9, 1, 981), (17, 9, 2, 981), (17, 9, 3, 981), (17, 9, 4, 981),
   (17, 9, 5, 981), (17, 9, 6, 981), (17, 9, 7, 981), (17, 9, 8, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c8_pass :
    ∀ e ∈ tableRppWLin_17_s2_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 872), (17, 10, 1, 872), (17, 10, 2, 872), (17, 10, 3, 872), (17, 10, 4, 872),
   (17, 10, 5, 872), (17, 10, 6, 872), (17, 10, 7, 872), (17, 10, 8, 872), (17, 10, 9, 725)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c9_pass :
    ∀ e ∈ tableRppWLin_17_s2_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 753), (17, 11, 1, 753), (17, 11, 2, 753), (17, 11, 3, 753), (17, 11, 4, 753),
   (17, 11, 5, 753), (17, 11, 6, 753), (17, 11, 7, 753), (17, 11, 8, 753), (17, 11, 9, 753),
   (17, 11, 10, 616)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c10_pass :
    ∀ e ∈ tableRppWLin_17_s2_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 627), (17, 12, 1, 627), (17, 12, 2, 627), (17, 12, 3, 627), (17, 12, 4, 627),
   (17, 12, 5, 627), (17, 12, 6, 627), (17, 12, 7, 627), (17, 12, 8, 627), (17, 12, 9, 627),
   (17, 12, 10, 627), (17, 12, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c11_pass :
    ∀ e ∈ tableRppWLin_17_s2_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 497), (17, 13, 1, 497), (17, 13, 2, 497), (17, 13, 3, 497), (17, 13, 4, 497),
   (17, 13, 5, 497), (17, 13, 6, 497), (17, 13, 7, 497), (17, 13, 8, 497), (17, 13, 9, 497),
   (17, 13, 10, 497), (17, 13, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c12_pass :
    ∀ e ∈ tableRppWLin_17_s2_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c13_pass :
    ∀ e ∈ tableRppWLin_17_s2_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 368), (17, 14, 1, 368), (17, 14, 2, 368), (17, 14, 3, 368), (17, 14, 4, 368),
   (17, 14, 5, 368), (17, 14, 6, 368), (17, 14, 7, 368), (17, 14, 8, 368), (17, 14, 9, 368),
   (17, 14, 10, 368), (17, 14, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c14_pass :
    ∀ e ∈ tableRppWLin_17_s2_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 325), (17, 14, 13, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c15_pass :
    ∀ e ∈ tableRppWLin_17_s2_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c16_pass :
    ∀ e ∈ tableRppWLin_17_s2_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_17_s2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 155), (17, 15, 14, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s2_c17_pass :
    ∀ e ∈ tableRppWLin_17_s2_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s2_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [9/10, 1/1]`, `M = 256`. -/
def tableRppWLin_17_s2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s2_c0, tableRppWLin_17_s2_c1, tableRppWLin_17_s2_c2, tableRppWLin_17_s2_c3, tableRppWLin_17_s2_c4, tableRppWLin_17_s2_c5, tableRppWLin_17_s2_c6, tableRppWLin_17_s2_c7, tableRppWLin_17_s2_c8, tableRppWLin_17_s2_c9, tableRppWLin_17_s2_c10, tableRppWLin_17_s2_c11, tableRppWLin_17_s2_c12, tableRppWLin_17_s2_c13, tableRppWLin_17_s2_c14, tableRppWLin_17_s2_c15, tableRppWLin_17_s2_c16, tableRppWLin_17_s2_c17].flatten

theorem tableRppWLin_17_s2_pass :
    ∀ e ∈ tableRppWLin_17_s2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_17_s2, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s2_c0_pass e hel
  · exact tableRppWLin_17_s2_c1_pass e hel
  · exact tableRppWLin_17_s2_c2_pass e hel
  · exact tableRppWLin_17_s2_c3_pass e hel
  · exact tableRppWLin_17_s2_c4_pass e hel
  · exact tableRppWLin_17_s2_c5_pass e hel
  · exact tableRppWLin_17_s2_c6_pass e hel
  · exact tableRppWLin_17_s2_c7_pass e hel
  · exact tableRppWLin_17_s2_c8_pass e hel
  · exact tableRppWLin_17_s2_c9_pass e hel
  · exact tableRppWLin_17_s2_c10_pass e hel
  · exact tableRppWLin_17_s2_c11_pass e hel
  · exact tableRppWLin_17_s2_c12_pass e hel
  · exact tableRppWLin_17_s2_c13_pass e hel
  · exact tableRppWLin_17_s2_c14_pass e hel
  · exact tableRppWLin_17_s2_c15_pass e hel
  · exact tableRppWLin_17_s2_c16_pass e hel
  · exact tableRppWLin_17_s2_c17_pass e hel

def tableRppWLin_17_s3_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c0_pass :
    ∀ e ∈ tableRppWLin_17_s3_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1114), (17, 2, 1, 737)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c1_pass :
    ∀ e ∈ tableRppWLin_17_s3_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1210), (17, 3, 1, 1210), (17, 3, 2, 858)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c2_pass :
    ∀ e ∈ tableRppWLin_17_s3_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1251), (17, 4, 1, 1251), (17, 4, 2, 1251), (17, 4, 3, 954)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c3_pass :
    ∀ e ∈ tableRppWLin_17_s3_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1250), (17, 5, 1, 1250), (17, 5, 2, 1250), (17, 5, 3, 1250), (17, 5, 4, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c4_pass :
    ∀ e ∈ tableRppWLin_17_s3_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c4 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1216), (17, 6, 1, 1216), (17, 6, 2, 1216), (17, 6, 3, 1216), (17, 6, 4, 1216),
   (17, 6, 5, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c5_pass :
    ∀ e ∈ tableRppWLin_17_s3_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c5 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1157), (17, 7, 1, 1157), (17, 7, 2, 1157), (17, 7, 3, 1157), (17, 7, 4, 1157),
   (17, 7, 5, 1157), (17, 7, 6, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c6_pass :
    ∀ e ∈ tableRppWLin_17_s3_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c6 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1077), (17, 8, 1, 1077), (17, 8, 2, 1077), (17, 8, 3, 1077), (17, 8, 4, 1077),
   (17, 8, 5, 1077), (17, 8, 6, 1077), (17, 8, 7, 901)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c7_pass :
    ∀ e ∈ tableRppWLin_17_s3_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c7 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 980), (17, 9, 1, 980), (17, 9, 2, 980), (17, 9, 3, 980), (17, 9, 4, 980),
   (17, 9, 5, 980), (17, 9, 6, 980), (17, 9, 7, 980), (17, 9, 8, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c8_pass :
    ∀ e ∈ tableRppWLin_17_s3_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c8 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 871), (17, 10, 1, 871), (17, 10, 2, 871), (17, 10, 3, 871), (17, 10, 4, 871),
   (17, 10, 5, 871), (17, 10, 6, 871), (17, 10, 7, 871), (17, 10, 8, 871), (17, 10, 9, 724)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c9_pass :
    ∀ e ∈ tableRppWLin_17_s3_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c9 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 752), (17, 11, 1, 752), (17, 11, 2, 752), (17, 11, 3, 752), (17, 11, 4, 752),
   (17, 11, 5, 752), (17, 11, 6, 752), (17, 11, 7, 752), (17, 11, 8, 752), (17, 11, 9, 752),
   (17, 11, 10, 615)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c10_pass :
    ∀ e ∈ tableRppWLin_17_s3_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c10 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 626), (17, 12, 1, 626), (17, 12, 2, 626), (17, 12, 3, 626), (17, 12, 4, 626),
   (17, 12, 5, 626), (17, 12, 6, 626), (17, 12, 7, 626), (17, 12, 8, 626), (17, 12, 9, 626),
   (17, 12, 10, 626), (17, 12, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c11_pass :
    ∀ e ∈ tableRppWLin_17_s3_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c11 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 496), (17, 13, 1, 496), (17, 13, 2, 496), (17, 13, 3, 496), (17, 13, 4, 496),
   (17, 13, 5, 496), (17, 13, 6, 496), (17, 13, 7, 496), (17, 13, 8, 496), (17, 13, 9, 496),
   (17, 13, 10, 496), (17, 13, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c12_pass :
    ∀ e ∈ tableRppWLin_17_s3_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c12 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c13_pass :
    ∀ e ∈ tableRppWLin_17_s3_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c13 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 367), (17, 14, 1, 367), (17, 14, 2, 367), (17, 14, 3, 367), (17, 14, 4, 367),
   (17, 14, 5, 367), (17, 14, 6, 367), (17, 14, 7, 367), (17, 14, 8, 367), (17, 14, 9, 367),
   (17, 14, 10, 367), (17, 14, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c14_pass :
    ∀ e ∈ tableRppWLin_17_s3_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c14 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 324), (17, 14, 13, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c15_pass :
    ∀ e ∈ tableRppWLin_17_s3_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c15 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c16_pass :
    ∀ e ∈ tableRppWLin_17_s3_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c16 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s3_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 154), (17, 15, 14, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s3_c17_pass :
    ∀ e ∈ tableRppWLin_17_s3_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s3_c17 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [1/1, 23/20]`, `M = 256`. -/
def tableRppWLin_17_s3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s3_c0, tableRppWLin_17_s3_c1, tableRppWLin_17_s3_c2, tableRppWLin_17_s3_c3, tableRppWLin_17_s3_c4, tableRppWLin_17_s3_c5, tableRppWLin_17_s3_c6, tableRppWLin_17_s3_c7, tableRppWLin_17_s3_c8, tableRppWLin_17_s3_c9, tableRppWLin_17_s3_c10, tableRppWLin_17_s3_c11, tableRppWLin_17_s3_c12, tableRppWLin_17_s3_c13, tableRppWLin_17_s3_c14, tableRppWLin_17_s3_c15, tableRppWLin_17_s3_c16, tableRppWLin_17_s3_c17].flatten

theorem tableRppWLin_17_s3_pass :
    ∀ e ∈ tableRppWLin_17_s3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s3, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s3_c0_pass e hel
  · exact tableRppWLin_17_s3_c1_pass e hel
  · exact tableRppWLin_17_s3_c2_pass e hel
  · exact tableRppWLin_17_s3_c3_pass e hel
  · exact tableRppWLin_17_s3_c4_pass e hel
  · exact tableRppWLin_17_s3_c5_pass e hel
  · exact tableRppWLin_17_s3_c6_pass e hel
  · exact tableRppWLin_17_s3_c7_pass e hel
  · exact tableRppWLin_17_s3_c8_pass e hel
  · exact tableRppWLin_17_s3_c9_pass e hel
  · exact tableRppWLin_17_s3_c10_pass e hel
  · exact tableRppWLin_17_s3_c11_pass e hel
  · exact tableRppWLin_17_s3_c12_pass e hel
  · exact tableRppWLin_17_s3_c13_pass e hel
  · exact tableRppWLin_17_s3_c14_pass e hel
  · exact tableRppWLin_17_s3_c15_pass e hel
  · exact tableRppWLin_17_s3_c16_pass e hel
  · exact tableRppWLin_17_s3_c17_pass e hel

def tableRppWLin_17_s4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c0_pass :
    ∀ e ∈ tableRppWLin_17_s4_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 755)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c1_pass :
    ∀ e ∈ tableRppWLin_17_s4_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1210), (17, 3, 1, 1210), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c2_pass :
    ∀ e ∈ tableRppWLin_17_s4_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1251), (17, 4, 1, 1251), (17, 4, 2, 1251), (17, 4, 3, 954)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c3_pass :
    ∀ e ∈ tableRppWLin_17_s4_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1250), (17, 5, 1, 1250), (17, 5, 2, 1250), (17, 5, 3, 1250), (17, 5, 4, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c4_pass :
    ∀ e ∈ tableRppWLin_17_s4_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1216), (17, 6, 1, 1216), (17, 6, 2, 1216), (17, 6, 3, 1216), (17, 6, 4, 1216),
   (17, 6, 5, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c5_pass :
    ∀ e ∈ tableRppWLin_17_s4_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1156), (17, 7, 1, 1156), (17, 7, 2, 1156), (17, 7, 3, 1156), (17, 7, 4, 1156),
   (17, 7, 5, 1156), (17, 7, 6, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c6_pass :
    ∀ e ∈ tableRppWLin_17_s4_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1076), (17, 8, 1, 1076), (17, 8, 2, 1076), (17, 8, 3, 1076), (17, 8, 4, 1076),
   (17, 8, 5, 1076), (17, 8, 6, 1076), (17, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c7_pass :
    ∀ e ∈ tableRppWLin_17_s4_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 979), (17, 9, 1, 979), (17, 9, 2, 979), (17, 9, 3, 979), (17, 9, 4, 979),
   (17, 9, 5, 979), (17, 9, 6, 979), (17, 9, 7, 979), (17, 9, 8, 820)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c8_pass :
    ∀ e ∈ tableRppWLin_17_s4_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 870), (17, 10, 1, 870), (17, 10, 2, 870), (17, 10, 3, 870), (17, 10, 4, 870),
   (17, 10, 5, 870), (17, 10, 6, 870), (17, 10, 7, 870), (17, 10, 8, 870), (17, 10, 9, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c9_pass :
    ∀ e ∈ tableRppWLin_17_s4_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 751), (17, 11, 1, 751), (17, 11, 2, 751), (17, 11, 3, 751), (17, 11, 4, 751),
   (17, 11, 5, 751), (17, 11, 6, 751), (17, 11, 7, 751), (17, 11, 8, 751), (17, 11, 9, 751),
   (17, 11, 10, 614)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c10_pass :
    ∀ e ∈ tableRppWLin_17_s4_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 625), (17, 12, 1, 625), (17, 12, 2, 625), (17, 12, 3, 625), (17, 12, 4, 625),
   (17, 12, 5, 625), (17, 12, 6, 625), (17, 12, 7, 625), (17, 12, 8, 625), (17, 12, 9, 625),
   (17, 12, 10, 625), (17, 12, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c11_pass :
    ∀ e ∈ tableRppWLin_17_s4_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 495), (17, 13, 1, 495), (17, 13, 2, 495), (17, 13, 3, 495), (17, 13, 4, 495),
   (17, 13, 5, 495), (17, 13, 6, 495), (17, 13, 7, 495), (17, 13, 8, 495), (17, 13, 9, 495),
   (17, 13, 10, 495), (17, 13, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c12_pass :
    ∀ e ∈ tableRppWLin_17_s4_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c13_pass :
    ∀ e ∈ tableRppWLin_17_s4_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 366), (17, 14, 1, 366), (17, 14, 2, 366), (17, 14, 3, 366), (17, 14, 4, 366),
   (17, 14, 5, 366), (17, 14, 6, 366), (17, 14, 7, 366), (17, 14, 8, 366), (17, 14, 9, 366),
   (17, 14, 10, 366), (17, 14, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c14_pass :
    ∀ e ∈ tableRppWLin_17_s4_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 323), (17, 14, 13, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c15_pass :
    ∀ e ∈ tableRppWLin_17_s4_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c16_pass :
    ∀ e ∈ tableRppWLin_17_s4_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s4_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 153), (17, 15, 14, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s4_c17_pass :
    ∀ e ∈ tableRppWLin_17_s4_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s4_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [23/20, 5/4]`, `M = 256`. -/
def tableRppWLin_17_s4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s4_c0, tableRppWLin_17_s4_c1, tableRppWLin_17_s4_c2, tableRppWLin_17_s4_c3, tableRppWLin_17_s4_c4, tableRppWLin_17_s4_c5, tableRppWLin_17_s4_c6, tableRppWLin_17_s4_c7, tableRppWLin_17_s4_c8, tableRppWLin_17_s4_c9, tableRppWLin_17_s4_c10, tableRppWLin_17_s4_c11, tableRppWLin_17_s4_c12, tableRppWLin_17_s4_c13, tableRppWLin_17_s4_c14, tableRppWLin_17_s4_c15, tableRppWLin_17_s4_c16, tableRppWLin_17_s4_c17].flatten

theorem tableRppWLin_17_s4_pass :
    ∀ e ∈ tableRppWLin_17_s4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_17_s4, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s4_c0_pass e hel
  · exact tableRppWLin_17_s4_c1_pass e hel
  · exact tableRppWLin_17_s4_c2_pass e hel
  · exact tableRppWLin_17_s4_c3_pass e hel
  · exact tableRppWLin_17_s4_c4_pass e hel
  · exact tableRppWLin_17_s4_c5_pass e hel
  · exact tableRppWLin_17_s4_c6_pass e hel
  · exact tableRppWLin_17_s4_c7_pass e hel
  · exact tableRppWLin_17_s4_c8_pass e hel
  · exact tableRppWLin_17_s4_c9_pass e hel
  · exact tableRppWLin_17_s4_c10_pass e hel
  · exact tableRppWLin_17_s4_c11_pass e hel
  · exact tableRppWLin_17_s4_c12_pass e hel
  · exact tableRppWLin_17_s4_c13_pass e hel
  · exact tableRppWLin_17_s4_c14_pass e hel
  · exact tableRppWLin_17_s4_c15_pass e hel
  · exact tableRppWLin_17_s4_c16_pass e hel
  · exact tableRppWLin_17_s4_c17_pass e hel

def tableRppWLin_17_s5_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c0_pass :
    ∀ e ∈ tableRppWLin_17_s5_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 766)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c1_pass :
    ∀ e ∈ tableRppWLin_17_s5_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1210), (17, 3, 1, 1210), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c2_pass :
    ∀ e ∈ tableRppWLin_17_s5_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1251), (17, 4, 1, 1251), (17, 4, 2, 1251), (17, 4, 3, 954)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c3_pass :
    ∀ e ∈ tableRppWLin_17_s5_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1250), (17, 5, 1, 1250), (17, 5, 2, 1250), (17, 5, 3, 1250), (17, 5, 4, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c4_pass :
    ∀ e ∈ tableRppWLin_17_s5_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1216), (17, 6, 1, 1216), (17, 6, 2, 1216), (17, 6, 3, 1216), (17, 6, 4, 1216),
   (17, 6, 5, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c5_pass :
    ∀ e ∈ tableRppWLin_17_s5_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1156), (17, 7, 1, 1156), (17, 7, 2, 1156), (17, 7, 3, 1156), (17, 7, 4, 1156),
   (17, 7, 5, 1156), (17, 7, 6, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c6_pass :
    ∀ e ∈ tableRppWLin_17_s5_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1076), (17, 8, 1, 1076), (17, 8, 2, 1076), (17, 8, 3, 1076), (17, 8, 4, 1076),
   (17, 8, 5, 1076), (17, 8, 6, 1076), (17, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c7_pass :
    ∀ e ∈ tableRppWLin_17_s5_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 979), (17, 9, 1, 979), (17, 9, 2, 979), (17, 9, 3, 979), (17, 9, 4, 979),
   (17, 9, 5, 979), (17, 9, 6, 979), (17, 9, 7, 979), (17, 9, 8, 820)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c8_pass :
    ∀ e ∈ tableRppWLin_17_s5_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 870), (17, 10, 1, 870), (17, 10, 2, 870), (17, 10, 3, 870), (17, 10, 4, 870),
   (17, 10, 5, 870), (17, 10, 6, 870), (17, 10, 7, 870), (17, 10, 8, 870), (17, 10, 9, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c9_pass :
    ∀ e ∈ tableRppWLin_17_s5_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 751), (17, 11, 1, 751), (17, 11, 2, 751), (17, 11, 3, 751), (17, 11, 4, 751),
   (17, 11, 5, 751), (17, 11, 6, 751), (17, 11, 7, 751), (17, 11, 8, 751), (17, 11, 9, 751),
   (17, 11, 10, 614)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c10_pass :
    ∀ e ∈ tableRppWLin_17_s5_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 625), (17, 12, 1, 625), (17, 12, 2, 625), (17, 12, 3, 625), (17, 12, 4, 625),
   (17, 12, 5, 625), (17, 12, 6, 625), (17, 12, 7, 625), (17, 12, 8, 625), (17, 12, 9, 625),
   (17, 12, 10, 625), (17, 12, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c11_pass :
    ∀ e ∈ tableRppWLin_17_s5_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 495), (17, 13, 1, 495), (17, 13, 2, 495), (17, 13, 3, 495), (17, 13, 4, 495),
   (17, 13, 5, 495), (17, 13, 6, 495), (17, 13, 7, 495), (17, 13, 8, 495), (17, 13, 9, 495),
   (17, 13, 10, 495), (17, 13, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c12_pass :
    ∀ e ∈ tableRppWLin_17_s5_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c13_pass :
    ∀ e ∈ tableRppWLin_17_s5_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 365), (17, 14, 1, 365), (17, 14, 2, 365), (17, 14, 3, 365), (17, 14, 4, 365),
   (17, 14, 5, 365), (17, 14, 6, 365), (17, 14, 7, 365), (17, 14, 8, 365), (17, 14, 9, 365),
   (17, 14, 10, 365), (17, 14, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c14_pass :
    ∀ e ∈ tableRppWLin_17_s5_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 323), (17, 14, 13, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c15_pass :
    ∀ e ∈ tableRppWLin_17_s5_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c16_pass :
    ∀ e ∈ tableRppWLin_17_s5_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s5_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 152), (17, 15, 14, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s5_c17_pass :
    ∀ e ∈ tableRppWLin_17_s5_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s5_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [5/4, 13/10]`, `M = 256`. -/
def tableRppWLin_17_s5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s5_c0, tableRppWLin_17_s5_c1, tableRppWLin_17_s5_c2, tableRppWLin_17_s5_c3, tableRppWLin_17_s5_c4, tableRppWLin_17_s5_c5, tableRppWLin_17_s5_c6, tableRppWLin_17_s5_c7, tableRppWLin_17_s5_c8, tableRppWLin_17_s5_c9, tableRppWLin_17_s5_c10, tableRppWLin_17_s5_c11, tableRppWLin_17_s5_c12, tableRppWLin_17_s5_c13, tableRppWLin_17_s5_c14, tableRppWLin_17_s5_c15, tableRppWLin_17_s5_c16, tableRppWLin_17_s5_c17].flatten

theorem tableRppWLin_17_s5_pass :
    ∀ e ∈ tableRppWLin_17_s5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((13 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s5, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s5_c0_pass e hel
  · exact tableRppWLin_17_s5_c1_pass e hel
  · exact tableRppWLin_17_s5_c2_pass e hel
  · exact tableRppWLin_17_s5_c3_pass e hel
  · exact tableRppWLin_17_s5_c4_pass e hel
  · exact tableRppWLin_17_s5_c5_pass e hel
  · exact tableRppWLin_17_s5_c6_pass e hel
  · exact tableRppWLin_17_s5_c7_pass e hel
  · exact tableRppWLin_17_s5_c8_pass e hel
  · exact tableRppWLin_17_s5_c9_pass e hel
  · exact tableRppWLin_17_s5_c10_pass e hel
  · exact tableRppWLin_17_s5_c11_pass e hel
  · exact tableRppWLin_17_s5_c12_pass e hel
  · exact tableRppWLin_17_s5_c13_pass e hel
  · exact tableRppWLin_17_s5_c14_pass e hel
  · exact tableRppWLin_17_s5_c15_pass e hel
  · exact tableRppWLin_17_s5_c16_pass e hel
  · exact tableRppWLin_17_s5_c17_pass e hel

def tableRppWLin_17_s6_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c0_pass :
    ∀ e ∈ tableRppWLin_17_s6_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 766)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c1_pass :
    ∀ e ∈ tableRppWLin_17_s6_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1209), (17, 3, 1, 1209), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c2_pass :
    ∀ e ∈ tableRppWLin_17_s6_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1251), (17, 4, 1, 1251), (17, 4, 2, 1251), (17, 4, 3, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c3_pass :
    ∀ e ∈ tableRppWLin_17_s6_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1249), (17, 5, 1, 1249), (17, 5, 2, 1249), (17, 5, 3, 1249), (17, 5, 4, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c4_pass :
    ∀ e ∈ tableRppWLin_17_s6_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1216), (17, 6, 1, 1216), (17, 6, 2, 1216), (17, 6, 3, 1216), (17, 6, 4, 1216),
   (17, 6, 5, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c5_pass :
    ∀ e ∈ tableRppWLin_17_s6_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1156), (17, 7, 1, 1156), (17, 7, 2, 1156), (17, 7, 3, 1156), (17, 7, 4, 1156),
   (17, 7, 5, 1156), (17, 7, 6, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c6_pass :
    ∀ e ∈ tableRppWLin_17_s6_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1076), (17, 8, 1, 1076), (17, 8, 2, 1076), (17, 8, 3, 1076), (17, 8, 4, 1076),
   (17, 8, 5, 1076), (17, 8, 6, 1076), (17, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c7_pass :
    ∀ e ∈ tableRppWLin_17_s6_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 979), (17, 9, 1, 979), (17, 9, 2, 979), (17, 9, 3, 979), (17, 9, 4, 979),
   (17, 9, 5, 979), (17, 9, 6, 979), (17, 9, 7, 979), (17, 9, 8, 820)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c8_pass :
    ∀ e ∈ tableRppWLin_17_s6_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 870), (17, 10, 1, 870), (17, 10, 2, 870), (17, 10, 3, 870), (17, 10, 4, 870),
   (17, 10, 5, 870), (17, 10, 6, 870), (17, 10, 7, 870), (17, 10, 8, 870), (17, 10, 9, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c9_pass :
    ∀ e ∈ tableRppWLin_17_s6_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 750), (17, 11, 1, 750), (17, 11, 2, 750), (17, 11, 3, 750), (17, 11, 4, 750),
   (17, 11, 5, 750), (17, 11, 6, 750), (17, 11, 7, 750), (17, 11, 8, 750), (17, 11, 9, 750),
   (17, 11, 10, 614)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c10_pass :
    ∀ e ∈ tableRppWLin_17_s6_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 624), (17, 12, 1, 624), (17, 12, 2, 624), (17, 12, 3, 624), (17, 12, 4, 624),
   (17, 12, 5, 624), (17, 12, 6, 624), (17, 12, 7, 624), (17, 12, 8, 624), (17, 12, 9, 624),
   (17, 12, 10, 624), (17, 12, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c11_pass :
    ∀ e ∈ tableRppWLin_17_s6_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 495), (17, 13, 1, 495), (17, 13, 2, 495), (17, 13, 3, 495), (17, 13, 4, 495),
   (17, 13, 5, 495), (17, 13, 6, 495), (17, 13, 7, 495), (17, 13, 8, 495), (17, 13, 9, 495),
   (17, 13, 10, 495), (17, 13, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c12_pass :
    ∀ e ∈ tableRppWLin_17_s6_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c13_pass :
    ∀ e ∈ tableRppWLin_17_s6_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 365), (17, 14, 1, 365), (17, 14, 2, 365), (17, 14, 3, 365), (17, 14, 4, 365),
   (17, 14, 5, 365), (17, 14, 6, 365), (17, 14, 7, 365), (17, 14, 8, 365), (17, 14, 9, 365),
   (17, 14, 10, 365), (17, 14, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c14_pass :
    ∀ e ∈ tableRppWLin_17_s6_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 322), (17, 14, 13, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c15_pass :
    ∀ e ∈ tableRppWLin_17_s6_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c16_pass :
    ∀ e ∈ tableRppWLin_17_s6_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s6_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 152), (17, 15, 14, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s6_c17_pass :
    ∀ e ∈ tableRppWLin_17_s6_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s6_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [5/4, 27/20]`, `M = 256`. -/
def tableRppWLin_17_s6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s6_c0, tableRppWLin_17_s6_c1, tableRppWLin_17_s6_c2, tableRppWLin_17_s6_c3, tableRppWLin_17_s6_c4, tableRppWLin_17_s6_c5, tableRppWLin_17_s6_c6, tableRppWLin_17_s6_c7, tableRppWLin_17_s6_c8, tableRppWLin_17_s6_c9, tableRppWLin_17_s6_c10, tableRppWLin_17_s6_c11, tableRppWLin_17_s6_c12, tableRppWLin_17_s6_c13, tableRppWLin_17_s6_c14, tableRppWLin_17_s6_c15, tableRppWLin_17_s6_c16, tableRppWLin_17_s6_c17].flatten

theorem tableRppWLin_17_s6_pass :
    ∀ e ∈ tableRppWLin_17_s6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s6, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s6_c0_pass e hel
  · exact tableRppWLin_17_s6_c1_pass e hel
  · exact tableRppWLin_17_s6_c2_pass e hel
  · exact tableRppWLin_17_s6_c3_pass e hel
  · exact tableRppWLin_17_s6_c4_pass e hel
  · exact tableRppWLin_17_s6_c5_pass e hel
  · exact tableRppWLin_17_s6_c6_pass e hel
  · exact tableRppWLin_17_s6_c7_pass e hel
  · exact tableRppWLin_17_s6_c8_pass e hel
  · exact tableRppWLin_17_s6_c9_pass e hel
  · exact tableRppWLin_17_s6_c10_pass e hel
  · exact tableRppWLin_17_s6_c11_pass e hel
  · exact tableRppWLin_17_s6_c12_pass e hel
  · exact tableRppWLin_17_s6_c13_pass e hel
  · exact tableRppWLin_17_s6_c14_pass e hel
  · exact tableRppWLin_17_s6_c15_pass e hel
  · exact tableRppWLin_17_s6_c16_pass e hel
  · exact tableRppWLin_17_s6_c17_pass e hel

def tableRppWLin_17_s7_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c0_pass :
    ∀ e ∈ tableRppWLin_17_s7_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 770)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c1_pass :
    ∀ e ∈ tableRppWLin_17_s7_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1209), (17, 3, 1, 1209), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c2_pass :
    ∀ e ∈ tableRppWLin_17_s7_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1251), (17, 4, 1, 1251), (17, 4, 2, 1251), (17, 4, 3, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c3_pass :
    ∀ e ∈ tableRppWLin_17_s7_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1249), (17, 5, 1, 1249), (17, 5, 2, 1249), (17, 5, 3, 1249), (17, 5, 4, 995)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c4_pass :
    ∀ e ∈ tableRppWLin_17_s7_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1216), (17, 6, 1, 1216), (17, 6, 2, 1216), (17, 6, 3, 1216), (17, 6, 4, 1216),
   (17, 6, 5, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c5_pass :
    ∀ e ∈ tableRppWLin_17_s7_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1156), (17, 7, 1, 1156), (17, 7, 2, 1156), (17, 7, 3, 1156), (17, 7, 4, 1156),
   (17, 7, 5, 1156), (17, 7, 6, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c6_pass :
    ∀ e ∈ tableRppWLin_17_s7_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1076), (17, 8, 1, 1076), (17, 8, 2, 1076), (17, 8, 3, 1076), (17, 8, 4, 1076),
   (17, 8, 5, 1076), (17, 8, 6, 1076), (17, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c7_pass :
    ∀ e ∈ tableRppWLin_17_s7_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 979), (17, 9, 1, 979), (17, 9, 2, 979), (17, 9, 3, 979), (17, 9, 4, 979),
   (17, 9, 5, 979), (17, 9, 6, 979), (17, 9, 7, 979), (17, 9, 8, 820)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c8_pass :
    ∀ e ∈ tableRppWLin_17_s7_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 870), (17, 10, 1, 870), (17, 10, 2, 870), (17, 10, 3, 870), (17, 10, 4, 870),
   (17, 10, 5, 870), (17, 10, 6, 870), (17, 10, 7, 870), (17, 10, 8, 870), (17, 10, 9, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c9_pass :
    ∀ e ∈ tableRppWLin_17_s7_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 750), (17, 11, 1, 750), (17, 11, 2, 750), (17, 11, 3, 750), (17, 11, 4, 750),
   (17, 11, 5, 750), (17, 11, 6, 750), (17, 11, 7, 750), (17, 11, 8, 750), (17, 11, 9, 750),
   (17, 11, 10, 614)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c10_pass :
    ∀ e ∈ tableRppWLin_17_s7_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 624), (17, 12, 1, 624), (17, 12, 2, 624), (17, 12, 3, 624), (17, 12, 4, 624),
   (17, 12, 5, 624), (17, 12, 6, 624), (17, 12, 7, 624), (17, 12, 8, 624), (17, 12, 9, 624),
   (17, 12, 10, 624), (17, 12, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c11_pass :
    ∀ e ∈ tableRppWLin_17_s7_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 495), (17, 13, 1, 495), (17, 13, 2, 495), (17, 13, 3, 495), (17, 13, 4, 495),
   (17, 13, 5, 495), (17, 13, 6, 495), (17, 13, 7, 495), (17, 13, 8, 495), (17, 13, 9, 495),
   (17, 13, 10, 495), (17, 13, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c12_pass :
    ∀ e ∈ tableRppWLin_17_s7_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c13_pass :
    ∀ e ∈ tableRppWLin_17_s7_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 365), (17, 14, 1, 365), (17, 14, 2, 365), (17, 14, 3, 365), (17, 14, 4, 365),
   (17, 14, 5, 365), (17, 14, 6, 365), (17, 14, 7, 365), (17, 14, 8, 365), (17, 14, 9, 365),
   (17, 14, 10, 365), (17, 14, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c14_pass :
    ∀ e ∈ tableRppWLin_17_s7_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 322), (17, 14, 13, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c15_pass :
    ∀ e ∈ tableRppWLin_17_s7_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c15 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c16_pass :
    ∀ e ∈ tableRppWLin_17_s7_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c16 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s7_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 152), (17, 15, 14, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s7_c17_pass :
    ∀ e ∈ tableRppWLin_17_s7_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 13 10 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s7_c17 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((13 : ℚ) / 10) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [13/10, 27/20]`, `M = 256`. -/
def tableRppWLin_17_s7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s7_c0, tableRppWLin_17_s7_c1, tableRppWLin_17_s7_c2, tableRppWLin_17_s7_c3, tableRppWLin_17_s7_c4, tableRppWLin_17_s7_c5, tableRppWLin_17_s7_c6, tableRppWLin_17_s7_c7, tableRppWLin_17_s7_c8, tableRppWLin_17_s7_c9, tableRppWLin_17_s7_c10, tableRppWLin_17_s7_c11, tableRppWLin_17_s7_c12, tableRppWLin_17_s7_c13, tableRppWLin_17_s7_c14, tableRppWLin_17_s7_c15, tableRppWLin_17_s7_c16, tableRppWLin_17_s7_c17].flatten

theorem tableRppWLin_17_s7_pass :
    ∀ e ∈ tableRppWLin_17_s7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((13 : ℚ) / 10) ((27 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s7, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s7_c0_pass e hel
  · exact tableRppWLin_17_s7_c1_pass e hel
  · exact tableRppWLin_17_s7_c2_pass e hel
  · exact tableRppWLin_17_s7_c3_pass e hel
  · exact tableRppWLin_17_s7_c4_pass e hel
  · exact tableRppWLin_17_s7_c5_pass e hel
  · exact tableRppWLin_17_s7_c6_pass e hel
  · exact tableRppWLin_17_s7_c7_pass e hel
  · exact tableRppWLin_17_s7_c8_pass e hel
  · exact tableRppWLin_17_s7_c9_pass e hel
  · exact tableRppWLin_17_s7_c10_pass e hel
  · exact tableRppWLin_17_s7_c11_pass e hel
  · exact tableRppWLin_17_s7_c12_pass e hel
  · exact tableRppWLin_17_s7_c13_pass e hel
  · exact tableRppWLin_17_s7_c14_pass e hel
  · exact tableRppWLin_17_s7_c15_pass e hel
  · exact tableRppWLin_17_s7_c16_pass e hel
  · exact tableRppWLin_17_s7_c17_pass e hel

def tableRppWLin_17_s8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c0_pass :
    ∀ e ∈ tableRppWLin_17_s8_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 775)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c1_pass :
    ∀ e ∈ tableRppWLin_17_s8_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1209), (17, 3, 1, 1209), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c2_pass :
    ∀ e ∈ tableRppWLin_17_s8_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1250), (17, 4, 1, 1250), (17, 4, 2, 1250), (17, 4, 3, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c3_pass :
    ∀ e ∈ tableRppWLin_17_s8_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1249), (17, 5, 1, 1249), (17, 5, 2, 1249), (17, 5, 3, 1249), (17, 5, 4, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c4_pass :
    ∀ e ∈ tableRppWLin_17_s8_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1215), (17, 6, 1, 1215), (17, 6, 2, 1215), (17, 6, 3, 1215), (17, 6, 4, 1215),
   (17, 6, 5, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c5_pass :
    ∀ e ∈ tableRppWLin_17_s8_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1156), (17, 7, 1, 1156), (17, 7, 2, 1156), (17, 7, 3, 1156), (17, 7, 4, 1156),
   (17, 7, 5, 1156), (17, 7, 6, 959)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c6_pass :
    ∀ e ∈ tableRppWLin_17_s8_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1075), (17, 8, 1, 1075), (17, 8, 2, 1075), (17, 8, 3, 1075), (17, 8, 4, 1075),
   (17, 8, 5, 1075), (17, 8, 6, 1075), (17, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c7_pass :
    ∀ e ∈ tableRppWLin_17_s8_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 979), (17, 9, 1, 979), (17, 9, 2, 979), (17, 9, 3, 979), (17, 9, 4, 979),
   (17, 9, 5, 979), (17, 9, 6, 979), (17, 9, 7, 979), (17, 9, 8, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c8_pass :
    ∀ e ∈ tableRppWLin_17_s8_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 869), (17, 10, 1, 869), (17, 10, 2, 869), (17, 10, 3, 869), (17, 10, 4, 869),
   (17, 10, 5, 869), (17, 10, 6, 869), (17, 10, 7, 869), (17, 10, 8, 869), (17, 10, 9, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c9_pass :
    ∀ e ∈ tableRppWLin_17_s8_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 750), (17, 11, 1, 750), (17, 11, 2, 750), (17, 11, 3, 750), (17, 11, 4, 750),
   (17, 11, 5, 750), (17, 11, 6, 750), (17, 11, 7, 750), (17, 11, 8, 750), (17, 11, 9, 750),
   (17, 11, 10, 613)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c10_pass :
    ∀ e ∈ tableRppWLin_17_s8_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 624), (17, 12, 1, 624), (17, 12, 2, 624), (17, 12, 3, 624), (17, 12, 4, 624),
   (17, 12, 5, 624), (17, 12, 6, 624), (17, 12, 7, 624), (17, 12, 8, 624), (17, 12, 9, 624),
   (17, 12, 10, 624), (17, 12, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c11_pass :
    ∀ e ∈ tableRppWLin_17_s8_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 494), (17, 13, 1, 494), (17, 13, 2, 494), (17, 13, 3, 494), (17, 13, 4, 494),
   (17, 13, 5, 494), (17, 13, 6, 494), (17, 13, 7, 494), (17, 13, 8, 494), (17, 13, 9, 494),
   (17, 13, 10, 494), (17, 13, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c12_pass :
    ∀ e ∈ tableRppWLin_17_s8_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c13_pass :
    ∀ e ∈ tableRppWLin_17_s8_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 364), (17, 14, 1, 364), (17, 14, 2, 364), (17, 14, 3, 364), (17, 14, 4, 364),
   (17, 14, 5, 364), (17, 14, 6, 364), (17, 14, 7, 364), (17, 14, 8, 364), (17, 14, 9, 364),
   (17, 14, 10, 364), (17, 14, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c14_pass :
    ∀ e ∈ tableRppWLin_17_s8_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 322), (17, 14, 13, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c15_pass :
    ∀ e ∈ tableRppWLin_17_s8_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c16_pass :
    ∀ e ∈ tableRppWLin_17_s8_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 151), (17, 15, 14, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s8_c17_pass :
    ∀ e ∈ tableRppWLin_17_s8_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s8_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [27/20, 7/5]`, `M = 256`. -/
def tableRppWLin_17_s8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s8_c0, tableRppWLin_17_s8_c1, tableRppWLin_17_s8_c2, tableRppWLin_17_s8_c3, tableRppWLin_17_s8_c4, tableRppWLin_17_s8_c5, tableRppWLin_17_s8_c6, tableRppWLin_17_s8_c7, tableRppWLin_17_s8_c8, tableRppWLin_17_s8_c9, tableRppWLin_17_s8_c10, tableRppWLin_17_s8_c11, tableRppWLin_17_s8_c12, tableRppWLin_17_s8_c13, tableRppWLin_17_s8_c14, tableRppWLin_17_s8_c15, tableRppWLin_17_s8_c16, tableRppWLin_17_s8_c17].flatten

theorem tableRppWLin_17_s8_pass :
    ∀ e ∈ tableRppWLin_17_s8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_17_s8, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s8_c0_pass e hel
  · exact tableRppWLin_17_s8_c1_pass e hel
  · exact tableRppWLin_17_s8_c2_pass e hel
  · exact tableRppWLin_17_s8_c3_pass e hel
  · exact tableRppWLin_17_s8_c4_pass e hel
  · exact tableRppWLin_17_s8_c5_pass e hel
  · exact tableRppWLin_17_s8_c6_pass e hel
  · exact tableRppWLin_17_s8_c7_pass e hel
  · exact tableRppWLin_17_s8_c8_pass e hel
  · exact tableRppWLin_17_s8_c9_pass e hel
  · exact tableRppWLin_17_s8_c10_pass e hel
  · exact tableRppWLin_17_s8_c11_pass e hel
  · exact tableRppWLin_17_s8_c12_pass e hel
  · exact tableRppWLin_17_s8_c13_pass e hel
  · exact tableRppWLin_17_s8_c14_pass e hel
  · exact tableRppWLin_17_s8_c15_pass e hel
  · exact tableRppWLin_17_s8_c16_pass e hel
  · exact tableRppWLin_17_s8_c17_pass e hel

def tableRppWLin_17_s9_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c0_pass :
    ∀ e ∈ tableRppWLin_17_s9_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 779)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c1_pass :
    ∀ e ∈ tableRppWLin_17_s9_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1209), (17, 3, 1, 1209), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c2_pass :
    ∀ e ∈ tableRppWLin_17_s9_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1250), (17, 4, 1, 1250), (17, 4, 2, 1250), (17, 4, 3, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c3_pass :
    ∀ e ∈ tableRppWLin_17_s9_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1249), (17, 5, 1, 1249), (17, 5, 2, 1249), (17, 5, 3, 1249), (17, 5, 4, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c4_pass :
    ∀ e ∈ tableRppWLin_17_s9_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1215), (17, 6, 1, 1215), (17, 6, 2, 1215), (17, 6, 3, 1215), (17, 6, 4, 1215),
   (17, 6, 5, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c5_pass :
    ∀ e ∈ tableRppWLin_17_s9_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1155), (17, 7, 1, 1155), (17, 7, 2, 1155), (17, 7, 3, 1155), (17, 7, 4, 1155),
   (17, 7, 5, 1155), (17, 7, 6, 959)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c6_pass :
    ∀ e ∈ tableRppWLin_17_s9_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1075), (17, 8, 1, 1075), (17, 8, 2, 1075), (17, 8, 3, 1075), (17, 8, 4, 1075),
   (17, 8, 5, 1075), (17, 8, 6, 1075), (17, 8, 7, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c7_pass :
    ∀ e ∈ tableRppWLin_17_s9_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 978), (17, 9, 1, 978), (17, 9, 2, 978), (17, 9, 3, 978), (17, 9, 4, 978),
   (17, 9, 5, 978), (17, 9, 6, 978), (17, 9, 7, 978), (17, 9, 8, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c8_pass :
    ∀ e ∈ tableRppWLin_17_s9_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 869), (17, 10, 1, 869), (17, 10, 2, 869), (17, 10, 3, 869), (17, 10, 4, 869),
   (17, 10, 5, 869), (17, 10, 6, 869), (17, 10, 7, 869), (17, 10, 8, 869), (17, 10, 9, 722)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c9_pass :
    ∀ e ∈ tableRppWLin_17_s9_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 750), (17, 11, 1, 750), (17, 11, 2, 750), (17, 11, 3, 750), (17, 11, 4, 750),
   (17, 11, 5, 750), (17, 11, 6, 750), (17, 11, 7, 750), (17, 11, 8, 750), (17, 11, 9, 750),
   (17, 11, 10, 613)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c10_pass :
    ∀ e ∈ tableRppWLin_17_s9_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 624), (17, 12, 1, 624), (17, 12, 2, 624), (17, 12, 3, 624), (17, 12, 4, 624),
   (17, 12, 5, 624), (17, 12, 6, 624), (17, 12, 7, 624), (17, 12, 8, 624), (17, 12, 9, 624),
   (17, 12, 10, 624), (17, 12, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c11_pass :
    ∀ e ∈ tableRppWLin_17_s9_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 494), (17, 13, 1, 494), (17, 13, 2, 494), (17, 13, 3, 494), (17, 13, 4, 494),
   (17, 13, 5, 494), (17, 13, 6, 494), (17, 13, 7, 494), (17, 13, 8, 494), (17, 13, 9, 494),
   (17, 13, 10, 494), (17, 13, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c12_pass :
    ∀ e ∈ tableRppWLin_17_s9_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c13_pass :
    ∀ e ∈ tableRppWLin_17_s9_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 364), (17, 14, 1, 364), (17, 14, 2, 364), (17, 14, 3, 364), (17, 14, 4, 364),
   (17, 14, 5, 364), (17, 14, 6, 364), (17, 14, 7, 364), (17, 14, 8, 364), (17, 14, 9, 364),
   (17, 14, 10, 364), (17, 14, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c14_pass :
    ∀ e ∈ tableRppWLin_17_s9_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 322), (17, 14, 13, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c15_pass :
    ∀ e ∈ tableRppWLin_17_s9_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c16_pass :
    ∀ e ∈ tableRppWLin_17_s9_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s9_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 151), (17, 15, 14, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s9_c17_pass :
    ∀ e ∈ tableRppWLin_17_s9_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s9_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [7/5, 29/20]`, `M = 256`. -/
def tableRppWLin_17_s9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s9_c0, tableRppWLin_17_s9_c1, tableRppWLin_17_s9_c2, tableRppWLin_17_s9_c3, tableRppWLin_17_s9_c4, tableRppWLin_17_s9_c5, tableRppWLin_17_s9_c6, tableRppWLin_17_s9_c7, tableRppWLin_17_s9_c8, tableRppWLin_17_s9_c9, tableRppWLin_17_s9_c10, tableRppWLin_17_s9_c11, tableRppWLin_17_s9_c12, tableRppWLin_17_s9_c13, tableRppWLin_17_s9_c14, tableRppWLin_17_s9_c15, tableRppWLin_17_s9_c16, tableRppWLin_17_s9_c17].flatten

theorem tableRppWLin_17_s9_pass :
    ∀ e ∈ tableRppWLin_17_s9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s9, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s9_c0_pass e hel
  · exact tableRppWLin_17_s9_c1_pass e hel
  · exact tableRppWLin_17_s9_c2_pass e hel
  · exact tableRppWLin_17_s9_c3_pass e hel
  · exact tableRppWLin_17_s9_c4_pass e hel
  · exact tableRppWLin_17_s9_c5_pass e hel
  · exact tableRppWLin_17_s9_c6_pass e hel
  · exact tableRppWLin_17_s9_c7_pass e hel
  · exact tableRppWLin_17_s9_c8_pass e hel
  · exact tableRppWLin_17_s9_c9_pass e hel
  · exact tableRppWLin_17_s9_c10_pass e hel
  · exact tableRppWLin_17_s9_c11_pass e hel
  · exact tableRppWLin_17_s9_c12_pass e hel
  · exact tableRppWLin_17_s9_c13_pass e hel
  · exact tableRppWLin_17_s9_c14_pass e hel
  · exact tableRppWLin_17_s9_c15_pass e hel
  · exact tableRppWLin_17_s9_c16_pass e hel
  · exact tableRppWLin_17_s9_c17_pass e hel

def tableRppWLin_17_s10_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c0_pass :
    ∀ e ∈ tableRppWLin_17_s10_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1113), (17, 2, 1, 784)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c1_pass :
    ∀ e ∈ tableRppWLin_17_s10_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1209), (17, 3, 1, 1209), (17, 3, 2, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c2_pass :
    ∀ e ∈ tableRppWLin_17_s10_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1250), (17, 4, 1, 1250), (17, 4, 2, 1250), (17, 4, 3, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c3_pass :
    ∀ e ∈ tableRppWLin_17_s10_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1249), (17, 5, 1, 1249), (17, 5, 2, 1249), (17, 5, 3, 1249), (17, 5, 4, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c4_pass :
    ∀ e ∈ tableRppWLin_17_s10_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1215), (17, 6, 1, 1215), (17, 6, 2, 1215), (17, 6, 3, 1215), (17, 6, 4, 1215),
   (17, 6, 5, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c5_pass :
    ∀ e ∈ tableRppWLin_17_s10_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1155), (17, 7, 1, 1155), (17, 7, 2, 1155), (17, 7, 3, 1155), (17, 7, 4, 1155),
   (17, 7, 5, 1155), (17, 7, 6, 959)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c6_pass :
    ∀ e ∈ tableRppWLin_17_s10_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1075), (17, 8, 1, 1075), (17, 8, 2, 1075), (17, 8, 3, 1075), (17, 8, 4, 1075),
   (17, 8, 5, 1075), (17, 8, 6, 1075), (17, 8, 7, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c7_pass :
    ∀ e ∈ tableRppWLin_17_s10_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 978), (17, 9, 1, 978), (17, 9, 2, 978), (17, 9, 3, 978), (17, 9, 4, 978),
   (17, 9, 5, 978), (17, 9, 6, 978), (17, 9, 7, 978), (17, 9, 8, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c8_pass :
    ∀ e ∈ tableRppWLin_17_s10_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 869), (17, 10, 1, 869), (17, 10, 2, 869), (17, 10, 3, 869), (17, 10, 4, 869),
   (17, 10, 5, 869), (17, 10, 6, 869), (17, 10, 7, 869), (17, 10, 8, 869), (17, 10, 9, 722)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c9_pass :
    ∀ e ∈ tableRppWLin_17_s10_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 750), (17, 11, 1, 750), (17, 11, 2, 750), (17, 11, 3, 750), (17, 11, 4, 750),
   (17, 11, 5, 750), (17, 11, 6, 750), (17, 11, 7, 750), (17, 11, 8, 750), (17, 11, 9, 750),
   (17, 11, 10, 613)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c10_pass :
    ∀ e ∈ tableRppWLin_17_s10_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 623), (17, 12, 1, 623), (17, 12, 2, 623), (17, 12, 3, 623), (17, 12, 4, 623),
   (17, 12, 5, 623), (17, 12, 6, 623), (17, 12, 7, 623), (17, 12, 8, 623), (17, 12, 9, 623),
   (17, 12, 10, 623), (17, 12, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c11_pass :
    ∀ e ∈ tableRppWLin_17_s10_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 494), (17, 13, 1, 494), (17, 13, 2, 494), (17, 13, 3, 494), (17, 13, 4, 494),
   (17, 13, 5, 494), (17, 13, 6, 494), (17, 13, 7, 494), (17, 13, 8, 494), (17, 13, 9, 494),
   (17, 13, 10, 494), (17, 13, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c12_pass :
    ∀ e ∈ tableRppWLin_17_s10_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c13_pass :
    ∀ e ∈ tableRppWLin_17_s10_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 364), (17, 14, 1, 364), (17, 14, 2, 364), (17, 14, 3, 364), (17, 14, 4, 364),
   (17, 14, 5, 364), (17, 14, 6, 364), (17, 14, 7, 364), (17, 14, 8, 364), (17, 14, 9, 364),
   (17, 14, 10, 364), (17, 14, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c14_pass :
    ∀ e ∈ tableRppWLin_17_s10_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 321), (17, 14, 13, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c15_pass :
    ∀ e ∈ tableRppWLin_17_s10_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c16_pass :
    ∀ e ∈ tableRppWLin_17_s10_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s10_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 151), (17, 15, 14, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s10_c17_pass :
    ∀ e ∈ tableRppWLin_17_s10_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s10_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [29/20, 3/2]`, `M = 256`. -/
def tableRppWLin_17_s10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s10_c0, tableRppWLin_17_s10_c1, tableRppWLin_17_s10_c2, tableRppWLin_17_s10_c3, tableRppWLin_17_s10_c4, tableRppWLin_17_s10_c5, tableRppWLin_17_s10_c6, tableRppWLin_17_s10_c7, tableRppWLin_17_s10_c8, tableRppWLin_17_s10_c9, tableRppWLin_17_s10_c10, tableRppWLin_17_s10_c11, tableRppWLin_17_s10_c12, tableRppWLin_17_s10_c13, tableRppWLin_17_s10_c14, tableRppWLin_17_s10_c15, tableRppWLin_17_s10_c16, tableRppWLin_17_s10_c17].flatten

theorem tableRppWLin_17_s10_pass :
    ∀ e ∈ tableRppWLin_17_s10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_17_s10, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s10_c0_pass e hel
  · exact tableRppWLin_17_s10_c1_pass e hel
  · exact tableRppWLin_17_s10_c2_pass e hel
  · exact tableRppWLin_17_s10_c3_pass e hel
  · exact tableRppWLin_17_s10_c4_pass e hel
  · exact tableRppWLin_17_s10_c5_pass e hel
  · exact tableRppWLin_17_s10_c6_pass e hel
  · exact tableRppWLin_17_s10_c7_pass e hel
  · exact tableRppWLin_17_s10_c8_pass e hel
  · exact tableRppWLin_17_s10_c9_pass e hel
  · exact tableRppWLin_17_s10_c10_pass e hel
  · exact tableRppWLin_17_s10_c11_pass e hel
  · exact tableRppWLin_17_s10_c12_pass e hel
  · exact tableRppWLin_17_s10_c13_pass e hel
  · exact tableRppWLin_17_s10_c14_pass e hel
  · exact tableRppWLin_17_s10_c15_pass e hel
  · exact tableRppWLin_17_s10_c16_pass e hel
  · exact tableRppWLin_17_s10_c17_pass e hel

def tableRppWLin_17_s11_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c0_pass :
    ∀ e ∈ tableRppWLin_17_s11_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1117), (17, 2, 1, 788)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c1_pass :
    ∀ e ∈ tableRppWLin_17_s11_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1209), (17, 3, 1, 1209), (17, 3, 2, 861)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c2_pass :
    ∀ e ∈ tableRppWLin_17_s11_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1250), (17, 4, 1, 1250), (17, 4, 2, 1250), (17, 4, 3, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c3_pass :
    ∀ e ∈ tableRppWLin_17_s11_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1249), (17, 5, 1, 1249), (17, 5, 2, 1249), (17, 5, 3, 1249), (17, 5, 4, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c4_pass :
    ∀ e ∈ tableRppWLin_17_s11_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1215), (17, 6, 1, 1215), (17, 6, 2, 1215), (17, 6, 3, 1215), (17, 6, 4, 1215),
   (17, 6, 5, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c5_pass :
    ∀ e ∈ tableRppWLin_17_s11_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1155), (17, 7, 1, 1155), (17, 7, 2, 1155), (17, 7, 3, 1155), (17, 7, 4, 1155),
   (17, 7, 5, 1155), (17, 7, 6, 959)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c6_pass :
    ∀ e ∈ tableRppWLin_17_s11_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1075), (17, 8, 1, 1075), (17, 8, 2, 1075), (17, 8, 3, 1075), (17, 8, 4, 1075),
   (17, 8, 5, 1075), (17, 8, 6, 1075), (17, 8, 7, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c7_pass :
    ∀ e ∈ tableRppWLin_17_s11_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 978), (17, 9, 1, 978), (17, 9, 2, 978), (17, 9, 3, 978), (17, 9, 4, 978),
   (17, 9, 5, 978), (17, 9, 6, 978), (17, 9, 7, 978), (17, 9, 8, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c8_pass :
    ∀ e ∈ tableRppWLin_17_s11_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 868), (17, 10, 1, 868), (17, 10, 2, 868), (17, 10, 3, 868), (17, 10, 4, 868),
   (17, 10, 5, 868), (17, 10, 6, 868), (17, 10, 7, 868), (17, 10, 8, 868), (17, 10, 9, 722)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c9_pass :
    ∀ e ∈ tableRppWLin_17_s11_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 749), (17, 11, 1, 749), (17, 11, 2, 749), (17, 11, 3, 749), (17, 11, 4, 749),
   (17, 11, 5, 749), (17, 11, 6, 749), (17, 11, 7, 749), (17, 11, 8, 749), (17, 11, 9, 749),
   (17, 11, 10, 612)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c10_pass :
    ∀ e ∈ tableRppWLin_17_s11_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 623), (17, 12, 1, 623), (17, 12, 2, 623), (17, 12, 3, 623), (17, 12, 4, 623),
   (17, 12, 5, 623), (17, 12, 6, 623), (17, 12, 7, 623), (17, 12, 8, 623), (17, 12, 9, 623),
   (17, 12, 10, 623), (17, 12, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c11_pass :
    ∀ e ∈ tableRppWLin_17_s11_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 493), (17, 13, 1, 493), (17, 13, 2, 493), (17, 13, 3, 493), (17, 13, 4, 493),
   (17, 13, 5, 493), (17, 13, 6, 493), (17, 13, 7, 493), (17, 13, 8, 493), (17, 13, 9, 493),
   (17, 13, 10, 493), (17, 13, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c12_pass :
    ∀ e ∈ tableRppWLin_17_s11_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c13_pass :
    ∀ e ∈ tableRppWLin_17_s11_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 363), (17, 14, 1, 363), (17, 14, 2, 363), (17, 14, 3, 363), (17, 14, 4, 363),
   (17, 14, 5, 363), (17, 14, 6, 363), (17, 14, 7, 363), (17, 14, 8, 363), (17, 14, 9, 363),
   (17, 14, 10, 363), (17, 14, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c14_pass :
    ∀ e ∈ tableRppWLin_17_s11_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 321), (17, 14, 13, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c15_pass :
    ∀ e ∈ tableRppWLin_17_s11_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c15 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c16_pass :
    ∀ e ∈ tableRppWLin_17_s11_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c16 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s11_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 150), (17, 15, 14, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s11_c17_pass :
    ∀ e ∈ tableRppWLin_17_s11_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s11_c17 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [3/2, 31/20]`, `M = 256`. -/
def tableRppWLin_17_s11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s11_c0, tableRppWLin_17_s11_c1, tableRppWLin_17_s11_c2, tableRppWLin_17_s11_c3, tableRppWLin_17_s11_c4, tableRppWLin_17_s11_c5, tableRppWLin_17_s11_c6, tableRppWLin_17_s11_c7, tableRppWLin_17_s11_c8, tableRppWLin_17_s11_c9, tableRppWLin_17_s11_c10, tableRppWLin_17_s11_c11, tableRppWLin_17_s11_c12, tableRppWLin_17_s11_c13, tableRppWLin_17_s11_c14, tableRppWLin_17_s11_c15, tableRppWLin_17_s11_c16, tableRppWLin_17_s11_c17].flatten

theorem tableRppWLin_17_s11_pass :
    ∀ e ∈ tableRppWLin_17_s11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s11, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s11_c0_pass e hel
  · exact tableRppWLin_17_s11_c1_pass e hel
  · exact tableRppWLin_17_s11_c2_pass e hel
  · exact tableRppWLin_17_s11_c3_pass e hel
  · exact tableRppWLin_17_s11_c4_pass e hel
  · exact tableRppWLin_17_s11_c5_pass e hel
  · exact tableRppWLin_17_s11_c6_pass e hel
  · exact tableRppWLin_17_s11_c7_pass e hel
  · exact tableRppWLin_17_s11_c8_pass e hel
  · exact tableRppWLin_17_s11_c9_pass e hel
  · exact tableRppWLin_17_s11_c10_pass e hel
  · exact tableRppWLin_17_s11_c11_pass e hel
  · exact tableRppWLin_17_s11_c12_pass e hel
  · exact tableRppWLin_17_s11_c13_pass e hel
  · exact tableRppWLin_17_s11_c14_pass e hel
  · exact tableRppWLin_17_s11_c15_pass e hel
  · exact tableRppWLin_17_s11_c16_pass e hel
  · exact tableRppWLin_17_s11_c17_pass e hel

def tableRppWLin_17_s12_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c0_pass :
    ∀ e ∈ tableRppWLin_17_s12_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1121), (17, 2, 1, 790)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c1_pass :
    ∀ e ∈ tableRppWLin_17_s12_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1208), (17, 3, 1, 1208), (17, 3, 2, 865)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c2_pass :
    ∀ e ∈ tableRppWLin_17_s12_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1250), (17, 4, 1, 1250), (17, 4, 2, 1250), (17, 4, 3, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c3_pass :
    ∀ e ∈ tableRppWLin_17_s12_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1248), (17, 5, 1, 1248), (17, 5, 2, 1248), (17, 5, 3, 1248), (17, 5, 4, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c4_pass :
    ∀ e ∈ tableRppWLin_17_s12_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1214), (17, 6, 1, 1214), (17, 6, 2, 1214), (17, 6, 3, 1214), (17, 6, 4, 1214),
   (17, 6, 5, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c5_pass :
    ∀ e ∈ tableRppWLin_17_s12_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1155), (17, 7, 1, 1155), (17, 7, 2, 1155), (17, 7, 3, 1155), (17, 7, 4, 1155),
   (17, 7, 5, 1155), (17, 7, 6, 958)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c6_pass :
    ∀ e ∈ tableRppWLin_17_s12_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1074), (17, 8, 1, 1074), (17, 8, 2, 1074), (17, 8, 3, 1074), (17, 8, 4, 1074),
   (17, 8, 5, 1074), (17, 8, 6, 1074), (17, 8, 7, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c7_pass :
    ∀ e ∈ tableRppWLin_17_s12_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 978), (17, 9, 1, 978), (17, 9, 2, 978), (17, 9, 3, 978), (17, 9, 4, 978),
   (17, 9, 5, 978), (17, 9, 6, 978), (17, 9, 7, 978), (17, 9, 8, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c8_pass :
    ∀ e ∈ tableRppWLin_17_s12_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 868), (17, 10, 1, 868), (17, 10, 2, 868), (17, 10, 3, 868), (17, 10, 4, 868),
   (17, 10, 5, 868), (17, 10, 6, 868), (17, 10, 7, 868), (17, 10, 8, 868), (17, 10, 9, 722)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c9_pass :
    ∀ e ∈ tableRppWLin_17_s12_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 749), (17, 11, 1, 749), (17, 11, 2, 749), (17, 11, 3, 749), (17, 11, 4, 749),
   (17, 11, 5, 749), (17, 11, 6, 749), (17, 11, 7, 749), (17, 11, 8, 749), (17, 11, 9, 749),
   (17, 11, 10, 612)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c10_pass :
    ∀ e ∈ tableRppWLin_17_s12_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 623), (17, 12, 1, 623), (17, 12, 2, 623), (17, 12, 3, 623), (17, 12, 4, 623),
   (17, 12, 5, 623), (17, 12, 6, 623), (17, 12, 7, 623), (17, 12, 8, 623), (17, 12, 9, 623),
   (17, 12, 10, 623), (17, 12, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c11_pass :
    ∀ e ∈ tableRppWLin_17_s12_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 493), (17, 13, 1, 493), (17, 13, 2, 493), (17, 13, 3, 493), (17, 13, 4, 493),
   (17, 13, 5, 493), (17, 13, 6, 493), (17, 13, 7, 493), (17, 13, 8, 493), (17, 13, 9, 493),
   (17, 13, 10, 493), (17, 13, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c12_pass :
    ∀ e ∈ tableRppWLin_17_s12_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c13_pass :
    ∀ e ∈ tableRppWLin_17_s12_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 363), (17, 14, 1, 363), (17, 14, 2, 363), (17, 14, 3, 363), (17, 14, 4, 363),
   (17, 14, 5, 363), (17, 14, 6, 363), (17, 14, 7, 363), (17, 14, 8, 363), (17, 14, 9, 363),
   (17, 14, 10, 363), (17, 14, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c14_pass :
    ∀ e ∈ tableRppWLin_17_s12_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 321), (17, 14, 13, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c15_pass :
    ∀ e ∈ tableRppWLin_17_s12_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c16_pass :
    ∀ e ∈ tableRppWLin_17_s12_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s12_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 150), (17, 15, 14, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s12_c17_pass :
    ∀ e ∈ tableRppWLin_17_s12_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s12_c17 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [31/20, 8/5]`, `M = 256`. -/
def tableRppWLin_17_s12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s12_c0, tableRppWLin_17_s12_c1, tableRppWLin_17_s12_c2, tableRppWLin_17_s12_c3, tableRppWLin_17_s12_c4, tableRppWLin_17_s12_c5, tableRppWLin_17_s12_c6, tableRppWLin_17_s12_c7, tableRppWLin_17_s12_c8, tableRppWLin_17_s12_c9, tableRppWLin_17_s12_c10, tableRppWLin_17_s12_c11, tableRppWLin_17_s12_c12, tableRppWLin_17_s12_c13, tableRppWLin_17_s12_c14, tableRppWLin_17_s12_c15, tableRppWLin_17_s12_c16, tableRppWLin_17_s12_c17].flatten

theorem tableRppWLin_17_s12_pass :
    ∀ e ∈ tableRppWLin_17_s12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_17_s12, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s12_c0_pass e hel
  · exact tableRppWLin_17_s12_c1_pass e hel
  · exact tableRppWLin_17_s12_c2_pass e hel
  · exact tableRppWLin_17_s12_c3_pass e hel
  · exact tableRppWLin_17_s12_c4_pass e hel
  · exact tableRppWLin_17_s12_c5_pass e hel
  · exact tableRppWLin_17_s12_c6_pass e hel
  · exact tableRppWLin_17_s12_c7_pass e hel
  · exact tableRppWLin_17_s12_c8_pass e hel
  · exact tableRppWLin_17_s12_c9_pass e hel
  · exact tableRppWLin_17_s12_c10_pass e hel
  · exact tableRppWLin_17_s12_c11_pass e hel
  · exact tableRppWLin_17_s12_c12_pass e hel
  · exact tableRppWLin_17_s12_c13_pass e hel
  · exact tableRppWLin_17_s12_c14_pass e hel
  · exact tableRppWLin_17_s12_c15_pass e hel
  · exact tableRppWLin_17_s12_c16_pass e hel
  · exact tableRppWLin_17_s12_c17_pass e hel

def tableRppWLin_17_s13_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c0_pass :
    ∀ e ∈ tableRppWLin_17_s13_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1125), (17, 2, 1, 793)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c1_pass :
    ∀ e ∈ tableRppWLin_17_s13_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1208), (17, 3, 1, 1208), (17, 3, 2, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c2_pass :
    ∀ e ∈ tableRppWLin_17_s13_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1249), (17, 4, 1, 1249), (17, 4, 2, 1249), (17, 4, 3, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c3_pass :
    ∀ e ∈ tableRppWLin_17_s13_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1248), (17, 5, 1, 1248), (17, 5, 2, 1248), (17, 5, 3, 1248), (17, 5, 4, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c4_pass :
    ∀ e ∈ tableRppWLin_17_s13_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1214), (17, 6, 1, 1214), (17, 6, 2, 1214), (17, 6, 3, 1214), (17, 6, 4, 1214),
   (17, 6, 5, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c5_pass :
    ∀ e ∈ tableRppWLin_17_s13_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1154), (17, 7, 1, 1154), (17, 7, 2, 1154), (17, 7, 3, 1154), (17, 7, 4, 1154),
   (17, 7, 5, 1154), (17, 7, 6, 958)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c6_pass :
    ∀ e ∈ tableRppWLin_17_s13_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1074), (17, 8, 1, 1074), (17, 8, 2, 1074), (17, 8, 3, 1074), (17, 8, 4, 1074),
   (17, 8, 5, 1074), (17, 8, 6, 1074), (17, 8, 7, 898)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c7_pass :
    ∀ e ∈ tableRppWLin_17_s13_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 977), (17, 9, 1, 977), (17, 9, 2, 977), (17, 9, 3, 977), (17, 9, 4, 977),
   (17, 9, 5, 977), (17, 9, 6, 977), (17, 9, 7, 977), (17, 9, 8, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c8_pass :
    ∀ e ∈ tableRppWLin_17_s13_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 868), (17, 10, 1, 868), (17, 10, 2, 868), (17, 10, 3, 868), (17, 10, 4, 868),
   (17, 10, 5, 868), (17, 10, 6, 868), (17, 10, 7, 868), (17, 10, 8, 868), (17, 10, 9, 721)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c9_pass :
    ∀ e ∈ tableRppWLin_17_s13_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 749), (17, 11, 1, 749), (17, 11, 2, 749), (17, 11, 3, 749), (17, 11, 4, 749),
   (17, 11, 5, 749), (17, 11, 6, 749), (17, 11, 7, 749), (17, 11, 8, 749), (17, 11, 9, 749),
   (17, 11, 10, 612)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c10_pass :
    ∀ e ∈ tableRppWLin_17_s13_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 622), (17, 12, 1, 622), (17, 12, 2, 622), (17, 12, 3, 622), (17, 12, 4, 622),
   (17, 12, 5, 622), (17, 12, 6, 622), (17, 12, 7, 622), (17, 12, 8, 622), (17, 12, 9, 622),
   (17, 12, 10, 622), (17, 12, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c11_pass :
    ∀ e ∈ tableRppWLin_17_s13_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 492), (17, 13, 1, 492), (17, 13, 2, 492), (17, 13, 3, 492), (17, 13, 4, 492),
   (17, 13, 5, 492), (17, 13, 6, 492), (17, 13, 7, 492), (17, 13, 8, 492), (17, 13, 9, 492),
   (17, 13, 10, 492), (17, 13, 11, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c12_pass :
    ∀ e ∈ tableRppWLin_17_s13_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c13_pass :
    ∀ e ∈ tableRppWLin_17_s13_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 362), (17, 14, 1, 362), (17, 14, 2, 362), (17, 14, 3, 362), (17, 14, 4, 362),
   (17, 14, 5, 362), (17, 14, 6, 362), (17, 14, 7, 362), (17, 14, 8, 362), (17, 14, 9, 362),
   (17, 14, 10, 362), (17, 14, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c14_pass :
    ∀ e ∈ tableRppWLin_17_s13_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 320), (17, 14, 13, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c15_pass :
    ∀ e ∈ tableRppWLin_17_s13_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c15 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c16_pass :
    ∀ e ∈ tableRppWLin_17_s13_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c16 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s13_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 149), (17, 15, 14, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s13_c17_pass :
    ∀ e ∈ tableRppWLin_17_s13_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s13_c17 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [8/5, 33/20]`, `M = 256`. -/
def tableRppWLin_17_s13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s13_c0, tableRppWLin_17_s13_c1, tableRppWLin_17_s13_c2, tableRppWLin_17_s13_c3, tableRppWLin_17_s13_c4, tableRppWLin_17_s13_c5, tableRppWLin_17_s13_c6, tableRppWLin_17_s13_c7, tableRppWLin_17_s13_c8, tableRppWLin_17_s13_c9, tableRppWLin_17_s13_c10, tableRppWLin_17_s13_c11, tableRppWLin_17_s13_c12, tableRppWLin_17_s13_c13, tableRppWLin_17_s13_c14, tableRppWLin_17_s13_c15, tableRppWLin_17_s13_c16, tableRppWLin_17_s13_c17].flatten

theorem tableRppWLin_17_s13_pass :
    ∀ e ∈ tableRppWLin_17_s13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s13, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s13_c0_pass e hel
  · exact tableRppWLin_17_s13_c1_pass e hel
  · exact tableRppWLin_17_s13_c2_pass e hel
  · exact tableRppWLin_17_s13_c3_pass e hel
  · exact tableRppWLin_17_s13_c4_pass e hel
  · exact tableRppWLin_17_s13_c5_pass e hel
  · exact tableRppWLin_17_s13_c6_pass e hel
  · exact tableRppWLin_17_s13_c7_pass e hel
  · exact tableRppWLin_17_s13_c8_pass e hel
  · exact tableRppWLin_17_s13_c9_pass e hel
  · exact tableRppWLin_17_s13_c10_pass e hel
  · exact tableRppWLin_17_s13_c11_pass e hel
  · exact tableRppWLin_17_s13_c12_pass e hel
  · exact tableRppWLin_17_s13_c13_pass e hel
  · exact tableRppWLin_17_s13_c14_pass e hel
  · exact tableRppWLin_17_s13_c15_pass e hel
  · exact tableRppWLin_17_s13_c16_pass e hel
  · exact tableRppWLin_17_s13_c17_pass e hel

def tableRppWLin_17_s14_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c0_pass :
    ∀ e ∈ tableRppWLin_17_s14_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1129), (17, 2, 1, 797)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c1_pass :
    ∀ e ∈ tableRppWLin_17_s14_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1208), (17, 3, 1, 1208), (17, 3, 2, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c2_pass :
    ∀ e ∈ tableRppWLin_17_s14_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1249), (17, 4, 1, 1249), (17, 4, 2, 1249), (17, 4, 3, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c3_pass :
    ∀ e ∈ tableRppWLin_17_s14_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1248), (17, 5, 1, 1248), (17, 5, 2, 1248), (17, 5, 3, 1248), (17, 5, 4, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c4_pass :
    ∀ e ∈ tableRppWLin_17_s14_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1214), (17, 6, 1, 1214), (17, 6, 2, 1214), (17, 6, 3, 1214), (17, 6, 4, 1214),
   (17, 6, 5, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c5_pass :
    ∀ e ∈ tableRppWLin_17_s14_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1154), (17, 7, 1, 1154), (17, 7, 2, 1154), (17, 7, 3, 1154), (17, 7, 4, 1154),
   (17, 7, 5, 1154), (17, 7, 6, 958)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c6_pass :
    ∀ e ∈ tableRppWLin_17_s14_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1074), (17, 8, 1, 1074), (17, 8, 2, 1074), (17, 8, 3, 1074), (17, 8, 4, 1074),
   (17, 8, 5, 1074), (17, 8, 6, 1074), (17, 8, 7, 898)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c7_pass :
    ∀ e ∈ tableRppWLin_17_s14_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 977), (17, 9, 1, 977), (17, 9, 2, 977), (17, 9, 3, 977), (17, 9, 4, 977),
   (17, 9, 5, 977), (17, 9, 6, 977), (17, 9, 7, 977), (17, 9, 8, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c8_pass :
    ∀ e ∈ tableRppWLin_17_s14_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 868), (17, 10, 1, 868), (17, 10, 2, 868), (17, 10, 3, 868), (17, 10, 4, 868),
   (17, 10, 5, 868), (17, 10, 6, 868), (17, 10, 7, 868), (17, 10, 8, 868), (17, 10, 9, 721)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c9_pass :
    ∀ e ∈ tableRppWLin_17_s14_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 748), (17, 11, 1, 748), (17, 11, 2, 748), (17, 11, 3, 748), (17, 11, 4, 748),
   (17, 11, 5, 748), (17, 11, 6, 748), (17, 11, 7, 748), (17, 11, 8, 748), (17, 11, 9, 748),
   (17, 11, 10, 612)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c10_pass :
    ∀ e ∈ tableRppWLin_17_s14_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 622), (17, 12, 1, 622), (17, 12, 2, 622), (17, 12, 3, 622), (17, 12, 4, 622),
   (17, 12, 5, 622), (17, 12, 6, 622), (17, 12, 7, 622), (17, 12, 8, 622), (17, 12, 9, 622),
   (17, 12, 10, 622), (17, 12, 11, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c11_pass :
    ∀ e ∈ tableRppWLin_17_s14_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 492), (17, 13, 1, 492), (17, 13, 2, 492), (17, 13, 3, 492), (17, 13, 4, 492),
   (17, 13, 5, 492), (17, 13, 6, 492), (17, 13, 7, 492), (17, 13, 8, 492), (17, 13, 9, 492),
   (17, 13, 10, 492), (17, 13, 11, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c12_pass :
    ∀ e ∈ tableRppWLin_17_s14_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c13_pass :
    ∀ e ∈ tableRppWLin_17_s14_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 362), (17, 14, 1, 362), (17, 14, 2, 362), (17, 14, 3, 362), (17, 14, 4, 362),
   (17, 14, 5, 362), (17, 14, 6, 362), (17, 14, 7, 362), (17, 14, 8, 362), (17, 14, 9, 362),
   (17, 14, 10, 362), (17, 14, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c14_pass :
    ∀ e ∈ tableRppWLin_17_s14_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 320), (17, 14, 13, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c15_pass :
    ∀ e ∈ tableRppWLin_17_s14_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c16_pass :
    ∀ e ∈ tableRppWLin_17_s14_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s14_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 149), (17, 15, 14, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s14_c17_pass :
    ∀ e ∈ tableRppWLin_17_s14_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s14_c17 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [33/20, 17/10]`, `M = 256`. -/
def tableRppWLin_17_s14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s14_c0, tableRppWLin_17_s14_c1, tableRppWLin_17_s14_c2, tableRppWLin_17_s14_c3, tableRppWLin_17_s14_c4, tableRppWLin_17_s14_c5, tableRppWLin_17_s14_c6, tableRppWLin_17_s14_c7, tableRppWLin_17_s14_c8, tableRppWLin_17_s14_c9, tableRppWLin_17_s14_c10, tableRppWLin_17_s14_c11, tableRppWLin_17_s14_c12, tableRppWLin_17_s14_c13, tableRppWLin_17_s14_c14, tableRppWLin_17_s14_c15, tableRppWLin_17_s14_c16, tableRppWLin_17_s14_c17].flatten

theorem tableRppWLin_17_s14_pass :
    ∀ e ∈ tableRppWLin_17_s14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s14, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s14_c0_pass e hel
  · exact tableRppWLin_17_s14_c1_pass e hel
  · exact tableRppWLin_17_s14_c2_pass e hel
  · exact tableRppWLin_17_s14_c3_pass e hel
  · exact tableRppWLin_17_s14_c4_pass e hel
  · exact tableRppWLin_17_s14_c5_pass e hel
  · exact tableRppWLin_17_s14_c6_pass e hel
  · exact tableRppWLin_17_s14_c7_pass e hel
  · exact tableRppWLin_17_s14_c8_pass e hel
  · exact tableRppWLin_17_s14_c9_pass e hel
  · exact tableRppWLin_17_s14_c10_pass e hel
  · exact tableRppWLin_17_s14_c11_pass e hel
  · exact tableRppWLin_17_s14_c12_pass e hel
  · exact tableRppWLin_17_s14_c13_pass e hel
  · exact tableRppWLin_17_s14_c14_pass e hel
  · exact tableRppWLin_17_s14_c15_pass e hel
  · exact tableRppWLin_17_s14_c16_pass e hel
  · exact tableRppWLin_17_s14_c17_pass e hel

def tableRppWLin_17_s15_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c0_pass :
    ∀ e ∈ tableRppWLin_17_s15_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1134), (17, 2, 1, 800)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c1_pass :
    ∀ e ∈ tableRppWLin_17_s15_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1208), (17, 3, 1, 1208), (17, 3, 2, 878)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c2_pass :
    ∀ e ∈ tableRppWLin_17_s15_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1249), (17, 4, 1, 1249), (17, 4, 2, 1249), (17, 4, 3, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c3_pass :
    ∀ e ∈ tableRppWLin_17_s15_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1248), (17, 5, 1, 1248), (17, 5, 2, 1248), (17, 5, 3, 1248), (17, 5, 4, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c4_pass :
    ∀ e ∈ tableRppWLin_17_s15_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1214), (17, 6, 1, 1214), (17, 6, 2, 1214), (17, 6, 3, 1214), (17, 6, 4, 1214),
   (17, 6, 5, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c5_pass :
    ∀ e ∈ tableRppWLin_17_s15_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1154), (17, 7, 1, 1154), (17, 7, 2, 1154), (17, 7, 3, 1154), (17, 7, 4, 1154),
   (17, 7, 5, 1154), (17, 7, 6, 958)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c6_pass :
    ∀ e ∈ tableRppWLin_17_s15_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1073), (17, 8, 1, 1073), (17, 8, 2, 1073), (17, 8, 3, 1073), (17, 8, 4, 1073),
   (17, 8, 5, 1073), (17, 8, 6, 1073), (17, 8, 7, 898)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c7_pass :
    ∀ e ∈ tableRppWLin_17_s15_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 977), (17, 9, 1, 977), (17, 9, 2, 977), (17, 9, 3, 977), (17, 9, 4, 977),
   (17, 9, 5, 977), (17, 9, 6, 977), (17, 9, 7, 977), (17, 9, 8, 817)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c8_pass :
    ∀ e ∈ tableRppWLin_17_s15_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 867), (17, 10, 1, 867), (17, 10, 2, 867), (17, 10, 3, 867), (17, 10, 4, 867),
   (17, 10, 5, 867), (17, 10, 6, 867), (17, 10, 7, 867), (17, 10, 8, 867), (17, 10, 9, 721)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c9_pass :
    ∀ e ∈ tableRppWLin_17_s15_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 748), (17, 11, 1, 748), (17, 11, 2, 748), (17, 11, 3, 748), (17, 11, 4, 748),
   (17, 11, 5, 748), (17, 11, 6, 748), (17, 11, 7, 748), (17, 11, 8, 748), (17, 11, 9, 748),
   (17, 11, 10, 611)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c10_pass :
    ∀ e ∈ tableRppWLin_17_s15_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 621), (17, 12, 1, 621), (17, 12, 2, 621), (17, 12, 3, 621), (17, 12, 4, 621),
   (17, 12, 5, 621), (17, 12, 6, 621), (17, 12, 7, 621), (17, 12, 8, 621), (17, 12, 9, 621),
   (17, 12, 10, 621), (17, 12, 11, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c11_pass :
    ∀ e ∈ tableRppWLin_17_s15_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 491), (17, 13, 1, 491), (17, 13, 2, 491), (17, 13, 3, 491), (17, 13, 4, 491),
   (17, 13, 5, 491), (17, 13, 6, 491), (17, 13, 7, 491), (17, 13, 8, 491), (17, 13, 9, 491),
   (17, 13, 10, 491), (17, 13, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c12_pass :
    ∀ e ∈ tableRppWLin_17_s15_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c13_pass :
    ∀ e ∈ tableRppWLin_17_s15_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 361), (17, 14, 1, 361), (17, 14, 2, 361), (17, 14, 3, 361), (17, 14, 4, 361),
   (17, 14, 5, 361), (17, 14, 6, 361), (17, 14, 7, 361), (17, 14, 8, 361), (17, 14, 9, 361),
   (17, 14, 10, 361), (17, 14, 11, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c14_pass :
    ∀ e ∈ tableRppWLin_17_s15_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 319), (17, 14, 13, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c15_pass :
    ∀ e ∈ tableRppWLin_17_s15_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c16_pass :
    ∀ e ∈ tableRppWLin_17_s15_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

def tableRppWLin_17_s15_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 148), (17, 15, 14, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s15_c17_pass :
    ∀ e ∈ tableRppWLin_17_s15_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s15_c17 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [17/10, 9/5]`, `M = 256`. -/
def tableRppWLin_17_s15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s15_c0, tableRppWLin_17_s15_c1, tableRppWLin_17_s15_c2, tableRppWLin_17_s15_c3, tableRppWLin_17_s15_c4, tableRppWLin_17_s15_c5, tableRppWLin_17_s15_c6, tableRppWLin_17_s15_c7, tableRppWLin_17_s15_c8, tableRppWLin_17_s15_c9, tableRppWLin_17_s15_c10, tableRppWLin_17_s15_c11, tableRppWLin_17_s15_c12, tableRppWLin_17_s15_c13, tableRppWLin_17_s15_c14, tableRppWLin_17_s15_c15, tableRppWLin_17_s15_c16, tableRppWLin_17_s15_c17].flatten

theorem tableRppWLin_17_s15_pass :
    ∀ e ∈ tableRppWLin_17_s15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((9 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_17_s15, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s15_c0_pass e hel
  · exact tableRppWLin_17_s15_c1_pass e hel
  · exact tableRppWLin_17_s15_c2_pass e hel
  · exact tableRppWLin_17_s15_c3_pass e hel
  · exact tableRppWLin_17_s15_c4_pass e hel
  · exact tableRppWLin_17_s15_c5_pass e hel
  · exact tableRppWLin_17_s15_c6_pass e hel
  · exact tableRppWLin_17_s15_c7_pass e hel
  · exact tableRppWLin_17_s15_c8_pass e hel
  · exact tableRppWLin_17_s15_c9_pass e hel
  · exact tableRppWLin_17_s15_c10_pass e hel
  · exact tableRppWLin_17_s15_c11_pass e hel
  · exact tableRppWLin_17_s15_c12_pass e hel
  · exact tableRppWLin_17_s15_c13_pass e hel
  · exact tableRppWLin_17_s15_c14_pass e hel
  · exact tableRppWLin_17_s15_c15_pass e hel
  · exact tableRppWLin_17_s15_c16_pass e hel
  · exact tableRppWLin_17_s15_c17_pass e hel

def tableRppWLin_17_s16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c0_pass :
    ∀ e ∈ tableRppWLin_17_s16_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1142), (17, 2, 1, 806)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c1_pass :
    ∀ e ∈ tableRppWLin_17_s16_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1207), (17, 3, 1, 1207), (17, 3, 2, 886)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c2_pass :
    ∀ e ∈ tableRppWLin_17_s16_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1248), (17, 4, 1, 1248), (17, 4, 2, 1248), (17, 4, 3, 951)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c3_pass :
    ∀ e ∈ tableRppWLin_17_s16_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1247), (17, 5, 1, 1247), (17, 5, 2, 1247), (17, 5, 3, 1247), (17, 5, 4, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c4_pass :
    ∀ e ∈ tableRppWLin_17_s16_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1213), (17, 6, 1, 1213), (17, 6, 2, 1213), (17, 6, 3, 1213), (17, 6, 4, 1213),
   (17, 6, 5, 991)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c5_pass :
    ∀ e ∈ tableRppWLin_17_s16_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1153), (17, 7, 1, 1153), (17, 7, 2, 1153), (17, 7, 3, 1153), (17, 7, 4, 1153),
   (17, 7, 5, 1153), (17, 7, 6, 957)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c6_pass :
    ∀ e ∈ tableRppWLin_17_s16_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1073), (17, 8, 1, 1073), (17, 8, 2, 1073), (17, 8, 3, 1073), (17, 8, 4, 1073),
   (17, 8, 5, 1073), (17, 8, 6, 1073), (17, 8, 7, 897)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c7_pass :
    ∀ e ∈ tableRppWLin_17_s16_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 976), (17, 9, 1, 976), (17, 9, 2, 976), (17, 9, 3, 976), (17, 9, 4, 976),
   (17, 9, 5, 976), (17, 9, 6, 976), (17, 9, 7, 976), (17, 9, 8, 817)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c8_pass :
    ∀ e ∈ tableRppWLin_17_s16_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 866), (17, 10, 1, 866), (17, 10, 2, 866), (17, 10, 3, 866), (17, 10, 4, 866),
   (17, 10, 5, 866), (17, 10, 6, 866), (17, 10, 7, 866), (17, 10, 8, 866), (17, 10, 9, 720)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c9_pass :
    ∀ e ∈ tableRppWLin_17_s16_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 747), (17, 11, 1, 747), (17, 11, 2, 747), (17, 11, 3, 747), (17, 11, 4, 747),
   (17, 11, 5, 747), (17, 11, 6, 747), (17, 11, 7, 747), (17, 11, 8, 747), (17, 11, 9, 747),
   (17, 11, 10, 610)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c10_pass :
    ∀ e ∈ tableRppWLin_17_s16_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 621), (17, 12, 1, 621), (17, 12, 2, 621), (17, 12, 3, 621), (17, 12, 4, 621),
   (17, 12, 5, 621), (17, 12, 6, 621), (17, 12, 7, 621), (17, 12, 8, 621), (17, 12, 9, 621),
   (17, 12, 10, 621), (17, 12, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c11_pass :
    ∀ e ∈ tableRppWLin_17_s16_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 491), (17, 13, 1, 491), (17, 13, 2, 491), (17, 13, 3, 491), (17, 13, 4, 491),
   (17, 13, 5, 491), (17, 13, 6, 491), (17, 13, 7, 491), (17, 13, 8, 491), (17, 13, 9, 491),
   (17, 13, 10, 491), (17, 13, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c12_pass :
    ∀ e ∈ tableRppWLin_17_s16_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c13_pass :
    ∀ e ∈ tableRppWLin_17_s16_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 360), (17, 14, 1, 360), (17, 14, 2, 360), (17, 14, 3, 360), (17, 14, 4, 360),
   (17, 14, 5, 360), (17, 14, 6, 360), (17, 14, 7, 360), (17, 14, 8, 360), (17, 14, 9, 360),
   (17, 14, 10, 360), (17, 14, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c14_pass :
    ∀ e ∈ tableRppWLin_17_s16_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 318), (17, 14, 13, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c15_pass :
    ∀ e ∈ tableRppWLin_17_s16_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c16_pass :
    ∀ e ∈ tableRppWLin_17_s16_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 169), (17, 15, 13, 147), (17, 15, 14, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s16_c17_pass :
    ∀ e ∈ tableRppWLin_17_s16_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s16_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [9/5, 19/10]`, `M = 256`. -/
def tableRppWLin_17_s16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s16_c0, tableRppWLin_17_s16_c1, tableRppWLin_17_s16_c2, tableRppWLin_17_s16_c3, tableRppWLin_17_s16_c4, tableRppWLin_17_s16_c5, tableRppWLin_17_s16_c6, tableRppWLin_17_s16_c7, tableRppWLin_17_s16_c8, tableRppWLin_17_s16_c9, tableRppWLin_17_s16_c10, tableRppWLin_17_s16_c11, tableRppWLin_17_s16_c12, tableRppWLin_17_s16_c13, tableRppWLin_17_s16_c14, tableRppWLin_17_s16_c15, tableRppWLin_17_s16_c16, tableRppWLin_17_s16_c17].flatten

theorem tableRppWLin_17_s16_pass :
    ∀ e ∈ tableRppWLin_17_s16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((19 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s16, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s16_c0_pass e hel
  · exact tableRppWLin_17_s16_c1_pass e hel
  · exact tableRppWLin_17_s16_c2_pass e hel
  · exact tableRppWLin_17_s16_c3_pass e hel
  · exact tableRppWLin_17_s16_c4_pass e hel
  · exact tableRppWLin_17_s16_c5_pass e hel
  · exact tableRppWLin_17_s16_c6_pass e hel
  · exact tableRppWLin_17_s16_c7_pass e hel
  · exact tableRppWLin_17_s16_c8_pass e hel
  · exact tableRppWLin_17_s16_c9_pass e hel
  · exact tableRppWLin_17_s16_c10_pass e hel
  · exact tableRppWLin_17_s16_c11_pass e hel
  · exact tableRppWLin_17_s16_c12_pass e hel
  · exact tableRppWLin_17_s16_c13_pass e hel
  · exact tableRppWLin_17_s16_c14_pass e hel
  · exact tableRppWLin_17_s16_c15_pass e hel
  · exact tableRppWLin_17_s16_c16_pass e hel
  · exact tableRppWLin_17_s16_c17_pass e hel

def tableRppWLin_17_s17_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c0_pass :
    ∀ e ∈ tableRppWLin_17_s17_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1142), (17, 2, 1, 806)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c1_pass :
    ∀ e ∈ tableRppWLin_17_s17_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1207), (17, 3, 1, 1207), (17, 3, 2, 886)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c2_pass :
    ∀ e ∈ tableRppWLin_17_s17_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1248), (17, 4, 1, 1248), (17, 4, 2, 1248), (17, 4, 3, 951)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c3_pass :
    ∀ e ∈ tableRppWLin_17_s17_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1247), (17, 5, 1, 1247), (17, 5, 2, 1247), (17, 5, 3, 1247), (17, 5, 4, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c4_pass :
    ∀ e ∈ tableRppWLin_17_s17_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1213), (17, 6, 1, 1213), (17, 6, 2, 1213), (17, 6, 3, 1213), (17, 6, 4, 1213),
   (17, 6, 5, 991)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c5_pass :
    ∀ e ∈ tableRppWLin_17_s17_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1153), (17, 7, 1, 1153), (17, 7, 2, 1153), (17, 7, 3, 1153), (17, 7, 4, 1153),
   (17, 7, 5, 1153), (17, 7, 6, 957)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c6_pass :
    ∀ e ∈ tableRppWLin_17_s17_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1072), (17, 8, 1, 1072), (17, 8, 2, 1072), (17, 8, 3, 1072), (17, 8, 4, 1072),
   (17, 8, 5, 1072), (17, 8, 6, 1072), (17, 8, 7, 897)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c7_pass :
    ∀ e ∈ tableRppWLin_17_s17_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 976), (17, 9, 1, 976), (17, 9, 2, 976), (17, 9, 3, 976), (17, 9, 4, 976),
   (17, 9, 5, 976), (17, 9, 6, 976), (17, 9, 7, 976), (17, 9, 8, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c8_pass :
    ∀ e ∈ tableRppWLin_17_s17_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 866), (17, 10, 1, 866), (17, 10, 2, 866), (17, 10, 3, 866), (17, 10, 4, 866),
   (17, 10, 5, 866), (17, 10, 6, 866), (17, 10, 7, 866), (17, 10, 8, 866), (17, 10, 9, 720)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c9_pass :
    ∀ e ∈ tableRppWLin_17_s17_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 747), (17, 11, 1, 747), (17, 11, 2, 747), (17, 11, 3, 747), (17, 11, 4, 747),
   (17, 11, 5, 747), (17, 11, 6, 747), (17, 11, 7, 747), (17, 11, 8, 747), (17, 11, 9, 747),
   (17, 11, 10, 610)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c10_pass :
    ∀ e ∈ tableRppWLin_17_s17_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 621), (17, 12, 1, 621), (17, 12, 2, 621), (17, 12, 3, 621), (17, 12, 4, 621),
   (17, 12, 5, 621), (17, 12, 6, 621), (17, 12, 7, 621), (17, 12, 8, 621), (17, 12, 9, 621),
   (17, 12, 10, 621), (17, 12, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c11_pass :
    ∀ e ∈ tableRppWLin_17_s17_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 490), (17, 13, 1, 490), (17, 13, 2, 490), (17, 13, 3, 490), (17, 13, 4, 490),
   (17, 13, 5, 490), (17, 13, 6, 490), (17, 13, 7, 490), (17, 13, 8, 490), (17, 13, 9, 490),
   (17, 13, 10, 490), (17, 13, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c12_pass :
    ∀ e ∈ tableRppWLin_17_s17_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c13_pass :
    ∀ e ∈ tableRppWLin_17_s17_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 360), (17, 14, 1, 360), (17, 14, 2, 360), (17, 14, 3, 360), (17, 14, 4, 360),
   (17, 14, 5, 360), (17, 14, 6, 360), (17, 14, 7, 360), (17, 14, 8, 360), (17, 14, 9, 360),
   (17, 14, 10, 360), (17, 14, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c14_pass :
    ∀ e ∈ tableRppWLin_17_s17_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 318), (17, 14, 13, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c15_pass :
    ∀ e ∈ tableRppWLin_17_s17_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c16_pass :
    ∀ e ∈ tableRppWLin_17_s17_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s17_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 168), (17, 15, 13, 147), (17, 15, 14, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s17_c17_pass :
    ∀ e ∈ tableRppWLin_17_s17_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 5 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s17_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((9 : ℚ) / 5) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [9/5, 39/20]`, `M = 256`. -/
def tableRppWLin_17_s17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s17_c0, tableRppWLin_17_s17_c1, tableRppWLin_17_s17_c2, tableRppWLin_17_s17_c3, tableRppWLin_17_s17_c4, tableRppWLin_17_s17_c5, tableRppWLin_17_s17_c6, tableRppWLin_17_s17_c7, tableRppWLin_17_s17_c8, tableRppWLin_17_s17_c9, tableRppWLin_17_s17_c10, tableRppWLin_17_s17_c11, tableRppWLin_17_s17_c12, tableRppWLin_17_s17_c13, tableRppWLin_17_s17_c14, tableRppWLin_17_s17_c15, tableRppWLin_17_s17_c16, tableRppWLin_17_s17_c17].flatten

theorem tableRppWLin_17_s17_pass :
    ∀ e ∈ tableRppWLin_17_s17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 5) ((39 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s17, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s17_c0_pass e hel
  · exact tableRppWLin_17_s17_c1_pass e hel
  · exact tableRppWLin_17_s17_c2_pass e hel
  · exact tableRppWLin_17_s17_c3_pass e hel
  · exact tableRppWLin_17_s17_c4_pass e hel
  · exact tableRppWLin_17_s17_c5_pass e hel
  · exact tableRppWLin_17_s17_c6_pass e hel
  · exact tableRppWLin_17_s17_c7_pass e hel
  · exact tableRppWLin_17_s17_c8_pass e hel
  · exact tableRppWLin_17_s17_c9_pass e hel
  · exact tableRppWLin_17_s17_c10_pass e hel
  · exact tableRppWLin_17_s17_c11_pass e hel
  · exact tableRppWLin_17_s17_c12_pass e hel
  · exact tableRppWLin_17_s17_c13_pass e hel
  · exact tableRppWLin_17_s17_c14_pass e hel
  · exact tableRppWLin_17_s17_c15_pass e hel
  · exact tableRppWLin_17_s17_c16_pass e hel
  · exact tableRppWLin_17_s17_c17_pass e hel

def tableRppWLin_17_s18_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c0_pass :
    ∀ e ∈ tableRppWLin_17_s18_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1150), (17, 2, 1, 810)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c1_pass :
    ∀ e ∈ tableRppWLin_17_s18_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1207), (17, 3, 1, 1207), (17, 3, 2, 894)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c2_pass :
    ∀ e ∈ tableRppWLin_17_s18_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1248), (17, 4, 1, 1248), (17, 4, 2, 1248), (17, 4, 3, 951)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c3_pass :
    ∀ e ∈ tableRppWLin_17_s18_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1246), (17, 5, 1, 1246), (17, 5, 2, 1246), (17, 5, 3, 1246), (17, 5, 4, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c4_pass :
    ∀ e ∈ tableRppWLin_17_s18_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1212), (17, 6, 1, 1212), (17, 6, 2, 1212), (17, 6, 3, 1212), (17, 6, 4, 1212),
   (17, 6, 5, 990)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c5_pass :
    ∀ e ∈ tableRppWLin_17_s18_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1152), (17, 7, 1, 1152), (17, 7, 2, 1152), (17, 7, 3, 1152), (17, 7, 4, 1152),
   (17, 7, 5, 1152), (17, 7, 6, 956)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c6_pass :
    ∀ e ∈ tableRppWLin_17_s18_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1072), (17, 8, 1, 1072), (17, 8, 2, 1072), (17, 8, 3, 1072), (17, 8, 4, 1072),
   (17, 8, 5, 1072), (17, 8, 6, 1072), (17, 8, 7, 896)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c7_pass :
    ∀ e ∈ tableRppWLin_17_s18_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 975), (17, 9, 1, 975), (17, 9, 2, 975), (17, 9, 3, 975), (17, 9, 4, 975),
   (17, 9, 5, 975), (17, 9, 6, 975), (17, 9, 7, 975), (17, 9, 8, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c8_pass :
    ∀ e ∈ tableRppWLin_17_s18_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 866), (17, 10, 1, 866), (17, 10, 2, 866), (17, 10, 3, 866), (17, 10, 4, 866),
   (17, 10, 5, 866), (17, 10, 6, 866), (17, 10, 7, 866), (17, 10, 8, 866), (17, 10, 9, 719)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c9_pass :
    ∀ e ∈ tableRppWLin_17_s18_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 746), (17, 11, 1, 746), (17, 11, 2, 746), (17, 11, 3, 746), (17, 11, 4, 746),
   (17, 11, 5, 746), (17, 11, 6, 746), (17, 11, 7, 746), (17, 11, 8, 746), (17, 11, 9, 746),
   (17, 11, 10, 610)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c10_pass :
    ∀ e ∈ tableRppWLin_17_s18_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 620), (17, 12, 1, 620), (17, 12, 2, 620), (17, 12, 3, 620), (17, 12, 4, 620),
   (17, 12, 5, 620), (17, 12, 6, 620), (17, 12, 7, 620), (17, 12, 8, 620), (17, 12, 9, 620),
   (17, 12, 10, 620), (17, 12, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c11_pass :
    ∀ e ∈ tableRppWLin_17_s18_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 490), (17, 13, 1, 490), (17, 13, 2, 490), (17, 13, 3, 490), (17, 13, 4, 490),
   (17, 13, 5, 490), (17, 13, 6, 490), (17, 13, 7, 490), (17, 13, 8, 490), (17, 13, 9, 490),
   (17, 13, 10, 490), (17, 13, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c12_pass :
    ∀ e ∈ tableRppWLin_17_s18_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c13_pass :
    ∀ e ∈ tableRppWLin_17_s18_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 359), (17, 14, 1, 359), (17, 14, 2, 359), (17, 14, 3, 359), (17, 14, 4, 359),
   (17, 14, 5, 359), (17, 14, 6, 359), (17, 14, 7, 359), (17, 14, 8, 359), (17, 14, 9, 359),
   (17, 14, 10, 359), (17, 14, 11, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c14_pass :
    ∀ e ∈ tableRppWLin_17_s18_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 317), (17, 14, 13, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c15_pass :
    ∀ e ∈ tableRppWLin_17_s18_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c16_pass :
    ∀ e ∈ tableRppWLin_17_s18_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c16 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s18_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 167), (17, 15, 13, 146), (17, 15, 14, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s18_c17_pass :
    ∀ e ∈ tableRppWLin_17_s18_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 19 10 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s18_c17 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((19 : ℚ) / 10) by norm_num, show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [19/10, 41/20]`, `M = 256`. -/
def tableRppWLin_17_s18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s18_c0, tableRppWLin_17_s18_c1, tableRppWLin_17_s18_c2, tableRppWLin_17_s18_c3, tableRppWLin_17_s18_c4, tableRppWLin_17_s18_c5, tableRppWLin_17_s18_c6, tableRppWLin_17_s18_c7, tableRppWLin_17_s18_c8, tableRppWLin_17_s18_c9, tableRppWLin_17_s18_c10, tableRppWLin_17_s18_c11, tableRppWLin_17_s18_c12, tableRppWLin_17_s18_c13, tableRppWLin_17_s18_c14, tableRppWLin_17_s18_c15, tableRppWLin_17_s18_c16, tableRppWLin_17_s18_c17].flatten

theorem tableRppWLin_17_s18_pass :
    ∀ e ∈ tableRppWLin_17_s18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((19 : ℚ) / 10) ((41 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s18, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s18_c0_pass e hel
  · exact tableRppWLin_17_s18_c1_pass e hel
  · exact tableRppWLin_17_s18_c2_pass e hel
  · exact tableRppWLin_17_s18_c3_pass e hel
  · exact tableRppWLin_17_s18_c4_pass e hel
  · exact tableRppWLin_17_s18_c5_pass e hel
  · exact tableRppWLin_17_s18_c6_pass e hel
  · exact tableRppWLin_17_s18_c7_pass e hel
  · exact tableRppWLin_17_s18_c8_pass e hel
  · exact tableRppWLin_17_s18_c9_pass e hel
  · exact tableRppWLin_17_s18_c10_pass e hel
  · exact tableRppWLin_17_s18_c11_pass e hel
  · exact tableRppWLin_17_s18_c12_pass e hel
  · exact tableRppWLin_17_s18_c13_pass e hel
  · exact tableRppWLin_17_s18_c14_pass e hel
  · exact tableRppWLin_17_s18_c15_pass e hel
  · exact tableRppWLin_17_s18_c16_pass e hel
  · exact tableRppWLin_17_s18_c17_pass e hel

def tableRppWLin_17_s19_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c0_pass :
    ∀ e ∈ tableRppWLin_17_s19_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1154), (17, 2, 1, 811)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c1_pass :
    ∀ e ∈ tableRppWLin_17_s19_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1206), (17, 3, 1, 1206), (17, 3, 2, 898)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c2_pass :
    ∀ e ∈ tableRppWLin_17_s19_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1247), (17, 4, 1, 1247), (17, 4, 2, 1247), (17, 4, 3, 950)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c3_pass :
    ∀ e ∈ tableRppWLin_17_s19_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1246), (17, 5, 1, 1246), (17, 5, 2, 1246), (17, 5, 3, 1246), (17, 5, 4, 991)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c4_pass :
    ∀ e ∈ tableRppWLin_17_s19_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1212), (17, 6, 1, 1212), (17, 6, 2, 1212), (17, 6, 3, 1212), (17, 6, 4, 1212),
   (17, 6, 5, 990)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c5_pass :
    ∀ e ∈ tableRppWLin_17_s19_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1152), (17, 7, 1, 1152), (17, 7, 2, 1152), (17, 7, 3, 1152), (17, 7, 4, 1152),
   (17, 7, 5, 1152), (17, 7, 6, 956)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c6_pass :
    ∀ e ∈ tableRppWLin_17_s19_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1071), (17, 8, 1, 1071), (17, 8, 2, 1071), (17, 8, 3, 1071), (17, 8, 4, 1071),
   (17, 8, 5, 1071), (17, 8, 6, 1071), (17, 8, 7, 896)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c7_pass :
    ∀ e ∈ tableRppWLin_17_s19_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 975), (17, 9, 1, 975), (17, 9, 2, 975), (17, 9, 3, 975), (17, 9, 4, 975),
   (17, 9, 5, 975), (17, 9, 6, 975), (17, 9, 7, 975), (17, 9, 8, 815)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c8_pass :
    ∀ e ∈ tableRppWLin_17_s19_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 865), (17, 10, 1, 865), (17, 10, 2, 865), (17, 10, 3, 865), (17, 10, 4, 865),
   (17, 10, 5, 865), (17, 10, 6, 865), (17, 10, 7, 865), (17, 10, 8, 865), (17, 10, 9, 719)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c9_pass :
    ∀ e ∈ tableRppWLin_17_s19_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 746), (17, 11, 1, 746), (17, 11, 2, 746), (17, 11, 3, 746), (17, 11, 4, 746),
   (17, 11, 5, 746), (17, 11, 6, 746), (17, 11, 7, 746), (17, 11, 8, 746), (17, 11, 9, 746),
   (17, 11, 10, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c10_pass :
    ∀ e ∈ tableRppWLin_17_s19_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 619), (17, 12, 1, 619), (17, 12, 2, 619), (17, 12, 3, 619), (17, 12, 4, 619),
   (17, 12, 5, 619), (17, 12, 6, 619), (17, 12, 7, 619), (17, 12, 8, 619), (17, 12, 9, 619),
   (17, 12, 10, 619), (17, 12, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c11_pass :
    ∀ e ∈ tableRppWLin_17_s19_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 489), (17, 13, 1, 489), (17, 13, 2, 489), (17, 13, 3, 489), (17, 13, 4, 489),
   (17, 13, 5, 489), (17, 13, 6, 489), (17, 13, 7, 489), (17, 13, 8, 489), (17, 13, 9, 489),
   (17, 13, 10, 489), (17, 13, 11, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c12_pass :
    ∀ e ∈ tableRppWLin_17_s19_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c13_pass :
    ∀ e ∈ tableRppWLin_17_s19_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 358), (17, 14, 1, 358), (17, 14, 2, 358), (17, 14, 3, 358), (17, 14, 4, 358),
   (17, 14, 5, 358), (17, 14, 6, 358), (17, 14, 7, 358), (17, 14, 8, 358), (17, 14, 9, 358),
   (17, 14, 10, 358), (17, 14, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c14_pass :
    ∀ e ∈ tableRppWLin_17_s19_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 316), (17, 14, 13, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c15_pass :
    ∀ e ∈ tableRppWLin_17_s19_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c16_pass :
    ∀ e ∈ tableRppWLin_17_s19_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

def tableRppWLin_17_s19_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 167), (17, 15, 13, 145), (17, 15, 14, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s19_c17_pass :
    ∀ e ∈ tableRppWLin_17_s19_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s19_c17 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [39/20, 43/20]`, `M = 256`. -/
def tableRppWLin_17_s19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s19_c0, tableRppWLin_17_s19_c1, tableRppWLin_17_s19_c2, tableRppWLin_17_s19_c3, tableRppWLin_17_s19_c4, tableRppWLin_17_s19_c5, tableRppWLin_17_s19_c6, tableRppWLin_17_s19_c7, tableRppWLin_17_s19_c8, tableRppWLin_17_s19_c9, tableRppWLin_17_s19_c10, tableRppWLin_17_s19_c11, tableRppWLin_17_s19_c12, tableRppWLin_17_s19_c13, tableRppWLin_17_s19_c14, tableRppWLin_17_s19_c15, tableRppWLin_17_s19_c16, tableRppWLin_17_s19_c17].flatten

theorem tableRppWLin_17_s19_pass :
    ∀ e ∈ tableRppWLin_17_s19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((43 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_17_s19, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s19_c0_pass e hel
  · exact tableRppWLin_17_s19_c1_pass e hel
  · exact tableRppWLin_17_s19_c2_pass e hel
  · exact tableRppWLin_17_s19_c3_pass e hel
  · exact tableRppWLin_17_s19_c4_pass e hel
  · exact tableRppWLin_17_s19_c5_pass e hel
  · exact tableRppWLin_17_s19_c6_pass e hel
  · exact tableRppWLin_17_s19_c7_pass e hel
  · exact tableRppWLin_17_s19_c8_pass e hel
  · exact tableRppWLin_17_s19_c9_pass e hel
  · exact tableRppWLin_17_s19_c10_pass e hel
  · exact tableRppWLin_17_s19_c11_pass e hel
  · exact tableRppWLin_17_s19_c12_pass e hel
  · exact tableRppWLin_17_s19_c13_pass e hel
  · exact tableRppWLin_17_s19_c14_pass e hel
  · exact tableRppWLin_17_s19_c15_pass e hel
  · exact tableRppWLin_17_s19_c16_pass e hel
  · exact tableRppWLin_17_s19_c17_pass e hel

def tableRppWLin_17_s20_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c0_pass :
    ∀ e ∈ tableRppWLin_17_s20_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1161), (17, 2, 1, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c1_pass :
    ∀ e ∈ tableRppWLin_17_s20_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1206), (17, 3, 1, 1206), (17, 3, 2, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c2_pass :
    ∀ e ∈ tableRppWLin_17_s20_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1247), (17, 4, 1, 1247), (17, 4, 2, 1247), (17, 4, 3, 950)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c3_pass :
    ∀ e ∈ tableRppWLin_17_s20_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1246), (17, 5, 1, 1246), (17, 5, 2, 1246), (17, 5, 3, 1246), (17, 5, 4, 991)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c4_pass :
    ∀ e ∈ tableRppWLin_17_s20_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1211), (17, 6, 1, 1211), (17, 6, 2, 1211), (17, 6, 3, 1211), (17, 6, 4, 1211),
   (17, 6, 5, 990)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c5_pass :
    ∀ e ∈ tableRppWLin_17_s20_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1152), (17, 7, 1, 1152), (17, 7, 2, 1152), (17, 7, 3, 1152), (17, 7, 4, 1152),
   (17, 7, 5, 1152), (17, 7, 6, 955)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c6_pass :
    ∀ e ∈ tableRppWLin_17_s20_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1071), (17, 8, 1, 1071), (17, 8, 2, 1071), (17, 8, 3, 1071), (17, 8, 4, 1071),
   (17, 8, 5, 1071), (17, 8, 6, 1071), (17, 8, 7, 896)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c7_pass :
    ∀ e ∈ tableRppWLin_17_s20_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 974), (17, 9, 1, 974), (17, 9, 2, 974), (17, 9, 3, 974), (17, 9, 4, 974),
   (17, 9, 5, 974), (17, 9, 6, 974), (17, 9, 7, 974), (17, 9, 8, 815)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c8_pass :
    ∀ e ∈ tableRppWLin_17_s20_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 864), (17, 10, 1, 864), (17, 10, 2, 864), (17, 10, 3, 864), (17, 10, 4, 864),
   (17, 10, 5, 864), (17, 10, 6, 864), (17, 10, 7, 864), (17, 10, 8, 864), (17, 10, 9, 718)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c9_pass :
    ∀ e ∈ tableRppWLin_17_s20_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 745), (17, 11, 1, 745), (17, 11, 2, 745), (17, 11, 3, 745), (17, 11, 4, 745),
   (17, 11, 5, 745), (17, 11, 6, 745), (17, 11, 7, 745), (17, 11, 8, 745), (17, 11, 9, 745),
   (17, 11, 10, 608)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c10_pass :
    ∀ e ∈ tableRppWLin_17_s20_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 619), (17, 12, 1, 619), (17, 12, 2, 619), (17, 12, 3, 619), (17, 12, 4, 619),
   (17, 12, 5, 619), (17, 12, 6, 619), (17, 12, 7, 619), (17, 12, 8, 619), (17, 12, 9, 619),
   (17, 12, 10, 619), (17, 12, 11, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c11_pass :
    ∀ e ∈ tableRppWLin_17_s20_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 488), (17, 13, 1, 488), (17, 13, 2, 488), (17, 13, 3, 488), (17, 13, 4, 488),
   (17, 13, 5, 488), (17, 13, 6, 488), (17, 13, 7, 488), (17, 13, 8, 488), (17, 13, 9, 488),
   (17, 13, 10, 488), (17, 13, 11, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c12_pass :
    ∀ e ∈ tableRppWLin_17_s20_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c13_pass :
    ∀ e ∈ tableRppWLin_17_s20_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c13 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 357), (17, 14, 1, 357), (17, 14, 2, 357), (17, 14, 3, 357), (17, 14, 4, 357),
   (17, 14, 5, 357), (17, 14, 6, 357), (17, 14, 7, 357), (17, 14, 8, 357), (17, 14, 9, 357),
   (17, 14, 10, 357), (17, 14, 11, 357)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c14_pass :
    ∀ e ∈ tableRppWLin_17_s20_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c14 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 315), (17, 14, 13, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c15_pass :
    ∀ e ∈ tableRppWLin_17_s20_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c15 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c16_pass :
    ∀ e ∈ tableRppWLin_17_s20_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c16 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_17_s20_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 166), (17, 15, 13, 144), (17, 15, 14, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s20_c17_pass :
    ∀ e ∈ tableRppWLin_17_s20_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 41 20 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s20_c17 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((41 : ℚ) / 20) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [41/20, 9/4]`, `M = 256`. -/
def tableRppWLin_17_s20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s20_c0, tableRppWLin_17_s20_c1, tableRppWLin_17_s20_c2, tableRppWLin_17_s20_c3, tableRppWLin_17_s20_c4, tableRppWLin_17_s20_c5, tableRppWLin_17_s20_c6, tableRppWLin_17_s20_c7, tableRppWLin_17_s20_c8, tableRppWLin_17_s20_c9, tableRppWLin_17_s20_c10, tableRppWLin_17_s20_c11, tableRppWLin_17_s20_c12, tableRppWLin_17_s20_c13, tableRppWLin_17_s20_c14, tableRppWLin_17_s20_c15, tableRppWLin_17_s20_c16, tableRppWLin_17_s20_c17].flatten

theorem tableRppWLin_17_s20_pass :
    ∀ e ∈ tableRppWLin_17_s20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((41 : ℚ) / 20) ((9 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_17_s20, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s20_c0_pass e hel
  · exact tableRppWLin_17_s20_c1_pass e hel
  · exact tableRppWLin_17_s20_c2_pass e hel
  · exact tableRppWLin_17_s20_c3_pass e hel
  · exact tableRppWLin_17_s20_c4_pass e hel
  · exact tableRppWLin_17_s20_c5_pass e hel
  · exact tableRppWLin_17_s20_c6_pass e hel
  · exact tableRppWLin_17_s20_c7_pass e hel
  · exact tableRppWLin_17_s20_c8_pass e hel
  · exact tableRppWLin_17_s20_c9_pass e hel
  · exact tableRppWLin_17_s20_c10_pass e hel
  · exact tableRppWLin_17_s20_c11_pass e hel
  · exact tableRppWLin_17_s20_c12_pass e hel
  · exact tableRppWLin_17_s20_c13_pass e hel
  · exact tableRppWLin_17_s20_c14_pass e hel
  · exact tableRppWLin_17_s20_c15_pass e hel
  · exact tableRppWLin_17_s20_c16_pass e hel
  · exact tableRppWLin_17_s20_c17_pass e hel

def tableRppWLin_17_s21_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c0_pass :
    ∀ e ∈ tableRppWLin_17_s21_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1168), (17, 2, 1, 820)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c1_pass :
    ∀ e ∈ tableRppWLin_17_s21_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1206), (17, 3, 1, 1206), (17, 3, 2, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c2_pass :
    ∀ e ∈ tableRppWLin_17_s21_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1245), (17, 4, 1, 1245), (17, 4, 2, 1245), (17, 4, 3, 950)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c3_pass :
    ∀ e ∈ tableRppWLin_17_s21_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1244), (17, 5, 1, 1244), (17, 5, 2, 1244), (17, 5, 3, 1244), (17, 5, 4, 989)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c4_pass :
    ∀ e ∈ tableRppWLin_17_s21_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1209), (17, 6, 1, 1209), (17, 6, 2, 1209), (17, 6, 3, 1209), (17, 6, 4, 1209),
   (17, 6, 5, 988)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c5_pass :
    ∀ e ∈ tableRppWLin_17_s21_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1149), (17, 7, 1, 1149), (17, 7, 2, 1149), (17, 7, 3, 1149), (17, 7, 4, 1149),
   (17, 7, 5, 1149), (17, 7, 6, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c6_pass :
    ∀ e ∈ tableRppWLin_17_s21_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1069), (17, 8, 1, 1069), (17, 8, 2, 1069), (17, 8, 3, 1069), (17, 8, 4, 1069),
   (17, 8, 5, 1069), (17, 8, 6, 1069), (17, 8, 7, 893)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c7_pass :
    ∀ e ∈ tableRppWLin_17_s21_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 972), (17, 9, 1, 972), (17, 9, 2, 972), (17, 9, 3, 972), (17, 9, 4, 972),
   (17, 9, 5, 972), (17, 9, 6, 972), (17, 9, 7, 972), (17, 9, 8, 813)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c8_pass :
    ∀ e ∈ tableRppWLin_17_s21_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 862), (17, 10, 1, 862), (17, 10, 2, 862), (17, 10, 3, 862), (17, 10, 4, 862),
   (17, 10, 5, 862), (17, 10, 6, 862), (17, 10, 7, 862), (17, 10, 8, 862), (17, 10, 9, 716)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c9_pass :
    ∀ e ∈ tableRppWLin_17_s21_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 742), (17, 11, 1, 742), (17, 11, 2, 742), (17, 11, 3, 742), (17, 11, 4, 742),
   (17, 11, 5, 742), (17, 11, 6, 742), (17, 11, 7, 742), (17, 11, 8, 742), (17, 11, 9, 742),
   (17, 11, 10, 606)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c10_pass :
    ∀ e ∈ tableRppWLin_17_s21_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 616), (17, 12, 1, 616), (17, 12, 2, 616), (17, 12, 3, 616), (17, 12, 4, 616),
   (17, 12, 5, 616), (17, 12, 6, 616), (17, 12, 7, 616), (17, 12, 8, 616), (17, 12, 9, 616),
   (17, 12, 10, 616), (17, 12, 11, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c11_pass :
    ∀ e ∈ tableRppWLin_17_s21_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 485), (17, 13, 1, 485), (17, 13, 2, 485), (17, 13, 3, 485), (17, 13, 4, 485),
   (17, 13, 5, 485), (17, 13, 6, 485), (17, 13, 7, 485), (17, 13, 8, 485), (17, 13, 9, 485),
   (17, 13, 10, 485), (17, 13, 11, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c12_pass :
    ∀ e ∈ tableRppWLin_17_s21_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c12 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c13_pass :
    ∀ e ∈ tableRppWLin_17_s21_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c13 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 354), (17, 14, 1, 354), (17, 14, 2, 354), (17, 14, 3, 354), (17, 14, 4, 354),
   (17, 14, 5, 354), (17, 14, 6, 354), (17, 14, 7, 354), (17, 14, 8, 354), (17, 14, 9, 354),
   (17, 14, 10, 354), (17, 14, 11, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c14_pass :
    ∀ e ∈ tableRppWLin_17_s21_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c14 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 312), (17, 14, 13, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c15_pass :
    ∀ e ∈ tableRppWLin_17_s21_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c15 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c16_pass :
    ∀ e ∈ tableRppWLin_17_s21_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c16 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s21_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 162), (17, 15, 13, 140), (17, 15, 14, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s21_c17_pass :
    ∀ e ∈ tableRppWLin_17_s21_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 43 20 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s21_c17 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((43 : ℚ) / 20) by norm_num, show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [43/20, 27/10]`, `M = 256`. -/
def tableRppWLin_17_s21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s21_c0, tableRppWLin_17_s21_c1, tableRppWLin_17_s21_c2, tableRppWLin_17_s21_c3, tableRppWLin_17_s21_c4, tableRppWLin_17_s21_c5, tableRppWLin_17_s21_c6, tableRppWLin_17_s21_c7, tableRppWLin_17_s21_c8, tableRppWLin_17_s21_c9, tableRppWLin_17_s21_c10, tableRppWLin_17_s21_c11, tableRppWLin_17_s21_c12, tableRppWLin_17_s21_c13, tableRppWLin_17_s21_c14, tableRppWLin_17_s21_c15, tableRppWLin_17_s21_c16, tableRppWLin_17_s21_c17].flatten

theorem tableRppWLin_17_s21_pass :
    ∀ e ∈ tableRppWLin_17_s21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((43 : ℚ) / 20) ((27 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s21, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s21_c0_pass e hel
  · exact tableRppWLin_17_s21_c1_pass e hel
  · exact tableRppWLin_17_s21_c2_pass e hel
  · exact tableRppWLin_17_s21_c3_pass e hel
  · exact tableRppWLin_17_s21_c4_pass e hel
  · exact tableRppWLin_17_s21_c5_pass e hel
  · exact tableRppWLin_17_s21_c6_pass e hel
  · exact tableRppWLin_17_s21_c7_pass e hel
  · exact tableRppWLin_17_s21_c8_pass e hel
  · exact tableRppWLin_17_s21_c9_pass e hel
  · exact tableRppWLin_17_s21_c10_pass e hel
  · exact tableRppWLin_17_s21_c11_pass e hel
  · exact tableRppWLin_17_s21_c12_pass e hel
  · exact tableRppWLin_17_s21_c13_pass e hel
  · exact tableRppWLin_17_s21_c14_pass e hel
  · exact tableRppWLin_17_s21_c15_pass e hel
  · exact tableRppWLin_17_s21_c16_pass e hel
  · exact tableRppWLin_17_s21_c17_pass e hel

def tableRppWLin_17_s22_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c0_pass :
    ∀ e ∈ tableRppWLin_17_s22_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1174), (17, 2, 1, 823)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c1_pass :
    ∀ e ∈ tableRppWLin_17_s22_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1208), (17, 3, 1, 1208), (17, 3, 2, 918)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c2_pass :
    ∀ e ∈ tableRppWLin_17_s22_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1244), (17, 4, 1, 1244), (17, 4, 2, 1244), (17, 4, 3, 952)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c3_pass :
    ∀ e ∈ tableRppWLin_17_s22_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1243), (17, 5, 1, 1243), (17, 5, 2, 1243), (17, 5, 3, 1243), (17, 5, 4, 988)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c4_pass :
    ∀ e ∈ tableRppWLin_17_s22_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1209), (17, 6, 1, 1209), (17, 6, 2, 1209), (17, 6, 3, 1209), (17, 6, 4, 1209),
   (17, 6, 5, 987)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c5_pass :
    ∀ e ∈ tableRppWLin_17_s22_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1148), (17, 7, 1, 1148), (17, 7, 2, 1148), (17, 7, 3, 1148), (17, 7, 4, 1148),
   (17, 7, 5, 1148), (17, 7, 6, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c6_pass :
    ∀ e ∈ tableRppWLin_17_s22_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1068), (17, 8, 1, 1068), (17, 8, 2, 1068), (17, 8, 3, 1068), (17, 8, 4, 1068),
   (17, 8, 5, 1068), (17, 8, 6, 1068), (17, 8, 7, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c7_pass :
    ∀ e ∈ tableRppWLin_17_s22_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 971), (17, 9, 1, 971), (17, 9, 2, 971), (17, 9, 3, 971), (17, 9, 4, 971),
   (17, 9, 5, 971), (17, 9, 6, 971), (17, 9, 7, 971), (17, 9, 8, 812)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c8_pass :
    ∀ e ∈ tableRppWLin_17_s22_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 861), (17, 10, 1, 861), (17, 10, 2, 861), (17, 10, 3, 861), (17, 10, 4, 861),
   (17, 10, 5, 861), (17, 10, 6, 861), (17, 10, 7, 861), (17, 10, 8, 861), (17, 10, 9, 715)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c9_pass :
    ∀ e ∈ tableRppWLin_17_s22_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 741), (17, 11, 1, 741), (17, 11, 2, 741), (17, 11, 3, 741), (17, 11, 4, 741),
   (17, 11, 5, 741), (17, 11, 6, 741), (17, 11, 7, 741), (17, 11, 8, 741), (17, 11, 9, 741),
   (17, 11, 10, 605)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c10_pass :
    ∀ e ∈ tableRppWLin_17_s22_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 614), (17, 12, 1, 614), (17, 12, 2, 614), (17, 12, 3, 614), (17, 12, 4, 614),
   (17, 12, 5, 614), (17, 12, 6, 614), (17, 12, 7, 614), (17, 12, 8, 614), (17, 12, 9, 614),
   (17, 12, 10, 614), (17, 12, 11, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c11_pass :
    ∀ e ∈ tableRppWLin_17_s22_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 484), (17, 13, 1, 484), (17, 13, 2, 484), (17, 13, 3, 484), (17, 13, 4, 484),
   (17, 13, 5, 484), (17, 13, 6, 484), (17, 13, 7, 484), (17, 13, 8, 484), (17, 13, 9, 484),
   (17, 13, 10, 484), (17, 13, 11, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c12_pass :
    ∀ e ∈ tableRppWLin_17_s22_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c13_pass :
    ∀ e ∈ tableRppWLin_17_s22_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 352), (17, 14, 1, 352), (17, 14, 2, 352), (17, 14, 3, 352), (17, 14, 4, 352),
   (17, 14, 5, 352), (17, 14, 6, 352), (17, 14, 7, 352), (17, 14, 8, 352), (17, 14, 9, 352),
   (17, 14, 10, 352), (17, 14, 11, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c14_pass :
    ∀ e ∈ tableRppWLin_17_s22_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 310), (17, 14, 13, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c15_pass :
    ∀ e ∈ tableRppWLin_17_s22_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 169), (17, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c16_pass :
    ∀ e ∈ tableRppWLin_17_s22_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s22_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 160), (17, 15, 13, 139), (17, 15, 14, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s22_c17_pass :
    ∀ e ∈ tableRppWLin_17_s22_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s22_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [9/4, 29/10]`, `M = 256`. -/
def tableRppWLin_17_s22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s22_c0, tableRppWLin_17_s22_c1, tableRppWLin_17_s22_c2, tableRppWLin_17_s22_c3, tableRppWLin_17_s22_c4, tableRppWLin_17_s22_c5, tableRppWLin_17_s22_c6, tableRppWLin_17_s22_c7, tableRppWLin_17_s22_c8, tableRppWLin_17_s22_c9, tableRppWLin_17_s22_c10, tableRppWLin_17_s22_c11, tableRppWLin_17_s22_c12, tableRppWLin_17_s22_c13, tableRppWLin_17_s22_c14, tableRppWLin_17_s22_c15, tableRppWLin_17_s22_c16, tableRppWLin_17_s22_c17].flatten

theorem tableRppWLin_17_s22_pass :
    ∀ e ∈ tableRppWLin_17_s22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s22, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s22_c0_pass e hel
  · exact tableRppWLin_17_s22_c1_pass e hel
  · exact tableRppWLin_17_s22_c2_pass e hel
  · exact tableRppWLin_17_s22_c3_pass e hel
  · exact tableRppWLin_17_s22_c4_pass e hel
  · exact tableRppWLin_17_s22_c5_pass e hel
  · exact tableRppWLin_17_s22_c6_pass e hel
  · exact tableRppWLin_17_s22_c7_pass e hel
  · exact tableRppWLin_17_s22_c8_pass e hel
  · exact tableRppWLin_17_s22_c9_pass e hel
  · exact tableRppWLin_17_s22_c10_pass e hel
  · exact tableRppWLin_17_s22_c11_pass e hel
  · exact tableRppWLin_17_s22_c12_pass e hel
  · exact tableRppWLin_17_s22_c13_pass e hel
  · exact tableRppWLin_17_s22_c14_pass e hel
  · exact tableRppWLin_17_s22_c15_pass e hel
  · exact tableRppWLin_17_s22_c16_pass e hel
  · exact tableRppWLin_17_s22_c17_pass e hel

def tableRppWLin_17_s23_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c0_pass :
    ∀ e ∈ tableRppWLin_17_s23_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1197), (17, 2, 1, 833)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c1_pass :
    ∀ e ∈ tableRppWLin_17_s23_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1230), (17, 3, 1, 1230), (17, 3, 2, 941)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c2_pass :
    ∀ e ∈ tableRppWLin_17_s23_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1244), (17, 4, 1, 1244), (17, 4, 2, 1244), (17, 4, 3, 974)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c3_pass :
    ∀ e ∈ tableRppWLin_17_s23_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1239), (17, 5, 1, 1239), (17, 5, 2, 1239), (17, 5, 3, 1239), (17, 5, 4, 988)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c4_pass :
    ∀ e ∈ tableRppWLin_17_s23_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1201), (17, 6, 1, 1201), (17, 6, 2, 1201), (17, 6, 3, 1201), (17, 6, 4, 1201),
   (17, 6, 5, 983)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c5_pass :
    ∀ e ∈ tableRppWLin_17_s23_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1141), (17, 7, 1, 1141), (17, 7, 2, 1141), (17, 7, 3, 1141), (17, 7, 4, 1141),
   (17, 7, 5, 1141), (17, 7, 6, 945)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c6_pass :
    ∀ e ∈ tableRppWLin_17_s23_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1060), (17, 8, 1, 1060), (17, 8, 2, 1060), (17, 8, 3, 1060), (17, 8, 4, 1060),
   (17, 8, 5, 1060), (17, 8, 6, 1060), (17, 8, 7, 885)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c7_pass :
    ∀ e ∈ tableRppWLin_17_s23_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 962), (17, 9, 1, 962), (17, 9, 2, 962), (17, 9, 3, 962), (17, 9, 4, 962),
   (17, 9, 5, 962), (17, 9, 6, 962), (17, 9, 7, 962), (17, 9, 8, 804)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c8_pass :
    ∀ e ∈ tableRppWLin_17_s23_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 852), (17, 10, 1, 852), (17, 10, 2, 852), (17, 10, 3, 852), (17, 10, 4, 852),
   (17, 10, 5, 852), (17, 10, 6, 852), (17, 10, 7, 852), (17, 10, 8, 852), (17, 10, 9, 706)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c9_pass :
    ∀ e ∈ tableRppWLin_17_s23_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 732), (17, 11, 1, 732), (17, 11, 2, 732), (17, 11, 3, 732), (17, 11, 4, 732),
   (17, 11, 5, 732), (17, 11, 6, 732), (17, 11, 7, 732), (17, 11, 8, 732), (17, 11, 9, 732),
   (17, 11, 10, 596)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c10_pass :
    ∀ e ∈ tableRppWLin_17_s23_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 604), (17, 12, 1, 604), (17, 12, 2, 604), (17, 12, 3, 604), (17, 12, 4, 604),
   (17, 12, 5, 604), (17, 12, 6, 604), (17, 12, 7, 604), (17, 12, 8, 604), (17, 12, 9, 604),
   (17, 12, 10, 604), (17, 12, 11, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c11_pass :
    ∀ e ∈ tableRppWLin_17_s23_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 472), (17, 13, 1, 472), (17, 13, 2, 472), (17, 13, 3, 472), (17, 13, 4, 472),
   (17, 13, 5, 472), (17, 13, 6, 472), (17, 13, 7, 472), (17, 13, 8, 472), (17, 13, 9, 472),
   (17, 13, 10, 472), (17, 13, 11, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c12_pass :
    ∀ e ∈ tableRppWLin_17_s23_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c13_pass :
    ∀ e ∈ tableRppWLin_17_s23_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 340), (17, 14, 1, 340), (17, 14, 2, 340), (17, 14, 3, 340), (17, 14, 4, 340),
   (17, 14, 5, 340), (17, 14, 6, 340), (17, 14, 7, 340), (17, 14, 8, 340), (17, 14, 9, 340),
   (17, 14, 10, 340), (17, 14, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c14_pass :
    ∀ e ∈ tableRppWLin_17_s23_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 298), (17, 14, 13, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c15_pass :
    ∀ e ∈ tableRppWLin_17_s23_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 168), (17, 15, 11, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c16_pass :
    ∀ e ∈ tableRppWLin_17_s23_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_17_s23_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 146), (17, 15, 13, 125), (17, 15, 14, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s23_c17_pass :
    ∀ e ∈ tableRppWLin_17_s23_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s23_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((27 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [27/10, 9/2]`, `M = 256`. -/
def tableRppWLin_17_s23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s23_c0, tableRppWLin_17_s23_c1, tableRppWLin_17_s23_c2, tableRppWLin_17_s23_c3, tableRppWLin_17_s23_c4, tableRppWLin_17_s23_c5, tableRppWLin_17_s23_c6, tableRppWLin_17_s23_c7, tableRppWLin_17_s23_c8, tableRppWLin_17_s23_c9, tableRppWLin_17_s23_c10, tableRppWLin_17_s23_c11, tableRppWLin_17_s23_c12, tableRppWLin_17_s23_c13, tableRppWLin_17_s23_c14, tableRppWLin_17_s23_c15, tableRppWLin_17_s23_c16, tableRppWLin_17_s23_c17].flatten

theorem tableRppWLin_17_s23_pass :
    ∀ e ∈ tableRppWLin_17_s23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 10) ((9 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_17_s23, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s23_c0_pass e hel
  · exact tableRppWLin_17_s23_c1_pass e hel
  · exact tableRppWLin_17_s23_c2_pass e hel
  · exact tableRppWLin_17_s23_c3_pass e hel
  · exact tableRppWLin_17_s23_c4_pass e hel
  · exact tableRppWLin_17_s23_c5_pass e hel
  · exact tableRppWLin_17_s23_c6_pass e hel
  · exact tableRppWLin_17_s23_c7_pass e hel
  · exact tableRppWLin_17_s23_c8_pass e hel
  · exact tableRppWLin_17_s23_c9_pass e hel
  · exact tableRppWLin_17_s23_c10_pass e hel
  · exact tableRppWLin_17_s23_c11_pass e hel
  · exact tableRppWLin_17_s23_c12_pass e hel
  · exact tableRppWLin_17_s23_c13_pass e hel
  · exact tableRppWLin_17_s23_c14_pass e hel
  · exact tableRppWLin_17_s23_c15_pass e hel
  · exact tableRppWLin_17_s23_c16_pass e hel
  · exact tableRppWLin_17_s23_c17_pass e hel

def tableRppWLin_17_s24_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c0_pass :
    ∀ e ∈ tableRppWLin_17_s24_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1204), (17, 2, 1, 837)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c1_pass :
    ∀ e ∈ tableRppWLin_17_s24_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1240), (17, 3, 1, 1240), (17, 3, 2, 948)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c2_pass :
    ∀ e ∈ tableRppWLin_17_s24_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1244), (17, 4, 1, 1244), (17, 4, 2, 1244), (17, 4, 3, 984)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c3_pass :
    ∀ e ∈ tableRppWLin_17_s24_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1239), (17, 5, 1, 1239), (17, 5, 2, 1239), (17, 5, 3, 1239), (17, 5, 4, 988)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c4_pass :
    ∀ e ∈ tableRppWLin_17_s24_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1201), (17, 6, 1, 1201), (17, 6, 2, 1201), (17, 6, 3, 1201), (17, 6, 4, 1201),
   (17, 6, 5, 983)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c5_pass :
    ∀ e ∈ tableRppWLin_17_s24_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1139), (17, 7, 1, 1139), (17, 7, 2, 1139), (17, 7, 3, 1139), (17, 7, 4, 1139),
   (17, 7, 5, 1139), (17, 7, 6, 945)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c6_pass :
    ∀ e ∈ tableRppWLin_17_s24_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1057), (17, 8, 1, 1057), (17, 8, 2, 1057), (17, 8, 3, 1057), (17, 8, 4, 1057),
   (17, 8, 5, 1057), (17, 8, 6, 1057), (17, 8, 7, 883)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c7_pass :
    ∀ e ∈ tableRppWLin_17_s24_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 960), (17, 9, 1, 960), (17, 9, 2, 960), (17, 9, 3, 960), (17, 9, 4, 960),
   (17, 9, 5, 960), (17, 9, 6, 960), (17, 9, 7, 960), (17, 9, 8, 801)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c8_pass :
    ∀ e ∈ tableRppWLin_17_s24_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 849), (17, 10, 1, 849), (17, 10, 2, 849), (17, 10, 3, 849), (17, 10, 4, 849),
   (17, 10, 5, 849), (17, 10, 6, 849), (17, 10, 7, 849), (17, 10, 8, 849), (17, 10, 9, 704)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c9_pass :
    ∀ e ∈ tableRppWLin_17_s24_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 729), (17, 11, 1, 729), (17, 11, 2, 729), (17, 11, 3, 729), (17, 11, 4, 729),
   (17, 11, 5, 729), (17, 11, 6, 729), (17, 11, 7, 729), (17, 11, 8, 729), (17, 11, 9, 729),
   (17, 11, 10, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c10_pass :
    ∀ e ∈ tableRppWLin_17_s24_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 601), (17, 12, 1, 601), (17, 12, 2, 601), (17, 12, 3, 601), (17, 12, 4, 601),
   (17, 12, 5, 601), (17, 12, 6, 601), (17, 12, 7, 601), (17, 12, 8, 601), (17, 12, 9, 601),
   (17, 12, 10, 601), (17, 12, 11, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c11_pass :
    ∀ e ∈ tableRppWLin_17_s24_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 469), (17, 13, 1, 469), (17, 13, 2, 469), (17, 13, 3, 469), (17, 13, 4, 469),
   (17, 13, 5, 469), (17, 13, 6, 469), (17, 13, 7, 469), (17, 13, 8, 469), (17, 13, 9, 469),
   (17, 13, 10, 469), (17, 13, 11, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c12_pass :
    ∀ e ∈ tableRppWLin_17_s24_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c13_pass :
    ∀ e ∈ tableRppWLin_17_s24_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 336), (17, 14, 1, 336), (17, 14, 2, 336), (17, 14, 3, 336), (17, 14, 4, 336),
   (17, 14, 5, 336), (17, 14, 6, 336), (17, 14, 7, 336), (17, 14, 8, 336), (17, 14, 9, 336),
   (17, 14, 10, 336), (17, 14, 11, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c14_pass :
    ∀ e ∈ tableRppWLin_17_s24_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 295), (17, 14, 13, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c15_pass :
    ∀ e ∈ tableRppWLin_17_s24_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 169), (17, 15, 2, 169), (17, 15, 3, 169), (17, 15, 4, 169),
   (17, 15, 5, 169), (17, 15, 6, 169), (17, 15, 7, 169), (17, 15, 8, 169), (17, 15, 9, 169),
   (17, 15, 10, 163), (17, 15, 11, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c16_pass :
    ∀ e ∈ tableRppWLin_17_s24_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def tableRppWLin_17_s24_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 142), (17, 15, 13, 121), (17, 15, 14, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s24_c17_pass :
    ∀ e ∈ tableRppWLin_17_s24_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s24_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [29/10, 5/1]`, `M = 256`. -/
def tableRppWLin_17_s24 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s24_c0, tableRppWLin_17_s24_c1, tableRppWLin_17_s24_c2, tableRppWLin_17_s24_c3, tableRppWLin_17_s24_c4, tableRppWLin_17_s24_c5, tableRppWLin_17_s24_c6, tableRppWLin_17_s24_c7, tableRppWLin_17_s24_c8, tableRppWLin_17_s24_c9, tableRppWLin_17_s24_c10, tableRppWLin_17_s24_c11, tableRppWLin_17_s24_c12, tableRppWLin_17_s24_c13, tableRppWLin_17_s24_c14, tableRppWLin_17_s24_c15, tableRppWLin_17_s24_c16, tableRppWLin_17_s24_c17].flatten

theorem tableRppWLin_17_s24_pass :
    ∀ e ∈ tableRppWLin_17_s24, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((5 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_17_s24, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s24_c0_pass e hel
  · exact tableRppWLin_17_s24_c1_pass e hel
  · exact tableRppWLin_17_s24_c2_pass e hel
  · exact tableRppWLin_17_s24_c3_pass e hel
  · exact tableRppWLin_17_s24_c4_pass e hel
  · exact tableRppWLin_17_s24_c5_pass e hel
  · exact tableRppWLin_17_s24_c6_pass e hel
  · exact tableRppWLin_17_s24_c7_pass e hel
  · exact tableRppWLin_17_s24_c8_pass e hel
  · exact tableRppWLin_17_s24_c9_pass e hel
  · exact tableRppWLin_17_s24_c10_pass e hel
  · exact tableRppWLin_17_s24_c11_pass e hel
  · exact tableRppWLin_17_s24_c12_pass e hel
  · exact tableRppWLin_17_s24_c13_pass e hel
  · exact tableRppWLin_17_s24_c14_pass e hel
  · exact tableRppWLin_17_s24_c15_pass e hel
  · exact tableRppWLin_17_s24_c16_pass e hel
  · exact tableRppWLin_17_s24_c17_pass e hel

def tableRppWLin_17_s25_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c0_pass :
    ∀ e ∈ tableRppWLin_17_s25_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1239), (17, 2, 1, 824)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c1_pass :
    ∀ e ∈ tableRppWLin_17_s25_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1289), (17, 3, 1, 1289), (17, 3, 2, 983)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c2_pass :
    ∀ e ∈ tableRppWLin_17_s25_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1287), (17, 4, 1, 1287), (17, 4, 2, 1287), (17, 4, 3, 1033)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c3_pass :
    ∀ e ∈ tableRppWLin_17_s25_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1252), (17, 5, 1, 1252), (17, 5, 2, 1252), (17, 5, 3, 1252), (17, 5, 4, 1031)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c4_pass :
    ∀ e ∈ tableRppWLin_17_s25_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1201), (17, 6, 1, 1201), (17, 6, 2, 1201), (17, 6, 3, 1201), (17, 6, 4, 1201),
   (17, 6, 5, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c5_pass :
    ∀ e ∈ tableRppWLin_17_s25_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1136), (17, 7, 1, 1136), (17, 7, 2, 1136), (17, 7, 3, 1136), (17, 7, 4, 1136),
   (17, 7, 5, 1136), (17, 7, 6, 945)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c6_pass :
    ∀ e ∈ tableRppWLin_17_s25_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1050), (17, 8, 1, 1050), (17, 8, 2, 1050), (17, 8, 3, 1050), (17, 8, 4, 1050),
   (17, 8, 5, 1050), (17, 8, 6, 1050), (17, 8, 7, 880)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c7_pass :
    ∀ e ∈ tableRppWLin_17_s25_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 945), (17, 9, 1, 945), (17, 9, 2, 945), (17, 9, 3, 945), (17, 9, 4, 945),
   (17, 9, 5, 945), (17, 9, 6, 945), (17, 9, 7, 945), (17, 9, 8, 794)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c8_pass :
    ∀ e ∈ tableRppWLin_17_s25_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 823), (17, 10, 1, 823), (17, 10, 2, 823), (17, 10, 3, 823), (17, 10, 4, 823),
   (17, 10, 5, 823), (17, 10, 6, 823), (17, 10, 7, 823), (17, 10, 8, 823), (17, 10, 9, 689)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c9_pass :
    ∀ e ∈ tableRppWLin_17_s25_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 696), (17, 11, 1, 696), (17, 11, 2, 696), (17, 11, 3, 696), (17, 11, 4, 696),
   (17, 11, 5, 696), (17, 11, 6, 696), (17, 11, 7, 696), (17, 11, 8, 696), (17, 11, 9, 696),
   (17, 11, 10, 567)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c10_pass :
    ∀ e ∈ tableRppWLin_17_s25_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 565), (17, 12, 1, 565), (17, 12, 2, 565), (17, 12, 3, 565), (17, 12, 4, 565),
   (17, 12, 5, 565), (17, 12, 6, 565), (17, 12, 7, 565), (17, 12, 8, 565), (17, 12, 9, 565),
   (17, 12, 10, 565), (17, 12, 11, 440)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c11_pass :
    ∀ e ∈ tableRppWLin_17_s25_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 431), (17, 13, 1, 431), (17, 13, 2, 431), (17, 13, 3, 431), (17, 13, 4, 431),
   (17, 13, 5, 431), (17, 13, 6, 431), (17, 13, 7, 431), (17, 13, 8, 431), (17, 13, 9, 431),
   (17, 13, 10, 431), (17, 13, 11, 431)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c12_pass :
    ∀ e ∈ tableRppWLin_17_s25_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 309)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c13_pass :
    ∀ e ∈ tableRppWLin_17_s25_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 302), (17, 14, 1, 302), (17, 14, 2, 302), (17, 14, 3, 302), (17, 14, 4, 302),
   (17, 14, 5, 302), (17, 14, 6, 302), (17, 14, 7, 302), (17, 14, 8, 302), (17, 14, 9, 302),
   (17, 14, 10, 302), (17, 14, 11, 302)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c14_pass :
    ∀ e ∈ tableRppWLin_17_s25_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 259), (17, 14, 13, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c15_pass :
    ∀ e ∈ tableRppWLin_17_s25_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 166), (17, 15, 2, 164), (17, 15, 3, 163), (17, 15, 4, 161),
   (17, 15, 5, 158), (17, 15, 6, 156), (17, 15, 7, 153), (17, 15, 8, 149), (17, 15, 9, 143),
   (17, 15, 10, 137), (17, 15, 11, 127)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c16_pass :
    ∀ e ∈ tableRppWLin_17_s25_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_17_s25_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 113), (17, 15, 13, 90), (17, 15, 14, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s25_c17_pass :
    ∀ e ∈ tableRppWLin_17_s25_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s25_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [9/2, 11/1]`, `M = 256`. -/
def tableRppWLin_17_s25 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s25_c0, tableRppWLin_17_s25_c1, tableRppWLin_17_s25_c2, tableRppWLin_17_s25_c3, tableRppWLin_17_s25_c4, tableRppWLin_17_s25_c5, tableRppWLin_17_s25_c6, tableRppWLin_17_s25_c7, tableRppWLin_17_s25_c8, tableRppWLin_17_s25_c9, tableRppWLin_17_s25_c10, tableRppWLin_17_s25_c11, tableRppWLin_17_s25_c12, tableRppWLin_17_s25_c13, tableRppWLin_17_s25_c14, tableRppWLin_17_s25_c15, tableRppWLin_17_s25_c16, tableRppWLin_17_s25_c17].flatten

theorem tableRppWLin_17_s25_pass :
    ∀ e ∈ tableRppWLin_17_s25, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_17_s25, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s25_c0_pass e hel
  · exact tableRppWLin_17_s25_c1_pass e hel
  · exact tableRppWLin_17_s25_c2_pass e hel
  · exact tableRppWLin_17_s25_c3_pass e hel
  · exact tableRppWLin_17_s25_c4_pass e hel
  · exact tableRppWLin_17_s25_c5_pass e hel
  · exact tableRppWLin_17_s25_c6_pass e hel
  · exact tableRppWLin_17_s25_c7_pass e hel
  · exact tableRppWLin_17_s25_c8_pass e hel
  · exact tableRppWLin_17_s25_c9_pass e hel
  · exact tableRppWLin_17_s25_c10_pass e hel
  · exact tableRppWLin_17_s25_c11_pass e hel
  · exact tableRppWLin_17_s25_c12_pass e hel
  · exact tableRppWLin_17_s25_c13_pass e hel
  · exact tableRppWLin_17_s25_c14_pass e hel
  · exact tableRppWLin_17_s25_c15_pass e hel
  · exact tableRppWLin_17_s25_c16_pass e hel
  · exact tableRppWLin_17_s25_c17_pass e hel

def tableRppWLin_17_s26_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c0_pass :
    ∀ e ∈ tableRppWLin_17_s26_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1238), (17, 2, 1, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c1_pass :
    ∀ e ∈ tableRppWLin_17_s26_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1298), (17, 3, 1, 1298), (17, 3, 2, 982)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c2_pass :
    ∀ e ∈ tableRppWLin_17_s26_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1298), (17, 4, 1, 1298), (17, 4, 2, 1298), (17, 4, 3, 1042)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c3_pass :
    ∀ e ∈ tableRppWLin_17_s26_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1261), (17, 5, 1, 1261), (17, 5, 2, 1261), (17, 5, 3, 1261), (17, 5, 4, 1042)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c4_pass :
    ∀ e ∈ tableRppWLin_17_s26_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1204), (17, 6, 1, 1204), (17, 6, 2, 1204), (17, 6, 3, 1204), (17, 6, 4, 1204),
   (17, 6, 5, 1005)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c5_pass :
    ∀ e ∈ tableRppWLin_17_s26_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1136), (17, 7, 1, 1136), (17, 7, 2, 1136), (17, 7, 3, 1136), (17, 7, 4, 1136),
   (17, 7, 5, 1136), (17, 7, 6, 948)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c6_pass :
    ∀ e ∈ tableRppWLin_17_s26_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1050), (17, 8, 1, 1050), (17, 8, 2, 1050), (17, 8, 3, 1050), (17, 8, 4, 1050),
   (17, 8, 5, 1050), (17, 8, 6, 1050), (17, 8, 7, 880)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c7_pass :
    ∀ e ∈ tableRppWLin_17_s26_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 944), (17, 9, 1, 944), (17, 9, 2, 944), (17, 9, 3, 944), (17, 9, 4, 944),
   (17, 9, 5, 944), (17, 9, 6, 944), (17, 9, 7, 944), (17, 9, 8, 794)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c8_pass :
    ∀ e ∈ tableRppWLin_17_s26_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 822), (17, 10, 1, 822), (17, 10, 2, 822), (17, 10, 3, 822), (17, 10, 4, 822),
   (17, 10, 5, 822), (17, 10, 6, 822), (17, 10, 7, 822), (17, 10, 8, 822), (17, 10, 9, 688)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c9_pass :
    ∀ e ∈ tableRppWLin_17_s26_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 692), (17, 11, 1, 692), (17, 11, 2, 692), (17, 11, 3, 692), (17, 11, 4, 692),
   (17, 11, 5, 692), (17, 11, 6, 692), (17, 11, 7, 692), (17, 11, 8, 692), (17, 11, 9, 692),
   (17, 11, 10, 566)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c10_pass :
    ∀ e ∈ tableRppWLin_17_s26_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 560), (17, 12, 1, 560), (17, 12, 2, 560), (17, 12, 3, 560), (17, 12, 4, 560),
   (17, 12, 5, 560), (17, 12, 6, 560), (17, 12, 7, 560), (17, 12, 8, 560), (17, 12, 9, 560),
   (17, 12, 10, 560), (17, 12, 11, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c11_pass :
    ∀ e ∈ tableRppWLin_17_s26_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 427), (17, 13, 1, 427), (17, 13, 2, 427), (17, 13, 3, 427), (17, 13, 4, 427),
   (17, 13, 5, 427), (17, 13, 6, 427), (17, 13, 7, 427), (17, 13, 8, 427), (17, 13, 9, 427),
   (17, 13, 10, 427), (17, 13, 11, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c12_pass :
    ∀ e ∈ tableRppWLin_17_s26_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c13_pass :
    ∀ e ∈ tableRppWLin_17_s26_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 299), (17, 14, 1, 299), (17, 14, 2, 299), (17, 14, 3, 299), (17, 14, 4, 299),
   (17, 14, 5, 299), (17, 14, 6, 299), (17, 14, 7, 299), (17, 14, 8, 299), (17, 14, 9, 299),
   (17, 14, 10, 299), (17, 14, 11, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c14_pass :
    ∀ e ∈ tableRppWLin_17_s26_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 256), (17, 14, 13, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c15_pass :
    ∀ e ∈ tableRppWLin_17_s26_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 164), (17, 15, 2, 163), (17, 15, 3, 161), (17, 15, 4, 159),
   (17, 15, 5, 157), (17, 15, 6, 154), (17, 15, 7, 151), (17, 15, 8, 147), (17, 15, 9, 142),
   (17, 15, 10, 135), (17, 15, 11, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c16_pass :
    ∀ e ∈ tableRppWLin_17_s26_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s26_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 111), (17, 15, 13, 88), (17, 15, 14, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s26_c17_pass :
    ∀ e ∈ tableRppWLin_17_s26_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s26_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [5/1, 119/10]`, `M = 256`. -/
def tableRppWLin_17_s26 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s26_c0, tableRppWLin_17_s26_c1, tableRppWLin_17_s26_c2, tableRppWLin_17_s26_c3, tableRppWLin_17_s26_c4, tableRppWLin_17_s26_c5, tableRppWLin_17_s26_c6, tableRppWLin_17_s26_c7, tableRppWLin_17_s26_c8, tableRppWLin_17_s26_c9, tableRppWLin_17_s26_c10, tableRppWLin_17_s26_c11, tableRppWLin_17_s26_c12, tableRppWLin_17_s26_c13, tableRppWLin_17_s26_c14, tableRppWLin_17_s26_c15, tableRppWLin_17_s26_c16, tableRppWLin_17_s26_c17].flatten

theorem tableRppWLin_17_s26_pass :
    ∀ e ∈ tableRppWLin_17_s26, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ)) ((119 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s26, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s26_c0_pass e hel
  · exact tableRppWLin_17_s26_c1_pass e hel
  · exact tableRppWLin_17_s26_c2_pass e hel
  · exact tableRppWLin_17_s26_c3_pass e hel
  · exact tableRppWLin_17_s26_c4_pass e hel
  · exact tableRppWLin_17_s26_c5_pass e hel
  · exact tableRppWLin_17_s26_c6_pass e hel
  · exact tableRppWLin_17_s26_c7_pass e hel
  · exact tableRppWLin_17_s26_c8_pass e hel
  · exact tableRppWLin_17_s26_c9_pass e hel
  · exact tableRppWLin_17_s26_c10_pass e hel
  · exact tableRppWLin_17_s26_c11_pass e hel
  · exact tableRppWLin_17_s26_c12_pass e hel
  · exact tableRppWLin_17_s26_c13_pass e hel
  · exact tableRppWLin_17_s26_c14_pass e hel
  · exact tableRppWLin_17_s26_c15_pass e hel
  · exact tableRppWLin_17_s26_c16_pass e hel
  · exact tableRppWLin_17_s26_c17_pass e hel

def tableRppWLin_17_s27_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 521)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c0_pass :
    ∀ e ∈ tableRppWLin_17_s27_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1238), (17, 2, 1, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c1_pass :
    ∀ e ∈ tableRppWLin_17_s27_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1314), (17, 3, 1, 1314), (17, 3, 2, 982)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c2_pass :
    ∀ e ∈ tableRppWLin_17_s27_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1328), (17, 4, 1, 1328), (17, 4, 2, 1328), (17, 4, 3, 1058)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c3_pass :
    ∀ e ∈ tableRppWLin_17_s27_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1300), (17, 5, 1, 1300), (17, 5, 2, 1300), (17, 5, 3, 1300), (17, 5, 4, 1072)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c4_pass :
    ∀ e ∈ tableRppWLin_17_s27_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1241), (17, 6, 1, 1241), (17, 6, 2, 1241), (17, 6, 3, 1241), (17, 6, 4, 1241),
   (17, 6, 5, 1044)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c5_pass :
    ∀ e ∈ tableRppWLin_17_s27_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1158), (17, 7, 1, 1158), (17, 7, 2, 1158), (17, 7, 3, 1158), (17, 7, 4, 1158),
   (17, 7, 5, 1158), (17, 7, 6, 985)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c6_pass :
    ∀ e ∈ tableRppWLin_17_s27_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 1058), (17, 8, 1, 1058), (17, 8, 2, 1058), (17, 8, 3, 1058), (17, 8, 4, 1058),
   (17, 8, 5, 1058), (17, 8, 6, 1058), (17, 8, 7, 902)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c7_pass :
    ∀ e ∈ tableRppWLin_17_s27_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 944), (17, 9, 1, 944), (17, 9, 2, 944), (17, 9, 3, 944), (17, 9, 4, 944),
   (17, 9, 5, 944), (17, 9, 6, 944), (17, 9, 7, 944), (17, 9, 8, 802)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c8_pass :
    ∀ e ∈ tableRppWLin_17_s27_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 822), (17, 10, 1, 822), (17, 10, 2, 822), (17, 10, 3, 822), (17, 10, 4, 822),
   (17, 10, 5, 822), (17, 10, 6, 822), (17, 10, 7, 822), (17, 10, 8, 822), (17, 10, 9, 688)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c9_pass :
    ∀ e ∈ tableRppWLin_17_s27_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 692), (17, 11, 1, 692), (17, 11, 2, 692), (17, 11, 3, 692), (17, 11, 4, 692),
   (17, 11, 5, 692), (17, 11, 6, 692), (17, 11, 7, 692), (17, 11, 8, 692), (17, 11, 9, 692),
   (17, 11, 10, 566)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c10_pass :
    ∀ e ∈ tableRppWLin_17_s27_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 560), (17, 12, 1, 560), (17, 12, 2, 560), (17, 12, 3, 560), (17, 12, 4, 560),
   (17, 12, 5, 560), (17, 12, 6, 560), (17, 12, 7, 560), (17, 12, 8, 560), (17, 12, 9, 560),
   (17, 12, 10, 560), (17, 12, 11, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c11_pass :
    ∀ e ∈ tableRppWLin_17_s27_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 427), (17, 13, 1, 427), (17, 13, 2, 427), (17, 13, 3, 427), (17, 13, 4, 427),
   (17, 13, 5, 427), (17, 13, 6, 427), (17, 13, 7, 427), (17, 13, 8, 427), (17, 13, 9, 427),
   (17, 13, 10, 427), (17, 13, 11, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c12_pass :
    ∀ e ∈ tableRppWLin_17_s27_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c13_pass :
    ∀ e ∈ tableRppWLin_17_s27_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 299), (17, 14, 1, 299), (17, 14, 2, 299), (17, 14, 3, 299), (17, 14, 4, 299),
   (17, 14, 5, 299), (17, 14, 6, 299), (17, 14, 7, 299), (17, 14, 8, 299), (17, 14, 9, 299),
   (17, 14, 10, 299), (17, 14, 11, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c14_pass :
    ∀ e ∈ tableRppWLin_17_s27_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 256), (17, 14, 13, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c15_pass :
    ∀ e ∈ tableRppWLin_17_s27_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 165), (17, 15, 1, 164), (17, 15, 2, 163), (17, 15, 3, 161), (17, 15, 4, 159),
   (17, 15, 5, 157), (17, 15, 6, 154), (17, 15, 7, 151), (17, 15, 8, 147), (17, 15, 9, 142),
   (17, 15, 10, 135), (17, 15, 11, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c16_pass :
    ∀ e ∈ tableRppWLin_17_s27_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

def tableRppWLin_17_s27_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 111), (17, 15, 13, 88), (17, 15, 14, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_17_s27_c17_pass :
    ∀ e ∈ tableRppWLin_17_s27_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 119 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_17_s27_c17 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((119 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((119 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 17`, `W ∈ [11/1, 119/10]`, `M = 256`. -/
def tableRppWLin_17_s27 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_17_s27_c0, tableRppWLin_17_s27_c1, tableRppWLin_17_s27_c2, tableRppWLin_17_s27_c3, tableRppWLin_17_s27_c4, tableRppWLin_17_s27_c5, tableRppWLin_17_s27_c6, tableRppWLin_17_s27_c7, tableRppWLin_17_s27_c8, tableRppWLin_17_s27_c9, tableRppWLin_17_s27_c10, tableRppWLin_17_s27_c11, tableRppWLin_17_s27_c12, tableRppWLin_17_s27_c13, tableRppWLin_17_s27_c14, tableRppWLin_17_s27_c15, tableRppWLin_17_s27_c16, tableRppWLin_17_s27_c17].flatten

theorem tableRppWLin_17_s27_pass :
    ∀ e ∈ tableRppWLin_17_s27, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((119 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_17_s27, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s27_c0_pass e hel
  · exact tableRppWLin_17_s27_c1_pass e hel
  · exact tableRppWLin_17_s27_c2_pass e hel
  · exact tableRppWLin_17_s27_c3_pass e hel
  · exact tableRppWLin_17_s27_c4_pass e hel
  · exact tableRppWLin_17_s27_c5_pass e hel
  · exact tableRppWLin_17_s27_c6_pass e hel
  · exact tableRppWLin_17_s27_c7_pass e hel
  · exact tableRppWLin_17_s27_c8_pass e hel
  · exact tableRppWLin_17_s27_c9_pass e hel
  · exact tableRppWLin_17_s27_c10_pass e hel
  · exact tableRppWLin_17_s27_c11_pass e hel
  · exact tableRppWLin_17_s27_c12_pass e hel
  · exact tableRppWLin_17_s27_c13_pass e hel
  · exact tableRppWLin_17_s27_c14_pass e hel
  · exact tableRppWLin_17_s27_c15_pass e hel
  · exact tableRppWLin_17_s27_c16_pass e hel
  · exact tableRppWLin_17_s27_c17_pass e hel

/-- Master list of verified `(n, W_lo, W_hi, rows)` linear-metric slices (`n = 17`, `M = 256`). -/
def rppWLinSliceTables : List (ℕ × ℚ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (17, (7 : ℚ) / 10, (9 : ℚ) / 10, tableRppWLin_17_s0),
  (17, (7 : ℚ) / 10, (1 : ℚ), tableRppWLin_17_s1),
  (17, (9 : ℚ) / 10, (1 : ℚ), tableRppWLin_17_s2),
  (17, (1 : ℚ), (23 : ℚ) / 20, tableRppWLin_17_s3),
  (17, (23 : ℚ) / 20, (5 : ℚ) / 4, tableRppWLin_17_s4),
  (17, (5 : ℚ) / 4, (13 : ℚ) / 10, tableRppWLin_17_s5),
  (17, (5 : ℚ) / 4, (27 : ℚ) / 20, tableRppWLin_17_s6),
  (17, (13 : ℚ) / 10, (27 : ℚ) / 20, tableRppWLin_17_s7),
  (17, (27 : ℚ) / 20, (7 : ℚ) / 5, tableRppWLin_17_s8),
  (17, (7 : ℚ) / 5, (29 : ℚ) / 20, tableRppWLin_17_s9),
  (17, (29 : ℚ) / 20, (3 : ℚ) / 2, tableRppWLin_17_s10),
  (17, (3 : ℚ) / 2, (31 : ℚ) / 20, tableRppWLin_17_s11),
  (17, (31 : ℚ) / 20, (8 : ℚ) / 5, tableRppWLin_17_s12),
  (17, (8 : ℚ) / 5, (33 : ℚ) / 20, tableRppWLin_17_s13),
  (17, (33 : ℚ) / 20, (17 : ℚ) / 10, tableRppWLin_17_s14),
  (17, (17 : ℚ) / 10, (9 : ℚ) / 5, tableRppWLin_17_s15),
  (17, (9 : ℚ) / 5, (19 : ℚ) / 10, tableRppWLin_17_s16),
  (17, (9 : ℚ) / 5, (39 : ℚ) / 20, tableRppWLin_17_s17),
  (17, (19 : ℚ) / 10, (41 : ℚ) / 20, tableRppWLin_17_s18),
  (17, (39 : ℚ) / 20, (43 : ℚ) / 20, tableRppWLin_17_s19),
  (17, (41 : ℚ) / 20, (9 : ℚ) / 4, tableRppWLin_17_s20),
  (17, (43 : ℚ) / 20, (27 : ℚ) / 10, tableRppWLin_17_s21),
  (17, (9 : ℚ) / 4, (29 : ℚ) / 10, tableRppWLin_17_s22),
  (17, (27 : ℚ) / 10, (9 : ℚ) / 2, tableRppWLin_17_s23),
  (17, (29 : ℚ) / 10, (5 : ℚ), tableRppWLin_17_s24),
  (17, (9 : ℚ) / 2, (11 : ℚ), tableRppWLin_17_s25),
  (17, (5 : ℚ), (119 : ℚ) / 10, tableRppWLin_17_s26),
  (17, (11 : ℚ), (119 : ℚ) / 10, tableRppWLin_17_s27)
]

/-- Global soundness of `rppWLinSliceTables`. -/
theorem rppAllOKWLinQ_table_sound :
    ∀ entry ∈ rppWLinSliceTables, ∀ e ∈ entry.2.2.2,
      RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 entry.2.1 entry.2.2.1 := by
  intro entry hentry e he
  simp only [rppWLinSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_17_s0_pass e he
  · exact tableRppWLin_17_s1_pass e he
  · exact tableRppWLin_17_s2_pass e he
  · exact tableRppWLin_17_s3_pass e he
  · exact tableRppWLin_17_s4_pass e he
  · exact tableRppWLin_17_s5_pass e he
  · exact tableRppWLin_17_s6_pass e he
  · exact tableRppWLin_17_s7_pass e he
  · exact tableRppWLin_17_s8_pass e he
  · exact tableRppWLin_17_s9_pass e he
  · exact tableRppWLin_17_s10_pass e he
  · exact tableRppWLin_17_s11_pass e he
  · exact tableRppWLin_17_s12_pass e he
  · exact tableRppWLin_17_s13_pass e he
  · exact tableRppWLin_17_s14_pass e he
  · exact tableRppWLin_17_s15_pass e he
  · exact tableRppWLin_17_s16_pass e he
  · exact tableRppWLin_17_s17_pass e he
  · exact tableRppWLin_17_s18_pass e he
  · exact tableRppWLin_17_s19_pass e he
  · exact tableRppWLin_17_s20_pass e he
  · exact tableRppWLin_17_s21_pass e he
  · exact tableRppWLin_17_s22_pass e he
  · exact tableRppWLin_17_s23_pass e he
  · exact tableRppWLin_17_s24_pass e he
  · exact tableRppWLin_17_s25_pass e he
  · exact tableRppWLin_17_s26_pass e he
  · exact tableRppWLin_17_s27_pass e he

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

end LonelyRunner.BudgetTablesWLin17
