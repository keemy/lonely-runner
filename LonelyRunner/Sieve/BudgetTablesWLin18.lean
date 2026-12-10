module

public import LonelyRunner.Sieve.LinearMetricW

@[expose] public section

/-!
# Kernel-Verified Linear-Metric `Mix(.70, 1.0)` W-Sliced Lemma R++ Budget Tables (`n = 18`, `Q = 256`, `ρmin = 2`, `M = 256`)

Generated deterministically by `tools/wbounds` (`lr-wbounds rpp-w --metric mix70_100`).
Certifies `RppAllOKWLinQ` (with `W_lo` / `u₀ = 1` split for `q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`)
purely in the Lean kernel (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.BudgetTablesWLin18

open LonelyRunner.LinearMetricW

def tableRppWLin_18_s0_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c0_pass :
    ∀ e ∈ tableRppWLin_18_s0_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1169), (18, 2, 1, 727)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c1_pass :
    ∀ e ∈ tableRppWLin_18_s0_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1280), (18, 3, 1, 1280), (18, 3, 2, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c2_pass :
    ∀ e ∈ tableRppWLin_18_s0_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1334), (18, 4, 1, 1334), (18, 4, 2, 1334), (18, 4, 3, 1024)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c3_pass :
    ∀ e ∈ tableRppWLin_18_s0_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1344), (18, 5, 1, 1344), (18, 5, 2, 1344), (18, 5, 3, 1344), (18, 5, 4, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c4_pass :
    ∀ e ∈ tableRppWLin_18_s0_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1320), (18, 6, 1, 1320), (18, 6, 2, 1320), (18, 6, 3, 1320), (18, 6, 4, 1320),
   (18, 6, 5, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c5_pass :
    ∀ e ∈ tableRppWLin_18_s0_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1269), (18, 7, 1, 1269), (18, 7, 2, 1269), (18, 7, 3, 1269), (18, 7, 4, 1269),
   (18, 7, 5, 1269), (18, 7, 6, 1064)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c6_pass :
    ∀ e ∈ tableRppWLin_18_s0_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1196), (18, 8, 1, 1196), (18, 8, 2, 1196), (18, 8, 3, 1196), (18, 8, 4, 1196),
   (18, 8, 5, 1196), (18, 8, 6, 1196), (18, 8, 7, 1013)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c7_pass :
    ∀ e ∈ tableRppWLin_18_s0_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1105), (18, 9, 1, 1105), (18, 9, 2, 1105), (18, 9, 3, 1105), (18, 9, 4, 1105),
   (18, 9, 5, 1105), (18, 9, 6, 1105), (18, 9, 7, 1105), (18, 9, 8, 940)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c8_pass :
    ∀ e ∈ tableRppWLin_18_s0_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 1001), (18, 10, 1, 1001), (18, 10, 2, 1001), (18, 10, 3, 1001), (18, 10, 4, 1001),
   (18, 10, 5, 1001), (18, 10, 6, 1001), (18, 10, 7, 1001), (18, 10, 8, 1001), (18, 10, 9, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c9_pass :
    ∀ e ∈ tableRppWLin_18_s0_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 885), (18, 11, 1, 885), (18, 11, 2, 885), (18, 11, 3, 885), (18, 11, 4, 885),
   (18, 11, 5, 885), (18, 11, 6, 885), (18, 11, 7, 885), (18, 11, 8, 885), (18, 11, 9, 885),
   (18, 11, 10, 745)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c10_pass :
    ∀ e ∈ tableRppWLin_18_s0_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 762), (18, 12, 1, 762), (18, 12, 2, 762), (18, 12, 3, 762), (18, 12, 4, 762),
   (18, 12, 5, 762), (18, 12, 6, 762), (18, 12, 7, 762), (18, 12, 8, 762), (18, 12, 9, 762),
   (18, 12, 10, 762), (18, 12, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c11_pass :
    ∀ e ∈ tableRppWLin_18_s0_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 633), (18, 13, 1, 633), (18, 13, 2, 633), (18, 13, 3, 633), (18, 13, 4, 633),
   (18, 13, 5, 633), (18, 13, 6, 633), (18, 13, 7, 633), (18, 13, 8, 633), (18, 13, 9, 633),
   (18, 13, 10, 633), (18, 13, 11, 633)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c12_pass :
    ∀ e ∈ tableRppWLin_18_s0_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 506)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c13_pass :
    ∀ e ∈ tableRppWLin_18_s0_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 501), (18, 14, 1, 501), (18, 14, 2, 501), (18, 14, 3, 501), (18, 14, 4, 501),
   (18, 14, 5, 501), (18, 14, 6, 501), (18, 14, 7, 501), (18, 14, 8, 501), (18, 14, 9, 501),
   (18, 14, 10, 501), (18, 14, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c14_pass :
    ∀ e ∈ tableRppWLin_18_s0_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 501), (18, 14, 13, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c15_pass :
    ∀ e ∈ tableRppWLin_18_s0_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 370), (18, 15, 1, 370), (18, 15, 2, 370), (18, 15, 3, 370), (18, 15, 4, 370),
   (18, 15, 5, 370), (18, 15, 6, 370), (18, 15, 7, 370), (18, 15, 8, 370), (18, 15, 9, 370),
   (18, 15, 10, 370), (18, 15, 11, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c16_pass :
    ∀ e ∈ tableRppWLin_18_s0_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 370), (18, 15, 13, 328), (18, 15, 14, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c17_pass :
    ∀ e ∈ tableRppWLin_18_s0_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c18_pass :
    ∀ e ∈ tableRppWLin_18_s0_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s0_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 156), (18, 16, 15, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s0_c19_pass :
    ∀ e ∈ tableRppWLin_18_s0_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s0_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [7/10, 9/10]`, `M = 256`. -/
def tableRppWLin_18_s0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s0_c0, tableRppWLin_18_s0_c1, tableRppWLin_18_s0_c2, tableRppWLin_18_s0_c3, tableRppWLin_18_s0_c4, tableRppWLin_18_s0_c5, tableRppWLin_18_s0_c6, tableRppWLin_18_s0_c7, tableRppWLin_18_s0_c8, tableRppWLin_18_s0_c9, tableRppWLin_18_s0_c10, tableRppWLin_18_s0_c11, tableRppWLin_18_s0_c12, tableRppWLin_18_s0_c13, tableRppWLin_18_s0_c14, tableRppWLin_18_s0_c15, tableRppWLin_18_s0_c16, tableRppWLin_18_s0_c17, tableRppWLin_18_s0_c18, tableRppWLin_18_s0_c19].flatten

theorem tableRppWLin_18_s0_pass :
    ∀ e ∈ tableRppWLin_18_s0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((9 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_18_s0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s0_c0_pass e hel
  · exact tableRppWLin_18_s0_c1_pass e hel
  · exact tableRppWLin_18_s0_c2_pass e hel
  · exact tableRppWLin_18_s0_c3_pass e hel
  · exact tableRppWLin_18_s0_c4_pass e hel
  · exact tableRppWLin_18_s0_c5_pass e hel
  · exact tableRppWLin_18_s0_c6_pass e hel
  · exact tableRppWLin_18_s0_c7_pass e hel
  · exact tableRppWLin_18_s0_c8_pass e hel
  · exact tableRppWLin_18_s0_c9_pass e hel
  · exact tableRppWLin_18_s0_c10_pass e hel
  · exact tableRppWLin_18_s0_c11_pass e hel
  · exact tableRppWLin_18_s0_c12_pass e hel
  · exact tableRppWLin_18_s0_c13_pass e hel
  · exact tableRppWLin_18_s0_c14_pass e hel
  · exact tableRppWLin_18_s0_c15_pass e hel
  · exact tableRppWLin_18_s0_c16_pass e hel
  · exact tableRppWLin_18_s0_c17_pass e hel
  · exact tableRppWLin_18_s0_c18_pass e hel
  · exact tableRppWLin_18_s0_c19_pass e hel

def tableRppWLin_18_s1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c0_pass :
    ∀ e ∈ tableRppWLin_18_s1_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1169), (18, 2, 1, 727)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c1_pass :
    ∀ e ∈ tableRppWLin_18_s1_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1280), (18, 3, 1, 1280), (18, 3, 2, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c2_pass :
    ∀ e ∈ tableRppWLin_18_s1_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1334), (18, 4, 1, 1334), (18, 4, 2, 1334), (18, 4, 3, 1024)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c3_pass :
    ∀ e ∈ tableRppWLin_18_s1_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1344), (18, 5, 1, 1344), (18, 5, 2, 1344), (18, 5, 3, 1344), (18, 5, 4, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c4_pass :
    ∀ e ∈ tableRppWLin_18_s1_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1319), (18, 6, 1, 1319), (18, 6, 2, 1319), (18, 6, 3, 1319), (18, 6, 4, 1319),
   (18, 6, 5, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c5_pass :
    ∀ e ∈ tableRppWLin_18_s1_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1268), (18, 7, 1, 1268), (18, 7, 2, 1268), (18, 7, 3, 1268), (18, 7, 4, 1268),
   (18, 7, 5, 1268), (18, 7, 6, 1063)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c6_pass :
    ∀ e ∈ tableRppWLin_18_s1_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1195), (18, 8, 1, 1195), (18, 8, 2, 1195), (18, 8, 3, 1195), (18, 8, 4, 1195),
   (18, 8, 5, 1195), (18, 8, 6, 1195), (18, 8, 7, 1012)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c7_pass :
    ∀ e ∈ tableRppWLin_18_s1_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1105), (18, 9, 1, 1105), (18, 9, 2, 1105), (18, 9, 3, 1105), (18, 9, 4, 1105),
   (18, 9, 5, 1105), (18, 9, 6, 1105), (18, 9, 7, 1105), (18, 9, 8, 939)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c8_pass :
    ∀ e ∈ tableRppWLin_18_s1_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 1000), (18, 10, 1, 1000), (18, 10, 2, 1000), (18, 10, 3, 1000), (18, 10, 4, 1000),
   (18, 10, 5, 1000), (18, 10, 6, 1000), (18, 10, 7, 1000), (18, 10, 8, 1000), (18, 10, 9, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c9_pass :
    ∀ e ∈ tableRppWLin_18_s1_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 885), (18, 11, 1, 885), (18, 11, 2, 885), (18, 11, 3, 885), (18, 11, 4, 885),
   (18, 11, 5, 885), (18, 11, 6, 885), (18, 11, 7, 885), (18, 11, 8, 885), (18, 11, 9, 885),
   (18, 11, 10, 744)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c10_pass :
    ∀ e ∈ tableRppWLin_18_s1_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 761), (18, 12, 1, 761), (18, 12, 2, 761), (18, 12, 3, 761), (18, 12, 4, 761),
   (18, 12, 5, 761), (18, 12, 6, 761), (18, 12, 7, 761), (18, 12, 8, 761), (18, 12, 9, 761),
   (18, 12, 10, 761), (18, 12, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c11_pass :
    ∀ e ∈ tableRppWLin_18_s1_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 632), (18, 13, 1, 632), (18, 13, 2, 632), (18, 13, 3, 632), (18, 13, 4, 632),
   (18, 13, 5, 632), (18, 13, 6, 632), (18, 13, 7, 632), (18, 13, 8, 632), (18, 13, 9, 632),
   (18, 13, 10, 632), (18, 13, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c12_pass :
    ∀ e ∈ tableRppWLin_18_s1_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c13_pass :
    ∀ e ∈ tableRppWLin_18_s1_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 500), (18, 14, 1, 500), (18, 14, 2, 500), (18, 14, 3, 500), (18, 14, 4, 500),
   (18, 14, 5, 500), (18, 14, 6, 500), (18, 14, 7, 500), (18, 14, 8, 500), (18, 14, 9, 500),
   (18, 14, 10, 500), (18, 14, 11, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c14_pass :
    ∀ e ∈ tableRppWLin_18_s1_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 500), (18, 14, 13, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c15_pass :
    ∀ e ∈ tableRppWLin_18_s1_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 369), (18, 15, 1, 369), (18, 15, 2, 369), (18, 15, 3, 369), (18, 15, 4, 369),
   (18, 15, 5, 369), (18, 15, 6, 369), (18, 15, 7, 369), (18, 15, 8, 369), (18, 15, 9, 369),
   (18, 15, 10, 369), (18, 15, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c16_pass :
    ∀ e ∈ tableRppWLin_18_s1_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 369), (18, 15, 13, 327), (18, 15, 14, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c17_pass :
    ∀ e ∈ tableRppWLin_18_s1_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c18_pass :
    ∀ e ∈ tableRppWLin_18_s1_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 156), (18, 16, 15, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s1_c19_pass :
    ∀ e ∈ tableRppWLin_18_s1_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s1_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((7 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [7/10, 1/1]`, `M = 256`. -/
def tableRppWLin_18_s1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s1_c0, tableRppWLin_18_s1_c1, tableRppWLin_18_s1_c2, tableRppWLin_18_s1_c3, tableRppWLin_18_s1_c4, tableRppWLin_18_s1_c5, tableRppWLin_18_s1_c6, tableRppWLin_18_s1_c7, tableRppWLin_18_s1_c8, tableRppWLin_18_s1_c9, tableRppWLin_18_s1_c10, tableRppWLin_18_s1_c11, tableRppWLin_18_s1_c12, tableRppWLin_18_s1_c13, tableRppWLin_18_s1_c14, tableRppWLin_18_s1_c15, tableRppWLin_18_s1_c16, tableRppWLin_18_s1_c17, tableRppWLin_18_s1_c18, tableRppWLin_18_s1_c19].flatten

theorem tableRppWLin_18_s1_pass :
    ∀ e ∈ tableRppWLin_18_s1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 10) ((1 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_18_s1, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s1_c0_pass e hel
  · exact tableRppWLin_18_s1_c1_pass e hel
  · exact tableRppWLin_18_s1_c2_pass e hel
  · exact tableRppWLin_18_s1_c3_pass e hel
  · exact tableRppWLin_18_s1_c4_pass e hel
  · exact tableRppWLin_18_s1_c5_pass e hel
  · exact tableRppWLin_18_s1_c6_pass e hel
  · exact tableRppWLin_18_s1_c7_pass e hel
  · exact tableRppWLin_18_s1_c8_pass e hel
  · exact tableRppWLin_18_s1_c9_pass e hel
  · exact tableRppWLin_18_s1_c10_pass e hel
  · exact tableRppWLin_18_s1_c11_pass e hel
  · exact tableRppWLin_18_s1_c12_pass e hel
  · exact tableRppWLin_18_s1_c13_pass e hel
  · exact tableRppWLin_18_s1_c14_pass e hel
  · exact tableRppWLin_18_s1_c15_pass e hel
  · exact tableRppWLin_18_s1_c16_pass e hel
  · exact tableRppWLin_18_s1_c17_pass e hel
  · exact tableRppWLin_18_s1_c18_pass e hel
  · exact tableRppWLin_18_s1_c19_pass e hel

def tableRppWLin_18_s2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c0_pass :
    ∀ e ∈ tableRppWLin_18_s2_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1169), (18, 2, 1, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c1_pass :
    ∀ e ∈ tableRppWLin_18_s2_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1280), (18, 3, 1, 1280), (18, 3, 2, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c2_pass :
    ∀ e ∈ tableRppWLin_18_s2_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1334), (18, 4, 1, 1334), (18, 4, 2, 1334), (18, 4, 3, 1024)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c3_pass :
    ∀ e ∈ tableRppWLin_18_s2_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1344), (18, 5, 1, 1344), (18, 5, 2, 1344), (18, 5, 3, 1344), (18, 5, 4, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c4_pass :
    ∀ e ∈ tableRppWLin_18_s2_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1319), (18, 6, 1, 1319), (18, 6, 2, 1319), (18, 6, 3, 1319), (18, 6, 4, 1319),
   (18, 6, 5, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c5_pass :
    ∀ e ∈ tableRppWLin_18_s2_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1268), (18, 7, 1, 1268), (18, 7, 2, 1268), (18, 7, 3, 1268), (18, 7, 4, 1268),
   (18, 7, 5, 1268), (18, 7, 6, 1063)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c6_pass :
    ∀ e ∈ tableRppWLin_18_s2_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1195), (18, 8, 1, 1195), (18, 8, 2, 1195), (18, 8, 3, 1195), (18, 8, 4, 1195),
   (18, 8, 5, 1195), (18, 8, 6, 1195), (18, 8, 7, 1012)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c7_pass :
    ∀ e ∈ tableRppWLin_18_s2_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1105), (18, 9, 1, 1105), (18, 9, 2, 1105), (18, 9, 3, 1105), (18, 9, 4, 1105),
   (18, 9, 5, 1105), (18, 9, 6, 1105), (18, 9, 7, 1105), (18, 9, 8, 939)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c8_pass :
    ∀ e ∈ tableRppWLin_18_s2_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 1000), (18, 10, 1, 1000), (18, 10, 2, 1000), (18, 10, 3, 1000), (18, 10, 4, 1000),
   (18, 10, 5, 1000), (18, 10, 6, 1000), (18, 10, 7, 1000), (18, 10, 8, 1000), (18, 10, 9, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c9_pass :
    ∀ e ∈ tableRppWLin_18_s2_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 885), (18, 11, 1, 885), (18, 11, 2, 885), (18, 11, 3, 885), (18, 11, 4, 885),
   (18, 11, 5, 885), (18, 11, 6, 885), (18, 11, 7, 885), (18, 11, 8, 885), (18, 11, 9, 885),
   (18, 11, 10, 744)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c10_pass :
    ∀ e ∈ tableRppWLin_18_s2_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 761), (18, 12, 1, 761), (18, 12, 2, 761), (18, 12, 3, 761), (18, 12, 4, 761),
   (18, 12, 5, 761), (18, 12, 6, 761), (18, 12, 7, 761), (18, 12, 8, 761), (18, 12, 9, 761),
   (18, 12, 10, 761), (18, 12, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c11_pass :
    ∀ e ∈ tableRppWLin_18_s2_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 632), (18, 13, 1, 632), (18, 13, 2, 632), (18, 13, 3, 632), (18, 13, 4, 632),
   (18, 13, 5, 632), (18, 13, 6, 632), (18, 13, 7, 632), (18, 13, 8, 632), (18, 13, 9, 632),
   (18, 13, 10, 632), (18, 13, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c12_pass :
    ∀ e ∈ tableRppWLin_18_s2_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c13_pass :
    ∀ e ∈ tableRppWLin_18_s2_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 500), (18, 14, 1, 500), (18, 14, 2, 500), (18, 14, 3, 500), (18, 14, 4, 500),
   (18, 14, 5, 500), (18, 14, 6, 500), (18, 14, 7, 500), (18, 14, 8, 500), (18, 14, 9, 500),
   (18, 14, 10, 500), (18, 14, 11, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c14_pass :
    ∀ e ∈ tableRppWLin_18_s2_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 500), (18, 14, 13, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c15_pass :
    ∀ e ∈ tableRppWLin_18_s2_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 369), (18, 15, 1, 369), (18, 15, 2, 369), (18, 15, 3, 369), (18, 15, 4, 369),
   (18, 15, 5, 369), (18, 15, 6, 369), (18, 15, 7, 369), (18, 15, 8, 369), (18, 15, 9, 369),
   (18, 15, 10, 369), (18, 15, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c16_pass :
    ∀ e ∈ tableRppWLin_18_s2_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 369), (18, 15, 13, 327), (18, 15, 14, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c17_pass :
    ∀ e ∈ tableRppWLin_18_s2_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c18_pass :
    ∀ e ∈ tableRppWLin_18_s2_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def tableRppWLin_18_s2_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 156), (18, 16, 15, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s2_c19_pass :
    ∀ e ∈ tableRppWLin_18_s2_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s2_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((9 : ℚ) / 10) by norm_num, show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [9/10, 1/1]`, `M = 256`. -/
def tableRppWLin_18_s2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s2_c0, tableRppWLin_18_s2_c1, tableRppWLin_18_s2_c2, tableRppWLin_18_s2_c3, tableRppWLin_18_s2_c4, tableRppWLin_18_s2_c5, tableRppWLin_18_s2_c6, tableRppWLin_18_s2_c7, tableRppWLin_18_s2_c8, tableRppWLin_18_s2_c9, tableRppWLin_18_s2_c10, tableRppWLin_18_s2_c11, tableRppWLin_18_s2_c12, tableRppWLin_18_s2_c13, tableRppWLin_18_s2_c14, tableRppWLin_18_s2_c15, tableRppWLin_18_s2_c16, tableRppWLin_18_s2_c17, tableRppWLin_18_s2_c18, tableRppWLin_18_s2_c19].flatten

theorem tableRppWLin_18_s2_pass :
    ∀ e ∈ tableRppWLin_18_s2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 10) ((1 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_18_s2, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s2_c0_pass e hel
  · exact tableRppWLin_18_s2_c1_pass e hel
  · exact tableRppWLin_18_s2_c2_pass e hel
  · exact tableRppWLin_18_s2_c3_pass e hel
  · exact tableRppWLin_18_s2_c4_pass e hel
  · exact tableRppWLin_18_s2_c5_pass e hel
  · exact tableRppWLin_18_s2_c6_pass e hel
  · exact tableRppWLin_18_s2_c7_pass e hel
  · exact tableRppWLin_18_s2_c8_pass e hel
  · exact tableRppWLin_18_s2_c9_pass e hel
  · exact tableRppWLin_18_s2_c10_pass e hel
  · exact tableRppWLin_18_s2_c11_pass e hel
  · exact tableRppWLin_18_s2_c12_pass e hel
  · exact tableRppWLin_18_s2_c13_pass e hel
  · exact tableRppWLin_18_s2_c14_pass e hel
  · exact tableRppWLin_18_s2_c15_pass e hel
  · exact tableRppWLin_18_s2_c16_pass e hel
  · exact tableRppWLin_18_s2_c17_pass e hel
  · exact tableRppWLin_18_s2_c18_pass e hel
  · exact tableRppWLin_18_s2_c19_pass e hel

def tableRppWLin_18_s3_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c0_pass :
    ∀ e ∈ tableRppWLin_18_s3_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1169), (18, 2, 1, 776)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c1_pass :
    ∀ e ∈ tableRppWLin_18_s3_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1279), (18, 3, 1, 1279), (18, 3, 2, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c2_pass :
    ∀ e ∈ tableRppWLin_18_s3_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1333), (18, 4, 1, 1333), (18, 4, 2, 1333), (18, 4, 3, 1023)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c3_pass :
    ∀ e ∈ tableRppWLin_18_s3_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1343), (18, 5, 1, 1343), (18, 5, 2, 1343), (18, 5, 3, 1343), (18, 5, 4, 1077)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c4_pass :
    ∀ e ∈ tableRppWLin_18_s3_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c4 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1319), (18, 6, 1, 1319), (18, 6, 2, 1319), (18, 6, 3, 1319), (18, 6, 4, 1319),
   (18, 6, 5, 1087)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c5_pass :
    ∀ e ∈ tableRppWLin_18_s3_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c5 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1267), (18, 7, 1, 1267), (18, 7, 2, 1267), (18, 7, 3, 1267), (18, 7, 4, 1267),
   (18, 7, 5, 1267), (18, 7, 6, 1063)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c6_pass :
    ∀ e ∈ tableRppWLin_18_s3_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c6 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1194), (18, 8, 1, 1194), (18, 8, 2, 1194), (18, 8, 3, 1194), (18, 8, 4, 1194),
   (18, 8, 5, 1194), (18, 8, 6, 1194), (18, 8, 7, 1011)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c7_pass :
    ∀ e ∈ tableRppWLin_18_s3_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c7 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1104), (18, 9, 1, 1104), (18, 9, 2, 1104), (18, 9, 3, 1104), (18, 9, 4, 1104),
   (18, 9, 5, 1104), (18, 9, 6, 1104), (18, 9, 7, 1104), (18, 9, 8, 938)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c8_pass :
    ∀ e ∈ tableRppWLin_18_s3_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c8 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 999), (18, 10, 1, 999), (18, 10, 2, 999), (18, 10, 3, 999), (18, 10, 4, 999),
   (18, 10, 5, 999), (18, 10, 6, 999), (18, 10, 7, 999), (18, 10, 8, 999), (18, 10, 9, 848)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c9_pass :
    ∀ e ∈ tableRppWLin_18_s3_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c9 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 884), (18, 11, 1, 884), (18, 11, 2, 884), (18, 11, 3, 884), (18, 11, 4, 884),
   (18, 11, 5, 884), (18, 11, 6, 884), (18, 11, 7, 884), (18, 11, 8, 884), (18, 11, 9, 884),
   (18, 11, 10, 743)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c10_pass :
    ∀ e ∈ tableRppWLin_18_s3_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c10 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 760), (18, 12, 1, 760), (18, 12, 2, 760), (18, 12, 3, 760), (18, 12, 4, 760),
   (18, 12, 5, 760), (18, 12, 6, 760), (18, 12, 7, 760), (18, 12, 8, 760), (18, 12, 9, 760),
   (18, 12, 10, 760), (18, 12, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c11_pass :
    ∀ e ∈ tableRppWLin_18_s3_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c11 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 631), (18, 13, 1, 631), (18, 13, 2, 631), (18, 13, 3, 631), (18, 13, 4, 631),
   (18, 13, 5, 631), (18, 13, 6, 631), (18, 13, 7, 631), (18, 13, 8, 631), (18, 13, 9, 631),
   (18, 13, 10, 631), (18, 13, 11, 631)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c12_pass :
    ∀ e ∈ tableRppWLin_18_s3_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c12 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 504)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c13_pass :
    ∀ e ∈ tableRppWLin_18_s3_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c13 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 499), (18, 14, 1, 499), (18, 14, 2, 499), (18, 14, 3, 499), (18, 14, 4, 499),
   (18, 14, 5, 499), (18, 14, 6, 499), (18, 14, 7, 499), (18, 14, 8, 499), (18, 14, 9, 499),
   (18, 14, 10, 499), (18, 14, 11, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c14_pass :
    ∀ e ∈ tableRppWLin_18_s3_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c14 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 499), (18, 14, 13, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c15_pass :
    ∀ e ∈ tableRppWLin_18_s3_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c15 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 368), (18, 15, 1, 368), (18, 15, 2, 368), (18, 15, 3, 368), (18, 15, 4, 368),
   (18, 15, 5, 368), (18, 15, 6, 368), (18, 15, 7, 368), (18, 15, 8, 368), (18, 15, 9, 368),
   (18, 15, 10, 368), (18, 15, 11, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c16_pass :
    ∀ e ∈ tableRppWLin_18_s3_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c16 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 368), (18, 15, 13, 326), (18, 15, 14, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c17_pass :
    ∀ e ∈ tableRppWLin_18_s3_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c17 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c18_pass :
    ∀ e ∈ tableRppWLin_18_s3_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c18 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s3_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 154), (18, 16, 15, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s3_c19_pass :
    ∀ e ∈ tableRppWLin_18_s3_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 1 1 23 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s3_c19 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num, show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [1/1, 23/20]`, `M = 256`. -/
def tableRppWLin_18_s3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s3_c0, tableRppWLin_18_s3_c1, tableRppWLin_18_s3_c2, tableRppWLin_18_s3_c3, tableRppWLin_18_s3_c4, tableRppWLin_18_s3_c5, tableRppWLin_18_s3_c6, tableRppWLin_18_s3_c7, tableRppWLin_18_s3_c8, tableRppWLin_18_s3_c9, tableRppWLin_18_s3_c10, tableRppWLin_18_s3_c11, tableRppWLin_18_s3_c12, tableRppWLin_18_s3_c13, tableRppWLin_18_s3_c14, tableRppWLin_18_s3_c15, tableRppWLin_18_s3_c16, tableRppWLin_18_s3_c17, tableRppWLin_18_s3_c18, tableRppWLin_18_s3_c19].flatten

theorem tableRppWLin_18_s3_pass :
    ∀ e ∈ tableRppWLin_18_s3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((1 : ℚ)) ((23 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s3, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s3_c0_pass e hel
  · exact tableRppWLin_18_s3_c1_pass e hel
  · exact tableRppWLin_18_s3_c2_pass e hel
  · exact tableRppWLin_18_s3_c3_pass e hel
  · exact tableRppWLin_18_s3_c4_pass e hel
  · exact tableRppWLin_18_s3_c5_pass e hel
  · exact tableRppWLin_18_s3_c6_pass e hel
  · exact tableRppWLin_18_s3_c7_pass e hel
  · exact tableRppWLin_18_s3_c8_pass e hel
  · exact tableRppWLin_18_s3_c9_pass e hel
  · exact tableRppWLin_18_s3_c10_pass e hel
  · exact tableRppWLin_18_s3_c11_pass e hel
  · exact tableRppWLin_18_s3_c12_pass e hel
  · exact tableRppWLin_18_s3_c13_pass e hel
  · exact tableRppWLin_18_s3_c14_pass e hel
  · exact tableRppWLin_18_s3_c15_pass e hel
  · exact tableRppWLin_18_s3_c16_pass e hel
  · exact tableRppWLin_18_s3_c17_pass e hel
  · exact tableRppWLin_18_s3_c18_pass e hel
  · exact tableRppWLin_18_s3_c19_pass e hel

def tableRppWLin_18_s4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c0_pass :
    ∀ e ∈ tableRppWLin_18_s4_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1168), (18, 2, 1, 798)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c1_pass :
    ∀ e ∈ tableRppWLin_18_s4_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1279), (18, 3, 1, 1279), (18, 3, 2, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c2_pass :
    ∀ e ∈ tableRppWLin_18_s4_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1333), (18, 4, 1, 1333), (18, 4, 2, 1333), (18, 4, 3, 1023)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c3_pass :
    ∀ e ∈ tableRppWLin_18_s4_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1343), (18, 5, 1, 1343), (18, 5, 2, 1343), (18, 5, 3, 1343), (18, 5, 4, 1077)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c4_pass :
    ∀ e ∈ tableRppWLin_18_s4_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1318), (18, 6, 1, 1318), (18, 6, 2, 1318), (18, 6, 3, 1318), (18, 6, 4, 1318),
   (18, 6, 5, 1087)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c5_pass :
    ∀ e ∈ tableRppWLin_18_s4_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1267), (18, 7, 1, 1267), (18, 7, 2, 1267), (18, 7, 3, 1267), (18, 7, 4, 1267),
   (18, 7, 5, 1267), (18, 7, 6, 1062)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c6_pass :
    ∀ e ∈ tableRppWLin_18_s4_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1194), (18, 8, 1, 1194), (18, 8, 2, 1194), (18, 8, 3, 1194), (18, 8, 4, 1194),
   (18, 8, 5, 1194), (18, 8, 6, 1194), (18, 8, 7, 1011)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c7_pass :
    ∀ e ∈ tableRppWLin_18_s4_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1103), (18, 9, 1, 1103), (18, 9, 2, 1103), (18, 9, 3, 1103), (18, 9, 4, 1103),
   (18, 9, 5, 1103), (18, 9, 6, 1103), (18, 9, 7, 1103), (18, 9, 8, 938)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c8_pass :
    ∀ e ∈ tableRppWLin_18_s4_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 999), (18, 10, 1, 999), (18, 10, 2, 999), (18, 10, 3, 999), (18, 10, 4, 999),
   (18, 10, 5, 999), (18, 10, 6, 999), (18, 10, 7, 999), (18, 10, 8, 999), (18, 10, 9, 847)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c9_pass :
    ∀ e ∈ tableRppWLin_18_s4_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 883), (18, 11, 1, 883), (18, 11, 2, 883), (18, 11, 3, 883), (18, 11, 4, 883),
   (18, 11, 5, 883), (18, 11, 6, 883), (18, 11, 7, 883), (18, 11, 8, 883), (18, 11, 9, 883),
   (18, 11, 10, 743)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c10_pass :
    ∀ e ∈ tableRppWLin_18_s4_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 760), (18, 12, 1, 760), (18, 12, 2, 760), (18, 12, 3, 760), (18, 12, 4, 760),
   (18, 12, 5, 760), (18, 12, 6, 760), (18, 12, 7, 760), (18, 12, 8, 760), (18, 12, 9, 760),
   (18, 12, 10, 760), (18, 12, 11, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c11_pass :
    ∀ e ∈ tableRppWLin_18_s4_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 630), (18, 13, 1, 630), (18, 13, 2, 630), (18, 13, 3, 630), (18, 13, 4, 630),
   (18, 13, 5, 630), (18, 13, 6, 630), (18, 13, 7, 630), (18, 13, 8, 630), (18, 13, 9, 630),
   (18, 13, 10, 630), (18, 13, 11, 630)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c12_pass :
    ∀ e ∈ tableRppWLin_18_s4_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 504)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c13_pass :
    ∀ e ∈ tableRppWLin_18_s4_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 498), (18, 14, 1, 498), (18, 14, 2, 498), (18, 14, 3, 498), (18, 14, 4, 498),
   (18, 14, 5, 498), (18, 14, 6, 498), (18, 14, 7, 498), (18, 14, 8, 498), (18, 14, 9, 498),
   (18, 14, 10, 498), (18, 14, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c14_pass :
    ∀ e ∈ tableRppWLin_18_s4_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 498), (18, 14, 13, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c15_pass :
    ∀ e ∈ tableRppWLin_18_s4_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 367), (18, 15, 1, 367), (18, 15, 2, 367), (18, 15, 3, 367), (18, 15, 4, 367),
   (18, 15, 5, 367), (18, 15, 6, 367), (18, 15, 7, 367), (18, 15, 8, 367), (18, 15, 9, 367),
   (18, 15, 10, 367), (18, 15, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c16_pass :
    ∀ e ∈ tableRppWLin_18_s4_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 367), (18, 15, 13, 325), (18, 15, 14, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c17_pass :
    ∀ e ∈ tableRppWLin_18_s4_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c18_pass :
    ∀ e ∈ tableRppWLin_18_s4_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c18 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s4_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 153), (18, 16, 15, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s4_c19_pass :
    ∀ e ∈ tableRppWLin_18_s4_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 20 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s4_c19 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((23 : ℚ) / 20) by norm_num, show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [23/20, 5/4]`, `M = 256`. -/
def tableRppWLin_18_s4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s4_c0, tableRppWLin_18_s4_c1, tableRppWLin_18_s4_c2, tableRppWLin_18_s4_c3, tableRppWLin_18_s4_c4, tableRppWLin_18_s4_c5, tableRppWLin_18_s4_c6, tableRppWLin_18_s4_c7, tableRppWLin_18_s4_c8, tableRppWLin_18_s4_c9, tableRppWLin_18_s4_c10, tableRppWLin_18_s4_c11, tableRppWLin_18_s4_c12, tableRppWLin_18_s4_c13, tableRppWLin_18_s4_c14, tableRppWLin_18_s4_c15, tableRppWLin_18_s4_c16, tableRppWLin_18_s4_c17, tableRppWLin_18_s4_c18, tableRppWLin_18_s4_c19].flatten

theorem tableRppWLin_18_s4_pass :
    ∀ e ∈ tableRppWLin_18_s4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 20) ((5 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_18_s4, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s4_c0_pass e hel
  · exact tableRppWLin_18_s4_c1_pass e hel
  · exact tableRppWLin_18_s4_c2_pass e hel
  · exact tableRppWLin_18_s4_c3_pass e hel
  · exact tableRppWLin_18_s4_c4_pass e hel
  · exact tableRppWLin_18_s4_c5_pass e hel
  · exact tableRppWLin_18_s4_c6_pass e hel
  · exact tableRppWLin_18_s4_c7_pass e hel
  · exact tableRppWLin_18_s4_c8_pass e hel
  · exact tableRppWLin_18_s4_c9_pass e hel
  · exact tableRppWLin_18_s4_c10_pass e hel
  · exact tableRppWLin_18_s4_c11_pass e hel
  · exact tableRppWLin_18_s4_c12_pass e hel
  · exact tableRppWLin_18_s4_c13_pass e hel
  · exact tableRppWLin_18_s4_c14_pass e hel
  · exact tableRppWLin_18_s4_c15_pass e hel
  · exact tableRppWLin_18_s4_c16_pass e hel
  · exact tableRppWLin_18_s4_c17_pass e hel
  · exact tableRppWLin_18_s4_c18_pass e hel
  · exact tableRppWLin_18_s4_c19_pass e hel

def tableRppWLin_18_s5_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c0_pass :
    ∀ e ∈ tableRppWLin_18_s5_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1168), (18, 2, 1, 808)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c1_pass :
    ∀ e ∈ tableRppWLin_18_s5_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1279), (18, 3, 1, 1279), (18, 3, 2, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c2_pass :
    ∀ e ∈ tableRppWLin_18_s5_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1332), (18, 4, 1, 1332), (18, 4, 2, 1332), (18, 4, 3, 1023)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c3_pass :
    ∀ e ∈ tableRppWLin_18_s5_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1342), (18, 5, 1, 1342), (18, 5, 2, 1342), (18, 5, 3, 1342), (18, 5, 4, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c4_pass :
    ∀ e ∈ tableRppWLin_18_s5_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1318), (18, 6, 1, 1318), (18, 6, 2, 1318), (18, 6, 3, 1318), (18, 6, 4, 1318),
   (18, 6, 5, 1086)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c5_pass :
    ∀ e ∈ tableRppWLin_18_s5_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1266), (18, 7, 1, 1266), (18, 7, 2, 1266), (18, 7, 3, 1266), (18, 7, 4, 1266),
   (18, 7, 5, 1266), (18, 7, 6, 1062)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c6_pass :
    ∀ e ∈ tableRppWLin_18_s5_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1193), (18, 8, 1, 1193), (18, 8, 2, 1193), (18, 8, 3, 1193), (18, 8, 4, 1193),
   (18, 8, 5, 1193), (18, 8, 6, 1193), (18, 8, 7, 1010)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c7_pass :
    ∀ e ∈ tableRppWLin_18_s5_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1103), (18, 9, 1, 1103), (18, 9, 2, 1103), (18, 9, 3, 1103), (18, 9, 4, 1103),
   (18, 9, 5, 1103), (18, 9, 6, 1103), (18, 9, 7, 1103), (18, 9, 8, 937)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c8_pass :
    ∀ e ∈ tableRppWLin_18_s5_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 998), (18, 10, 1, 998), (18, 10, 2, 998), (18, 10, 3, 998), (18, 10, 4, 998),
   (18, 10, 5, 998), (18, 10, 6, 998), (18, 10, 7, 998), (18, 10, 8, 998), (18, 10, 9, 847)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c9_pass :
    ∀ e ∈ tableRppWLin_18_s5_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 883), (18, 11, 1, 883), (18, 11, 2, 883), (18, 11, 3, 883), (18, 11, 4, 883),
   (18, 11, 5, 883), (18, 11, 6, 883), (18, 11, 7, 883), (18, 11, 8, 883), (18, 11, 9, 883),
   (18, 11, 10, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c10_pass :
    ∀ e ∈ tableRppWLin_18_s5_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 759), (18, 12, 1, 759), (18, 12, 2, 759), (18, 12, 3, 759), (18, 12, 4, 759),
   (18, 12, 5, 759), (18, 12, 6, 759), (18, 12, 7, 759), (18, 12, 8, 759), (18, 12, 9, 759),
   (18, 12, 10, 759), (18, 12, 11, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c11_pass :
    ∀ e ∈ tableRppWLin_18_s5_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 630), (18, 13, 1, 630), (18, 13, 2, 630), (18, 13, 3, 630), (18, 13, 4, 630),
   (18, 13, 5, 630), (18, 13, 6, 630), (18, 13, 7, 630), (18, 13, 8, 630), (18, 13, 9, 630),
   (18, 13, 10, 630), (18, 13, 11, 630)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c12_pass :
    ∀ e ∈ tableRppWLin_18_s5_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 503)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c13_pass :
    ∀ e ∈ tableRppWLin_18_s5_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 497), (18, 14, 1, 497), (18, 14, 2, 497), (18, 14, 3, 497), (18, 14, 4, 497),
   (18, 14, 5, 497), (18, 14, 6, 497), (18, 14, 7, 497), (18, 14, 8, 497), (18, 14, 9, 497),
   (18, 14, 10, 497), (18, 14, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c14_pass :
    ∀ e ∈ tableRppWLin_18_s5_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 497), (18, 14, 13, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c15_pass :
    ∀ e ∈ tableRppWLin_18_s5_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 366), (18, 15, 1, 366), (18, 15, 2, 366), (18, 15, 3, 366), (18, 15, 4, 366),
   (18, 15, 5, 366), (18, 15, 6, 366), (18, 15, 7, 366), (18, 15, 8, 366), (18, 15, 9, 366),
   (18, 15, 10, 366), (18, 15, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c16_pass :
    ∀ e ∈ tableRppWLin_18_s5_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c16 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 366), (18, 15, 13, 324), (18, 15, 14, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c17_pass :
    ∀ e ∈ tableRppWLin_18_s5_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c17 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c18_pass :
    ∀ e ∈ tableRppWLin_18_s5_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c18 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s5_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 152), (18, 16, 15, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s5_c19_pass :
    ∀ e ∈ tableRppWLin_18_s5_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 5 4 27 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s5_c19 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num, show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [5/4, 27/20]`, `M = 256`. -/
def tableRppWLin_18_s5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s5_c0, tableRppWLin_18_s5_c1, tableRppWLin_18_s5_c2, tableRppWLin_18_s5_c3, tableRppWLin_18_s5_c4, tableRppWLin_18_s5_c5, tableRppWLin_18_s5_c6, tableRppWLin_18_s5_c7, tableRppWLin_18_s5_c8, tableRppWLin_18_s5_c9, tableRppWLin_18_s5_c10, tableRppWLin_18_s5_c11, tableRppWLin_18_s5_c12, tableRppWLin_18_s5_c13, tableRppWLin_18_s5_c14, tableRppWLin_18_s5_c15, tableRppWLin_18_s5_c16, tableRppWLin_18_s5_c17, tableRppWLin_18_s5_c18, tableRppWLin_18_s5_c19].flatten

theorem tableRppWLin_18_s5_pass :
    ∀ e ∈ tableRppWLin_18_s5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((5 : ℚ) / 4) ((27 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s5, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s5_c0_pass e hel
  · exact tableRppWLin_18_s5_c1_pass e hel
  · exact tableRppWLin_18_s5_c2_pass e hel
  · exact tableRppWLin_18_s5_c3_pass e hel
  · exact tableRppWLin_18_s5_c4_pass e hel
  · exact tableRppWLin_18_s5_c5_pass e hel
  · exact tableRppWLin_18_s5_c6_pass e hel
  · exact tableRppWLin_18_s5_c7_pass e hel
  · exact tableRppWLin_18_s5_c8_pass e hel
  · exact tableRppWLin_18_s5_c9_pass e hel
  · exact tableRppWLin_18_s5_c10_pass e hel
  · exact tableRppWLin_18_s5_c11_pass e hel
  · exact tableRppWLin_18_s5_c12_pass e hel
  · exact tableRppWLin_18_s5_c13_pass e hel
  · exact tableRppWLin_18_s5_c14_pass e hel
  · exact tableRppWLin_18_s5_c15_pass e hel
  · exact tableRppWLin_18_s5_c16_pass e hel
  · exact tableRppWLin_18_s5_c17_pass e hel
  · exact tableRppWLin_18_s5_c18_pass e hel
  · exact tableRppWLin_18_s5_c19_pass e hel

def tableRppWLin_18_s6_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c0_pass :
    ∀ e ∈ tableRppWLin_18_s6_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1168), (18, 2, 1, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c1_pass :
    ∀ e ∈ tableRppWLin_18_s6_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1278), (18, 3, 1, 1278), (18, 3, 2, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c2_pass :
    ∀ e ∈ tableRppWLin_18_s6_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1332), (18, 4, 1, 1332), (18, 4, 2, 1332), (18, 4, 3, 1022)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c3_pass :
    ∀ e ∈ tableRppWLin_18_s6_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1342), (18, 5, 1, 1342), (18, 5, 2, 1342), (18, 5, 3, 1342), (18, 5, 4, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c4_pass :
    ∀ e ∈ tableRppWLin_18_s6_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1318), (18, 6, 1, 1318), (18, 6, 2, 1318), (18, 6, 3, 1318), (18, 6, 4, 1318),
   (18, 6, 5, 1086)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c5_pass :
    ∀ e ∈ tableRppWLin_18_s6_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1266), (18, 7, 1, 1266), (18, 7, 2, 1266), (18, 7, 3, 1266), (18, 7, 4, 1266),
   (18, 7, 5, 1266), (18, 7, 6, 1062)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c6_pass :
    ∀ e ∈ tableRppWLin_18_s6_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1193), (18, 8, 1, 1193), (18, 8, 2, 1193), (18, 8, 3, 1193), (18, 8, 4, 1193),
   (18, 8, 5, 1193), (18, 8, 6, 1193), (18, 8, 7, 1010)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c7_pass :
    ∀ e ∈ tableRppWLin_18_s6_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1103), (18, 9, 1, 1103), (18, 9, 2, 1103), (18, 9, 3, 1103), (18, 9, 4, 1103),
   (18, 9, 5, 1103), (18, 9, 6, 1103), (18, 9, 7, 1103), (18, 9, 8, 937)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c8_pass :
    ∀ e ∈ tableRppWLin_18_s6_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 998), (18, 10, 1, 998), (18, 10, 2, 998), (18, 10, 3, 998), (18, 10, 4, 998),
   (18, 10, 5, 998), (18, 10, 6, 998), (18, 10, 7, 998), (18, 10, 8, 998), (18, 10, 9, 847)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c9_pass :
    ∀ e ∈ tableRppWLin_18_s6_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 883), (18, 11, 1, 883), (18, 11, 2, 883), (18, 11, 3, 883), (18, 11, 4, 883),
   (18, 11, 5, 883), (18, 11, 6, 883), (18, 11, 7, 883), (18, 11, 8, 883), (18, 11, 9, 883),
   (18, 11, 10, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c10_pass :
    ∀ e ∈ tableRppWLin_18_s6_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 759), (18, 12, 1, 759), (18, 12, 2, 759), (18, 12, 3, 759), (18, 12, 4, 759),
   (18, 12, 5, 759), (18, 12, 6, 759), (18, 12, 7, 759), (18, 12, 8, 759), (18, 12, 9, 759),
   (18, 12, 10, 759), (18, 12, 11, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c11_pass :
    ∀ e ∈ tableRppWLin_18_s6_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 629), (18, 13, 1, 629), (18, 13, 2, 629), (18, 13, 3, 629), (18, 13, 4, 629),
   (18, 13, 5, 629), (18, 13, 6, 629), (18, 13, 7, 629), (18, 13, 8, 629), (18, 13, 9, 629),
   (18, 13, 10, 629), (18, 13, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c12_pass :
    ∀ e ∈ tableRppWLin_18_s6_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 503)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c13_pass :
    ∀ e ∈ tableRppWLin_18_s6_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 497), (18, 14, 1, 497), (18, 14, 2, 497), (18, 14, 3, 497), (18, 14, 4, 497),
   (18, 14, 5, 497), (18, 14, 6, 497), (18, 14, 7, 497), (18, 14, 8, 497), (18, 14, 9, 497),
   (18, 14, 10, 497), (18, 14, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c14_pass :
    ∀ e ∈ tableRppWLin_18_s6_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 497), (18, 14, 13, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c15_pass :
    ∀ e ∈ tableRppWLin_18_s6_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 365), (18, 15, 1, 365), (18, 15, 2, 365), (18, 15, 3, 365), (18, 15, 4, 365),
   (18, 15, 5, 365), (18, 15, 6, 365), (18, 15, 7, 365), (18, 15, 8, 365), (18, 15, 9, 365),
   (18, 15, 10, 365), (18, 15, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c16_pass :
    ∀ e ∈ tableRppWLin_18_s6_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 365), (18, 15, 13, 324), (18, 15, 14, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c17_pass :
    ∀ e ∈ tableRppWLin_18_s6_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c18_pass :
    ∀ e ∈ tableRppWLin_18_s6_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c18 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s6_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 152), (18, 16, 15, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s6_c19_pass :
    ∀ e ∈ tableRppWLin_18_s6_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 27 20 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s6_c19 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((27 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [27/20, 7/5]`, `M = 256`. -/
def tableRppWLin_18_s6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s6_c0, tableRppWLin_18_s6_c1, tableRppWLin_18_s6_c2, tableRppWLin_18_s6_c3, tableRppWLin_18_s6_c4, tableRppWLin_18_s6_c5, tableRppWLin_18_s6_c6, tableRppWLin_18_s6_c7, tableRppWLin_18_s6_c8, tableRppWLin_18_s6_c9, tableRppWLin_18_s6_c10, tableRppWLin_18_s6_c11, tableRppWLin_18_s6_c12, tableRppWLin_18_s6_c13, tableRppWLin_18_s6_c14, tableRppWLin_18_s6_c15, tableRppWLin_18_s6_c16, tableRppWLin_18_s6_c17, tableRppWLin_18_s6_c18, tableRppWLin_18_s6_c19].flatten

theorem tableRppWLin_18_s6_pass :
    ∀ e ∈ tableRppWLin_18_s6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((27 : ℚ) / 20) ((7 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_18_s6, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s6_c0_pass e hel
  · exact tableRppWLin_18_s6_c1_pass e hel
  · exact tableRppWLin_18_s6_c2_pass e hel
  · exact tableRppWLin_18_s6_c3_pass e hel
  · exact tableRppWLin_18_s6_c4_pass e hel
  · exact tableRppWLin_18_s6_c5_pass e hel
  · exact tableRppWLin_18_s6_c6_pass e hel
  · exact tableRppWLin_18_s6_c7_pass e hel
  · exact tableRppWLin_18_s6_c8_pass e hel
  · exact tableRppWLin_18_s6_c9_pass e hel
  · exact tableRppWLin_18_s6_c10_pass e hel
  · exact tableRppWLin_18_s6_c11_pass e hel
  · exact tableRppWLin_18_s6_c12_pass e hel
  · exact tableRppWLin_18_s6_c13_pass e hel
  · exact tableRppWLin_18_s6_c14_pass e hel
  · exact tableRppWLin_18_s6_c15_pass e hel
  · exact tableRppWLin_18_s6_c16_pass e hel
  · exact tableRppWLin_18_s6_c17_pass e hel
  · exact tableRppWLin_18_s6_c18_pass e hel
  · exact tableRppWLin_18_s6_c19_pass e hel

def tableRppWLin_18_s7_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c0_pass :
    ∀ e ∈ tableRppWLin_18_s7_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1168), (18, 2, 1, 824)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c1_pass :
    ∀ e ∈ tableRppWLin_18_s7_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1278), (18, 3, 1, 1278), (18, 3, 2, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c2_pass :
    ∀ e ∈ tableRppWLin_18_s7_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1332), (18, 4, 1, 1332), (18, 4, 2, 1332), (18, 4, 3, 1022)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c3_pass :
    ∀ e ∈ tableRppWLin_18_s7_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1342), (18, 5, 1, 1342), (18, 5, 2, 1342), (18, 5, 3, 1342), (18, 5, 4, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c4_pass :
    ∀ e ∈ tableRppWLin_18_s7_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1317), (18, 6, 1, 1317), (18, 6, 2, 1317), (18, 6, 3, 1317), (18, 6, 4, 1317),
   (18, 6, 5, 1086)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c5_pass :
    ∀ e ∈ tableRppWLin_18_s7_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1266), (18, 7, 1, 1266), (18, 7, 2, 1266), (18, 7, 3, 1266), (18, 7, 4, 1266),
   (18, 7, 5, 1266), (18, 7, 6, 1061)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c6_pass :
    ∀ e ∈ tableRppWLin_18_s7_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1193), (18, 8, 1, 1193), (18, 8, 2, 1193), (18, 8, 3, 1193), (18, 8, 4, 1193),
   (18, 8, 5, 1193), (18, 8, 6, 1193), (18, 8, 7, 1010)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c7_pass :
    ∀ e ∈ tableRppWLin_18_s7_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1102), (18, 9, 1, 1102), (18, 9, 2, 1102), (18, 9, 3, 1102), (18, 9, 4, 1102),
   (18, 9, 5, 1102), (18, 9, 6, 1102), (18, 9, 7, 1102), (18, 9, 8, 937)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c8_pass :
    ∀ e ∈ tableRppWLin_18_s7_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 998), (18, 10, 1, 998), (18, 10, 2, 998), (18, 10, 3, 998), (18, 10, 4, 998),
   (18, 10, 5, 998), (18, 10, 6, 998), (18, 10, 7, 998), (18, 10, 8, 998), (18, 10, 9, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c9_pass :
    ∀ e ∈ tableRppWLin_18_s7_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 882), (18, 11, 1, 882), (18, 11, 2, 882), (18, 11, 3, 882), (18, 11, 4, 882),
   (18, 11, 5, 882), (18, 11, 6, 882), (18, 11, 7, 882), (18, 11, 8, 882), (18, 11, 9, 882),
   (18, 11, 10, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c10_pass :
    ∀ e ∈ tableRppWLin_18_s7_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 759), (18, 12, 1, 759), (18, 12, 2, 759), (18, 12, 3, 759), (18, 12, 4, 759),
   (18, 12, 5, 759), (18, 12, 6, 759), (18, 12, 7, 759), (18, 12, 8, 759), (18, 12, 9, 759),
   (18, 12, 10, 759), (18, 12, 11, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c11_pass :
    ∀ e ∈ tableRppWLin_18_s7_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 629), (18, 13, 1, 629), (18, 13, 2, 629), (18, 13, 3, 629), (18, 13, 4, 629),
   (18, 13, 5, 629), (18, 13, 6, 629), (18, 13, 7, 629), (18, 13, 8, 629), (18, 13, 9, 629),
   (18, 13, 10, 629), (18, 13, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c12_pass :
    ∀ e ∈ tableRppWLin_18_s7_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 503)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c13_pass :
    ∀ e ∈ tableRppWLin_18_s7_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 497), (18, 14, 1, 497), (18, 14, 2, 497), (18, 14, 3, 497), (18, 14, 4, 497),
   (18, 14, 5, 497), (18, 14, 6, 497), (18, 14, 7, 497), (18, 14, 8, 497), (18, 14, 9, 497),
   (18, 14, 10, 497), (18, 14, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c14_pass :
    ∀ e ∈ tableRppWLin_18_s7_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 497), (18, 14, 13, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c15_pass :
    ∀ e ∈ tableRppWLin_18_s7_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 365), (18, 15, 1, 365), (18, 15, 2, 365), (18, 15, 3, 365), (18, 15, 4, 365),
   (18, 15, 5, 365), (18, 15, 6, 365), (18, 15, 7, 365), (18, 15, 8, 365), (18, 15, 9, 365),
   (18, 15, 10, 365), (18, 15, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c16_pass :
    ∀ e ∈ tableRppWLin_18_s7_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 365), (18, 15, 13, 323), (18, 15, 14, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c17_pass :
    ∀ e ∈ tableRppWLin_18_s7_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c18_pass :
    ∀ e ∈ tableRppWLin_18_s7_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s7_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 152), (18, 16, 15, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s7_c19_pass :
    ∀ e ∈ tableRppWLin_18_s7_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 5 29 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s7_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((7 : ℚ) / 5) by norm_num, show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [7/5, 29/20]`, `M = 256`. -/
def tableRppWLin_18_s7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s7_c0, tableRppWLin_18_s7_c1, tableRppWLin_18_s7_c2, tableRppWLin_18_s7_c3, tableRppWLin_18_s7_c4, tableRppWLin_18_s7_c5, tableRppWLin_18_s7_c6, tableRppWLin_18_s7_c7, tableRppWLin_18_s7_c8, tableRppWLin_18_s7_c9, tableRppWLin_18_s7_c10, tableRppWLin_18_s7_c11, tableRppWLin_18_s7_c12, tableRppWLin_18_s7_c13, tableRppWLin_18_s7_c14, tableRppWLin_18_s7_c15, tableRppWLin_18_s7_c16, tableRppWLin_18_s7_c17, tableRppWLin_18_s7_c18, tableRppWLin_18_s7_c19].flatten

theorem tableRppWLin_18_s7_pass :
    ∀ e ∈ tableRppWLin_18_s7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 5) ((29 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s7, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s7_c0_pass e hel
  · exact tableRppWLin_18_s7_c1_pass e hel
  · exact tableRppWLin_18_s7_c2_pass e hel
  · exact tableRppWLin_18_s7_c3_pass e hel
  · exact tableRppWLin_18_s7_c4_pass e hel
  · exact tableRppWLin_18_s7_c5_pass e hel
  · exact tableRppWLin_18_s7_c6_pass e hel
  · exact tableRppWLin_18_s7_c7_pass e hel
  · exact tableRppWLin_18_s7_c8_pass e hel
  · exact tableRppWLin_18_s7_c9_pass e hel
  · exact tableRppWLin_18_s7_c10_pass e hel
  · exact tableRppWLin_18_s7_c11_pass e hel
  · exact tableRppWLin_18_s7_c12_pass e hel
  · exact tableRppWLin_18_s7_c13_pass e hel
  · exact tableRppWLin_18_s7_c14_pass e hel
  · exact tableRppWLin_18_s7_c15_pass e hel
  · exact tableRppWLin_18_s7_c16_pass e hel
  · exact tableRppWLin_18_s7_c17_pass e hel
  · exact tableRppWLin_18_s7_c18_pass e hel
  · exact tableRppWLin_18_s7_c19_pass e hel

def tableRppWLin_18_s8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c0_pass :
    ∀ e ∈ tableRppWLin_18_s8_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1168), (18, 2, 1, 828)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c1_pass :
    ∀ e ∈ tableRppWLin_18_s8_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1278), (18, 3, 1, 1278), (18, 3, 2, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c2_pass :
    ∀ e ∈ tableRppWLin_18_s8_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1332), (18, 4, 1, 1332), (18, 4, 2, 1332), (18, 4, 3, 1022)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c3_pass :
    ∀ e ∈ tableRppWLin_18_s8_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1342), (18, 5, 1, 1342), (18, 5, 2, 1342), (18, 5, 3, 1342), (18, 5, 4, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c4_pass :
    ∀ e ∈ tableRppWLin_18_s8_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1317), (18, 6, 1, 1317), (18, 6, 2, 1317), (18, 6, 3, 1317), (18, 6, 4, 1317),
   (18, 6, 5, 1086)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c5_pass :
    ∀ e ∈ tableRppWLin_18_s8_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1266), (18, 7, 1, 1266), (18, 7, 2, 1266), (18, 7, 3, 1266), (18, 7, 4, 1266),
   (18, 7, 5, 1266), (18, 7, 6, 1061)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c6_pass :
    ∀ e ∈ tableRppWLin_18_s8_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1193), (18, 8, 1, 1193), (18, 8, 2, 1193), (18, 8, 3, 1193), (18, 8, 4, 1193),
   (18, 8, 5, 1193), (18, 8, 6, 1193), (18, 8, 7, 1010)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c7_pass :
    ∀ e ∈ tableRppWLin_18_s8_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1102), (18, 9, 1, 1102), (18, 9, 2, 1102), (18, 9, 3, 1102), (18, 9, 4, 1102),
   (18, 9, 5, 1102), (18, 9, 6, 1102), (18, 9, 7, 1102), (18, 9, 8, 937)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c8_pass :
    ∀ e ∈ tableRppWLin_18_s8_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 998), (18, 10, 1, 998), (18, 10, 2, 998), (18, 10, 3, 998), (18, 10, 4, 998),
   (18, 10, 5, 998), (18, 10, 6, 998), (18, 10, 7, 998), (18, 10, 8, 998), (18, 10, 9, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c9_pass :
    ∀ e ∈ tableRppWLin_18_s8_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 882), (18, 11, 1, 882), (18, 11, 2, 882), (18, 11, 3, 882), (18, 11, 4, 882),
   (18, 11, 5, 882), (18, 11, 6, 882), (18, 11, 7, 882), (18, 11, 8, 882), (18, 11, 9, 882),
   (18, 11, 10, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c10_pass :
    ∀ e ∈ tableRppWLin_18_s8_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 758), (18, 12, 1, 758), (18, 12, 2, 758), (18, 12, 3, 758), (18, 12, 4, 758),
   (18, 12, 5, 758), (18, 12, 6, 758), (18, 12, 7, 758), (18, 12, 8, 758), (18, 12, 9, 758),
   (18, 12, 10, 758), (18, 12, 11, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c11_pass :
    ∀ e ∈ tableRppWLin_18_s8_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 629), (18, 13, 1, 629), (18, 13, 2, 629), (18, 13, 3, 629), (18, 13, 4, 629),
   (18, 13, 5, 629), (18, 13, 6, 629), (18, 13, 7, 629), (18, 13, 8, 629), (18, 13, 9, 629),
   (18, 13, 10, 629), (18, 13, 11, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c12_pass :
    ∀ e ∈ tableRppWLin_18_s8_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c13_pass :
    ∀ e ∈ tableRppWLin_18_s8_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 496), (18, 14, 1, 496), (18, 14, 2, 496), (18, 14, 3, 496), (18, 14, 4, 496),
   (18, 14, 5, 496), (18, 14, 6, 496), (18, 14, 7, 496), (18, 14, 8, 496), (18, 14, 9, 496),
   (18, 14, 10, 496), (18, 14, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c14_pass :
    ∀ e ∈ tableRppWLin_18_s8_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 496), (18, 14, 13, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c15_pass :
    ∀ e ∈ tableRppWLin_18_s8_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 365), (18, 15, 1, 365), (18, 15, 2, 365), (18, 15, 3, 365), (18, 15, 4, 365),
   (18, 15, 5, 365), (18, 15, 6, 365), (18, 15, 7, 365), (18, 15, 8, 365), (18, 15, 9, 365),
   (18, 15, 10, 365), (18, 15, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c16_pass :
    ∀ e ∈ tableRppWLin_18_s8_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 365), (18, 15, 13, 323), (18, 15, 14, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c17_pass :
    ∀ e ∈ tableRppWLin_18_s8_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c18_pass :
    ∀ e ∈ tableRppWLin_18_s8_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c18 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s8_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 151), (18, 16, 15, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s8_c19_pass :
    ∀ e ∈ tableRppWLin_18_s8_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 20 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s8_c19 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((29 : ℚ) / 20) by norm_num, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [29/20, 3/2]`, `M = 256`. -/
def tableRppWLin_18_s8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s8_c0, tableRppWLin_18_s8_c1, tableRppWLin_18_s8_c2, tableRppWLin_18_s8_c3, tableRppWLin_18_s8_c4, tableRppWLin_18_s8_c5, tableRppWLin_18_s8_c6, tableRppWLin_18_s8_c7, tableRppWLin_18_s8_c8, tableRppWLin_18_s8_c9, tableRppWLin_18_s8_c10, tableRppWLin_18_s8_c11, tableRppWLin_18_s8_c12, tableRppWLin_18_s8_c13, tableRppWLin_18_s8_c14, tableRppWLin_18_s8_c15, tableRppWLin_18_s8_c16, tableRppWLin_18_s8_c17, tableRppWLin_18_s8_c18, tableRppWLin_18_s8_c19].flatten

theorem tableRppWLin_18_s8_pass :
    ∀ e ∈ tableRppWLin_18_s8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 20) ((3 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_18_s8, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s8_c0_pass e hel
  · exact tableRppWLin_18_s8_c1_pass e hel
  · exact tableRppWLin_18_s8_c2_pass e hel
  · exact tableRppWLin_18_s8_c3_pass e hel
  · exact tableRppWLin_18_s8_c4_pass e hel
  · exact tableRppWLin_18_s8_c5_pass e hel
  · exact tableRppWLin_18_s8_c6_pass e hel
  · exact tableRppWLin_18_s8_c7_pass e hel
  · exact tableRppWLin_18_s8_c8_pass e hel
  · exact tableRppWLin_18_s8_c9_pass e hel
  · exact tableRppWLin_18_s8_c10_pass e hel
  · exact tableRppWLin_18_s8_c11_pass e hel
  · exact tableRppWLin_18_s8_c12_pass e hel
  · exact tableRppWLin_18_s8_c13_pass e hel
  · exact tableRppWLin_18_s8_c14_pass e hel
  · exact tableRppWLin_18_s8_c15_pass e hel
  · exact tableRppWLin_18_s8_c16_pass e hel
  · exact tableRppWLin_18_s8_c17_pass e hel
  · exact tableRppWLin_18_s8_c18_pass e hel
  · exact tableRppWLin_18_s8_c19_pass e hel

def tableRppWLin_18_s9_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c0_pass :
    ∀ e ∈ tableRppWLin_18_s9_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1172), (18, 2, 1, 832)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c1_pass :
    ∀ e ∈ tableRppWLin_18_s9_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1278), (18, 3, 1, 1278), (18, 3, 2, 916)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c2_pass :
    ∀ e ∈ tableRppWLin_18_s9_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1331), (18, 4, 1, 1331), (18, 4, 2, 1331), (18, 4, 3, 1022)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c3_pass :
    ∀ e ∈ tableRppWLin_18_s9_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1341), (18, 5, 1, 1341), (18, 5, 2, 1341), (18, 5, 3, 1341), (18, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c4_pass :
    ∀ e ∈ tableRppWLin_18_s9_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1317), (18, 6, 1, 1317), (18, 6, 2, 1317), (18, 6, 3, 1317), (18, 6, 4, 1317),
   (18, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c5_pass :
    ∀ e ∈ tableRppWLin_18_s9_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1266), (18, 7, 1, 1266), (18, 7, 2, 1266), (18, 7, 3, 1266), (18, 7, 4, 1266),
   (18, 7, 5, 1266), (18, 7, 6, 1061)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c6_pass :
    ∀ e ∈ tableRppWLin_18_s9_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1192), (18, 8, 1, 1192), (18, 8, 2, 1192), (18, 8, 3, 1192), (18, 8, 4, 1192),
   (18, 8, 5, 1192), (18, 8, 6, 1192), (18, 8, 7, 1010)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c7_pass :
    ∀ e ∈ tableRppWLin_18_s9_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1102), (18, 9, 1, 1102), (18, 9, 2, 1102), (18, 9, 3, 1102), (18, 9, 4, 1102),
   (18, 9, 5, 1102), (18, 9, 6, 1102), (18, 9, 7, 1102), (18, 9, 8, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c8_pass :
    ∀ e ∈ tableRppWLin_18_s9_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 997), (18, 10, 1, 997), (18, 10, 2, 997), (18, 10, 3, 997), (18, 10, 4, 997),
   (18, 10, 5, 997), (18, 10, 6, 997), (18, 10, 7, 997), (18, 10, 8, 997), (18, 10, 9, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c9_pass :
    ∀ e ∈ tableRppWLin_18_s9_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 882), (18, 11, 1, 882), (18, 11, 2, 882), (18, 11, 3, 882), (18, 11, 4, 882),
   (18, 11, 5, 882), (18, 11, 6, 882), (18, 11, 7, 882), (18, 11, 8, 882), (18, 11, 9, 882),
   (18, 11, 10, 741)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c10_pass :
    ∀ e ∈ tableRppWLin_18_s9_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 758), (18, 12, 1, 758), (18, 12, 2, 758), (18, 12, 3, 758), (18, 12, 4, 758),
   (18, 12, 5, 758), (18, 12, 6, 758), (18, 12, 7, 758), (18, 12, 8, 758), (18, 12, 9, 758),
   (18, 12, 10, 758), (18, 12, 11, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c11_pass :
    ∀ e ∈ tableRppWLin_18_s9_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 628), (18, 13, 1, 628), (18, 13, 2, 628), (18, 13, 3, 628), (18, 13, 4, 628),
   (18, 13, 5, 628), (18, 13, 6, 628), (18, 13, 7, 628), (18, 13, 8, 628), (18, 13, 9, 628),
   (18, 13, 10, 628), (18, 13, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c12_pass :
    ∀ e ∈ tableRppWLin_18_s9_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c13_pass :
    ∀ e ∈ tableRppWLin_18_s9_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 496), (18, 14, 1, 496), (18, 14, 2, 496), (18, 14, 3, 496), (18, 14, 4, 496),
   (18, 14, 5, 496), (18, 14, 6, 496), (18, 14, 7, 496), (18, 14, 8, 496), (18, 14, 9, 496),
   (18, 14, 10, 496), (18, 14, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c14_pass :
    ∀ e ∈ tableRppWLin_18_s9_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 496), (18, 14, 13, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c15_pass :
    ∀ e ∈ tableRppWLin_18_s9_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c15 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 364), (18, 15, 1, 364), (18, 15, 2, 364), (18, 15, 3, 364), (18, 15, 4, 364),
   (18, 15, 5, 364), (18, 15, 6, 364), (18, 15, 7, 364), (18, 15, 8, 364), (18, 15, 9, 364),
   (18, 15, 10, 364), (18, 15, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c16_pass :
    ∀ e ∈ tableRppWLin_18_s9_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c16 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 364), (18, 15, 13, 322), (18, 15, 14, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c17_pass :
    ∀ e ∈ tableRppWLin_18_s9_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c17 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c18_pass :
    ∀ e ∈ tableRppWLin_18_s9_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c18 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s9_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 151), (18, 16, 15, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s9_c19_pass :
    ∀ e ∈ tableRppWLin_18_s9_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 3 2 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s9_c19 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num, show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [3/2, 31/20]`, `M = 256`. -/
def tableRppWLin_18_s9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s9_c0, tableRppWLin_18_s9_c1, tableRppWLin_18_s9_c2, tableRppWLin_18_s9_c3, tableRppWLin_18_s9_c4, tableRppWLin_18_s9_c5, tableRppWLin_18_s9_c6, tableRppWLin_18_s9_c7, tableRppWLin_18_s9_c8, tableRppWLin_18_s9_c9, tableRppWLin_18_s9_c10, tableRppWLin_18_s9_c11, tableRppWLin_18_s9_c12, tableRppWLin_18_s9_c13, tableRppWLin_18_s9_c14, tableRppWLin_18_s9_c15, tableRppWLin_18_s9_c16, tableRppWLin_18_s9_c17, tableRppWLin_18_s9_c18, tableRppWLin_18_s9_c19].flatten

theorem tableRppWLin_18_s9_pass :
    ∀ e ∈ tableRppWLin_18_s9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((3 : ℚ) / 2) ((31 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s9, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s9_c0_pass e hel
  · exact tableRppWLin_18_s9_c1_pass e hel
  · exact tableRppWLin_18_s9_c2_pass e hel
  · exact tableRppWLin_18_s9_c3_pass e hel
  · exact tableRppWLin_18_s9_c4_pass e hel
  · exact tableRppWLin_18_s9_c5_pass e hel
  · exact tableRppWLin_18_s9_c6_pass e hel
  · exact tableRppWLin_18_s9_c7_pass e hel
  · exact tableRppWLin_18_s9_c8_pass e hel
  · exact tableRppWLin_18_s9_c9_pass e hel
  · exact tableRppWLin_18_s9_c10_pass e hel
  · exact tableRppWLin_18_s9_c11_pass e hel
  · exact tableRppWLin_18_s9_c12_pass e hel
  · exact tableRppWLin_18_s9_c13_pass e hel
  · exact tableRppWLin_18_s9_c14_pass e hel
  · exact tableRppWLin_18_s9_c15_pass e hel
  · exact tableRppWLin_18_s9_c16_pass e hel
  · exact tableRppWLin_18_s9_c17_pass e hel
  · exact tableRppWLin_18_s9_c18_pass e hel
  · exact tableRppWLin_18_s9_c19_pass e hel

def tableRppWLin_18_s10_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c0_pass :
    ∀ e ∈ tableRppWLin_18_s10_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1176), (18, 2, 1, 836)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c1_pass :
    ∀ e ∈ tableRppWLin_18_s10_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1278), (18, 3, 1, 1278), (18, 3, 2, 920)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c2_pass :
    ∀ e ∈ tableRppWLin_18_s10_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1331), (18, 4, 1, 1331), (18, 4, 2, 1331), (18, 4, 3, 1022)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c3_pass :
    ∀ e ∈ tableRppWLin_18_s10_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1341), (18, 5, 1, 1341), (18, 5, 2, 1341), (18, 5, 3, 1341), (18, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c4_pass :
    ∀ e ∈ tableRppWLin_18_s10_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1317), (18, 6, 1, 1317), (18, 6, 2, 1317), (18, 6, 3, 1317), (18, 6, 4, 1317),
   (18, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c5_pass :
    ∀ e ∈ tableRppWLin_18_s10_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1265), (18, 7, 1, 1265), (18, 7, 2, 1265), (18, 7, 3, 1265), (18, 7, 4, 1265),
   (18, 7, 5, 1265), (18, 7, 6, 1061)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c6_pass :
    ∀ e ∈ tableRppWLin_18_s10_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1192), (18, 8, 1, 1192), (18, 8, 2, 1192), (18, 8, 3, 1192), (18, 8, 4, 1192),
   (18, 8, 5, 1192), (18, 8, 6, 1192), (18, 8, 7, 1009)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c7_pass :
    ∀ e ∈ tableRppWLin_18_s10_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1102), (18, 9, 1, 1102), (18, 9, 2, 1102), (18, 9, 3, 1102), (18, 9, 4, 1102),
   (18, 9, 5, 1102), (18, 9, 6, 1102), (18, 9, 7, 1102), (18, 9, 8, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c8_pass :
    ∀ e ∈ tableRppWLin_18_s10_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 997), (18, 10, 1, 997), (18, 10, 2, 997), (18, 10, 3, 997), (18, 10, 4, 997),
   (18, 10, 5, 997), (18, 10, 6, 997), (18, 10, 7, 997), (18, 10, 8, 997), (18, 10, 9, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c9_pass :
    ∀ e ∈ tableRppWLin_18_s10_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 881), (18, 11, 1, 881), (18, 11, 2, 881), (18, 11, 3, 881), (18, 11, 4, 881),
   (18, 11, 5, 881), (18, 11, 6, 881), (18, 11, 7, 881), (18, 11, 8, 881), (18, 11, 9, 881),
   (18, 11, 10, 741)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c10_pass :
    ∀ e ∈ tableRppWLin_18_s10_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 758), (18, 12, 1, 758), (18, 12, 2, 758), (18, 12, 3, 758), (18, 12, 4, 758),
   (18, 12, 5, 758), (18, 12, 6, 758), (18, 12, 7, 758), (18, 12, 8, 758), (18, 12, 9, 758),
   (18, 12, 10, 758), (18, 12, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c11_pass :
    ∀ e ∈ tableRppWLin_18_s10_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 628), (18, 13, 1, 628), (18, 13, 2, 628), (18, 13, 3, 628), (18, 13, 4, 628),
   (18, 13, 5, 628), (18, 13, 6, 628), (18, 13, 7, 628), (18, 13, 8, 628), (18, 13, 9, 628),
   (18, 13, 10, 628), (18, 13, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c12_pass :
    ∀ e ∈ tableRppWLin_18_s10_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c13_pass :
    ∀ e ∈ tableRppWLin_18_s10_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 496), (18, 14, 1, 496), (18, 14, 2, 496), (18, 14, 3, 496), (18, 14, 4, 496),
   (18, 14, 5, 496), (18, 14, 6, 496), (18, 14, 7, 496), (18, 14, 8, 496), (18, 14, 9, 496),
   (18, 14, 10, 496), (18, 14, 11, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c14_pass :
    ∀ e ∈ tableRppWLin_18_s10_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 496), (18, 14, 13, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c15_pass :
    ∀ e ∈ tableRppWLin_18_s10_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 364), (18, 15, 1, 364), (18, 15, 2, 364), (18, 15, 3, 364), (18, 15, 4, 364),
   (18, 15, 5, 364), (18, 15, 6, 364), (18, 15, 7, 364), (18, 15, 8, 364), (18, 15, 9, 364),
   (18, 15, 10, 364), (18, 15, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c16_pass :
    ∀ e ∈ tableRppWLin_18_s10_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 364), (18, 15, 13, 322), (18, 15, 14, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c17_pass :
    ∀ e ∈ tableRppWLin_18_s10_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c17 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c18_pass :
    ∀ e ∈ tableRppWLin_18_s10_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c18 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s10_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 150), (18, 16, 15, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s10_c19_pass :
    ∀ e ∈ tableRppWLin_18_s10_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 31 20 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s10_c19 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((31 : ℚ) / 20) by norm_num, show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [31/20, 8/5]`, `M = 256`. -/
def tableRppWLin_18_s10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s10_c0, tableRppWLin_18_s10_c1, tableRppWLin_18_s10_c2, tableRppWLin_18_s10_c3, tableRppWLin_18_s10_c4, tableRppWLin_18_s10_c5, tableRppWLin_18_s10_c6, tableRppWLin_18_s10_c7, tableRppWLin_18_s10_c8, tableRppWLin_18_s10_c9, tableRppWLin_18_s10_c10, tableRppWLin_18_s10_c11, tableRppWLin_18_s10_c12, tableRppWLin_18_s10_c13, tableRppWLin_18_s10_c14, tableRppWLin_18_s10_c15, tableRppWLin_18_s10_c16, tableRppWLin_18_s10_c17, tableRppWLin_18_s10_c18, tableRppWLin_18_s10_c19].flatten

theorem tableRppWLin_18_s10_pass :
    ∀ e ∈ tableRppWLin_18_s10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((31 : ℚ) / 20) ((8 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_18_s10, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s10_c0_pass e hel
  · exact tableRppWLin_18_s10_c1_pass e hel
  · exact tableRppWLin_18_s10_c2_pass e hel
  · exact tableRppWLin_18_s10_c3_pass e hel
  · exact tableRppWLin_18_s10_c4_pass e hel
  · exact tableRppWLin_18_s10_c5_pass e hel
  · exact tableRppWLin_18_s10_c6_pass e hel
  · exact tableRppWLin_18_s10_c7_pass e hel
  · exact tableRppWLin_18_s10_c8_pass e hel
  · exact tableRppWLin_18_s10_c9_pass e hel
  · exact tableRppWLin_18_s10_c10_pass e hel
  · exact tableRppWLin_18_s10_c11_pass e hel
  · exact tableRppWLin_18_s10_c12_pass e hel
  · exact tableRppWLin_18_s10_c13_pass e hel
  · exact tableRppWLin_18_s10_c14_pass e hel
  · exact tableRppWLin_18_s10_c15_pass e hel
  · exact tableRppWLin_18_s10_c16_pass e hel
  · exact tableRppWLin_18_s10_c17_pass e hel
  · exact tableRppWLin_18_s10_c18_pass e hel
  · exact tableRppWLin_18_s10_c19_pass e hel

def tableRppWLin_18_s11_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c0_pass :
    ∀ e ∈ tableRppWLin_18_s11_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1181), (18, 2, 1, 838)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c1_pass :
    ∀ e ∈ tableRppWLin_18_s11_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1277), (18, 3, 1, 1277), (18, 3, 2, 925)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c2_pass :
    ∀ e ∈ tableRppWLin_18_s11_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1331), (18, 4, 1, 1331), (18, 4, 2, 1331), (18, 4, 3, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c3_pass :
    ∀ e ∈ tableRppWLin_18_s11_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1341), (18, 5, 1, 1341), (18, 5, 2, 1341), (18, 5, 3, 1341), (18, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c4_pass :
    ∀ e ∈ tableRppWLin_18_s11_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1317), (18, 6, 1, 1317), (18, 6, 2, 1317), (18, 6, 3, 1317), (18, 6, 4, 1317),
   (18, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c5_pass :
    ∀ e ∈ tableRppWLin_18_s11_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1265), (18, 7, 1, 1265), (18, 7, 2, 1265), (18, 7, 3, 1265), (18, 7, 4, 1265),
   (18, 7, 5, 1265), (18, 7, 6, 1061)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c6_pass :
    ∀ e ∈ tableRppWLin_18_s11_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1192), (18, 8, 1, 1192), (18, 8, 2, 1192), (18, 8, 3, 1192), (18, 8, 4, 1192),
   (18, 8, 5, 1192), (18, 8, 6, 1192), (18, 8, 7, 1009)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c7_pass :
    ∀ e ∈ tableRppWLin_18_s11_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1101), (18, 9, 1, 1101), (18, 9, 2, 1101), (18, 9, 3, 1101), (18, 9, 4, 1101),
   (18, 9, 5, 1101), (18, 9, 6, 1101), (18, 9, 7, 1101), (18, 9, 8, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c8_pass :
    ∀ e ∈ tableRppWLin_18_s11_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 997), (18, 10, 1, 997), (18, 10, 2, 997), (18, 10, 3, 997), (18, 10, 4, 997),
   (18, 10, 5, 997), (18, 10, 6, 997), (18, 10, 7, 997), (18, 10, 8, 997), (18, 10, 9, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c9_pass :
    ∀ e ∈ tableRppWLin_18_s11_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 881), (18, 11, 1, 881), (18, 11, 2, 881), (18, 11, 3, 881), (18, 11, 4, 881),
   (18, 11, 5, 881), (18, 11, 6, 881), (18, 11, 7, 881), (18, 11, 8, 881), (18, 11, 9, 881),
   (18, 11, 10, 741)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c10_pass :
    ∀ e ∈ tableRppWLin_18_s11_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 757), (18, 12, 1, 757), (18, 12, 2, 757), (18, 12, 3, 757), (18, 12, 4, 757),
   (18, 12, 5, 757), (18, 12, 6, 757), (18, 12, 7, 757), (18, 12, 8, 757), (18, 12, 9, 757),
   (18, 12, 10, 757), (18, 12, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c11_pass :
    ∀ e ∈ tableRppWLin_18_s11_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 628), (18, 13, 1, 628), (18, 13, 2, 628), (18, 13, 3, 628), (18, 13, 4, 628),
   (18, 13, 5, 628), (18, 13, 6, 628), (18, 13, 7, 628), (18, 13, 8, 628), (18, 13, 9, 628),
   (18, 13, 10, 628), (18, 13, 11, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c12_pass :
    ∀ e ∈ tableRppWLin_18_s11_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c13_pass :
    ∀ e ∈ tableRppWLin_18_s11_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 495), (18, 14, 1, 495), (18, 14, 2, 495), (18, 14, 3, 495), (18, 14, 4, 495),
   (18, 14, 5, 495), (18, 14, 6, 495), (18, 14, 7, 495), (18, 14, 8, 495), (18, 14, 9, 495),
   (18, 14, 10, 495), (18, 14, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c14_pass :
    ∀ e ∈ tableRppWLin_18_s11_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 495), (18, 14, 13, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c15_pass :
    ∀ e ∈ tableRppWLin_18_s11_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c15 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 363), (18, 15, 1, 363), (18, 15, 2, 363), (18, 15, 3, 363), (18, 15, 4, 363),
   (18, 15, 5, 363), (18, 15, 6, 363), (18, 15, 7, 363), (18, 15, 8, 363), (18, 15, 9, 363),
   (18, 15, 10, 363), (18, 15, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c16_pass :
    ∀ e ∈ tableRppWLin_18_s11_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c16 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 363), (18, 15, 13, 322), (18, 15, 14, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c17_pass :
    ∀ e ∈ tableRppWLin_18_s11_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c17 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c18_pass :
    ∀ e ∈ tableRppWLin_18_s11_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c18 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s11_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 150), (18, 16, 15, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s11_c19_pass :
    ∀ e ∈ tableRppWLin_18_s11_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 8 5 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s11_c19 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((8 : ℚ) / 5) by norm_num, show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [8/5, 33/20]`, `M = 256`. -/
def tableRppWLin_18_s11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s11_c0, tableRppWLin_18_s11_c1, tableRppWLin_18_s11_c2, tableRppWLin_18_s11_c3, tableRppWLin_18_s11_c4, tableRppWLin_18_s11_c5, tableRppWLin_18_s11_c6, tableRppWLin_18_s11_c7, tableRppWLin_18_s11_c8, tableRppWLin_18_s11_c9, tableRppWLin_18_s11_c10, tableRppWLin_18_s11_c11, tableRppWLin_18_s11_c12, tableRppWLin_18_s11_c13, tableRppWLin_18_s11_c14, tableRppWLin_18_s11_c15, tableRppWLin_18_s11_c16, tableRppWLin_18_s11_c17, tableRppWLin_18_s11_c18, tableRppWLin_18_s11_c19].flatten

theorem tableRppWLin_18_s11_pass :
    ∀ e ∈ tableRppWLin_18_s11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((8 : ℚ) / 5) ((33 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s11, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s11_c0_pass e hel
  · exact tableRppWLin_18_s11_c1_pass e hel
  · exact tableRppWLin_18_s11_c2_pass e hel
  · exact tableRppWLin_18_s11_c3_pass e hel
  · exact tableRppWLin_18_s11_c4_pass e hel
  · exact tableRppWLin_18_s11_c5_pass e hel
  · exact tableRppWLin_18_s11_c6_pass e hel
  · exact tableRppWLin_18_s11_c7_pass e hel
  · exact tableRppWLin_18_s11_c8_pass e hel
  · exact tableRppWLin_18_s11_c9_pass e hel
  · exact tableRppWLin_18_s11_c10_pass e hel
  · exact tableRppWLin_18_s11_c11_pass e hel
  · exact tableRppWLin_18_s11_c12_pass e hel
  · exact tableRppWLin_18_s11_c13_pass e hel
  · exact tableRppWLin_18_s11_c14_pass e hel
  · exact tableRppWLin_18_s11_c15_pass e hel
  · exact tableRppWLin_18_s11_c16_pass e hel
  · exact tableRppWLin_18_s11_c17_pass e hel
  · exact tableRppWLin_18_s11_c18_pass e hel
  · exact tableRppWLin_18_s11_c19_pass e hel

def tableRppWLin_18_s12_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c0_pass :
    ∀ e ∈ tableRppWLin_18_s12_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1185), (18, 2, 1, 841)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c1_pass :
    ∀ e ∈ tableRppWLin_18_s12_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1277), (18, 3, 1, 1277), (18, 3, 2, 929)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c2_pass :
    ∀ e ∈ tableRppWLin_18_s12_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1331), (18, 4, 1, 1331), (18, 4, 2, 1331), (18, 4, 3, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c3_pass :
    ∀ e ∈ tableRppWLin_18_s12_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1341), (18, 5, 1, 1341), (18, 5, 2, 1341), (18, 5, 3, 1341), (18, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c4_pass :
    ∀ e ∈ tableRppWLin_18_s12_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1316), (18, 6, 1, 1316), (18, 6, 2, 1316), (18, 6, 3, 1316), (18, 6, 4, 1316),
   (18, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c5_pass :
    ∀ e ∈ tableRppWLin_18_s12_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1265), (18, 7, 1, 1265), (18, 7, 2, 1265), (18, 7, 3, 1265), (18, 7, 4, 1265),
   (18, 7, 5, 1265), (18, 7, 6, 1060)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c6_pass :
    ∀ e ∈ tableRppWLin_18_s12_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1192), (18, 8, 1, 1192), (18, 8, 2, 1192), (18, 8, 3, 1192), (18, 8, 4, 1192),
   (18, 8, 5, 1192), (18, 8, 6, 1192), (18, 8, 7, 1009)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c7_pass :
    ∀ e ∈ tableRppWLin_18_s12_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1101), (18, 9, 1, 1101), (18, 9, 2, 1101), (18, 9, 3, 1101), (18, 9, 4, 1101),
   (18, 9, 5, 1101), (18, 9, 6, 1101), (18, 9, 7, 1101), (18, 9, 8, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c8_pass :
    ∀ e ∈ tableRppWLin_18_s12_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 996), (18, 10, 1, 996), (18, 10, 2, 996), (18, 10, 3, 996), (18, 10, 4, 996),
   (18, 10, 5, 996), (18, 10, 6, 996), (18, 10, 7, 996), (18, 10, 8, 996), (18, 10, 9, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c9_pass :
    ∀ e ∈ tableRppWLin_18_s12_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 881), (18, 11, 1, 881), (18, 11, 2, 881), (18, 11, 3, 881), (18, 11, 4, 881),
   (18, 11, 5, 881), (18, 11, 6, 881), (18, 11, 7, 881), (18, 11, 8, 881), (18, 11, 9, 881),
   (18, 11, 10, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c10_pass :
    ∀ e ∈ tableRppWLin_18_s12_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 757), (18, 12, 1, 757), (18, 12, 2, 757), (18, 12, 3, 757), (18, 12, 4, 757),
   (18, 12, 5, 757), (18, 12, 6, 757), (18, 12, 7, 757), (18, 12, 8, 757), (18, 12, 9, 757),
   (18, 12, 10, 757), (18, 12, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c11_pass :
    ∀ e ∈ tableRppWLin_18_s12_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 627), (18, 13, 1, 627), (18, 13, 2, 627), (18, 13, 3, 627), (18, 13, 4, 627),
   (18, 13, 5, 627), (18, 13, 6, 627), (18, 13, 7, 627), (18, 13, 8, 627), (18, 13, 9, 627),
   (18, 13, 10, 627), (18, 13, 11, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c12_pass :
    ∀ e ∈ tableRppWLin_18_s12_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c13_pass :
    ∀ e ∈ tableRppWLin_18_s12_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 495), (18, 14, 1, 495), (18, 14, 2, 495), (18, 14, 3, 495), (18, 14, 4, 495),
   (18, 14, 5, 495), (18, 14, 6, 495), (18, 14, 7, 495), (18, 14, 8, 495), (18, 14, 9, 495),
   (18, 14, 10, 495), (18, 14, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c14_pass :
    ∀ e ∈ tableRppWLin_18_s12_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 495), (18, 14, 13, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c15_pass :
    ∀ e ∈ tableRppWLin_18_s12_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 363), (18, 15, 1, 363), (18, 15, 2, 363), (18, 15, 3, 363), (18, 15, 4, 363),
   (18, 15, 5, 363), (18, 15, 6, 363), (18, 15, 7, 363), (18, 15, 8, 363), (18, 15, 9, 363),
   (18, 15, 10, 363), (18, 15, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c16_pass :
    ∀ e ∈ tableRppWLin_18_s12_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 363), (18, 15, 13, 321), (18, 15, 14, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c17_pass :
    ∀ e ∈ tableRppWLin_18_s12_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c17 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c18_pass :
    ∀ e ∈ tableRppWLin_18_s12_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c18 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s12_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 149), (18, 16, 15, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s12_c19_pass :
    ∀ e ∈ tableRppWLin_18_s12_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s12_c19 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [33/20, 17/10]`, `M = 256`. -/
def tableRppWLin_18_s12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s12_c0, tableRppWLin_18_s12_c1, tableRppWLin_18_s12_c2, tableRppWLin_18_s12_c3, tableRppWLin_18_s12_c4, tableRppWLin_18_s12_c5, tableRppWLin_18_s12_c6, tableRppWLin_18_s12_c7, tableRppWLin_18_s12_c8, tableRppWLin_18_s12_c9, tableRppWLin_18_s12_c10, tableRppWLin_18_s12_c11, tableRppWLin_18_s12_c12, tableRppWLin_18_s12_c13, tableRppWLin_18_s12_c14, tableRppWLin_18_s12_c15, tableRppWLin_18_s12_c16, tableRppWLin_18_s12_c17, tableRppWLin_18_s12_c18, tableRppWLin_18_s12_c19].flatten

theorem tableRppWLin_18_s12_pass :
    ∀ e ∈ tableRppWLin_18_s12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((17 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_18_s12, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s12_c0_pass e hel
  · exact tableRppWLin_18_s12_c1_pass e hel
  · exact tableRppWLin_18_s12_c2_pass e hel
  · exact tableRppWLin_18_s12_c3_pass e hel
  · exact tableRppWLin_18_s12_c4_pass e hel
  · exact tableRppWLin_18_s12_c5_pass e hel
  · exact tableRppWLin_18_s12_c6_pass e hel
  · exact tableRppWLin_18_s12_c7_pass e hel
  · exact tableRppWLin_18_s12_c8_pass e hel
  · exact tableRppWLin_18_s12_c9_pass e hel
  · exact tableRppWLin_18_s12_c10_pass e hel
  · exact tableRppWLin_18_s12_c11_pass e hel
  · exact tableRppWLin_18_s12_c12_pass e hel
  · exact tableRppWLin_18_s12_c13_pass e hel
  · exact tableRppWLin_18_s12_c14_pass e hel
  · exact tableRppWLin_18_s12_c15_pass e hel
  · exact tableRppWLin_18_s12_c16_pass e hel
  · exact tableRppWLin_18_s12_c17_pass e hel
  · exact tableRppWLin_18_s12_c18_pass e hel
  · exact tableRppWLin_18_s12_c19_pass e hel

def tableRppWLin_18_s13_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c0_pass :
    ∀ e ∈ tableRppWLin_18_s13_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1185), (18, 2, 1, 841)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c1_pass :
    ∀ e ∈ tableRppWLin_18_s13_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1277), (18, 3, 1, 1277), (18, 3, 2, 929)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c2_pass :
    ∀ e ∈ tableRppWLin_18_s13_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1331), (18, 4, 1, 1331), (18, 4, 2, 1331), (18, 4, 3, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c3_pass :
    ∀ e ∈ tableRppWLin_18_s13_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1341), (18, 5, 1, 1341), (18, 5, 2, 1341), (18, 5, 3, 1341), (18, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c4_pass :
    ∀ e ∈ tableRppWLin_18_s13_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1316), (18, 6, 1, 1316), (18, 6, 2, 1316), (18, 6, 3, 1316), (18, 6, 4, 1316),
   (18, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c5_pass :
    ∀ e ∈ tableRppWLin_18_s13_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1265), (18, 7, 1, 1265), (18, 7, 2, 1265), (18, 7, 3, 1265), (18, 7, 4, 1265),
   (18, 7, 5, 1265), (18, 7, 6, 1060)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c6_pass :
    ∀ e ∈ tableRppWLin_18_s13_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1191), (18, 8, 1, 1191), (18, 8, 2, 1191), (18, 8, 3, 1191), (18, 8, 4, 1191),
   (18, 8, 5, 1191), (18, 8, 6, 1191), (18, 8, 7, 1009)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c7_pass :
    ∀ e ∈ tableRppWLin_18_s13_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1101), (18, 9, 1, 1101), (18, 9, 2, 1101), (18, 9, 3, 1101), (18, 9, 4, 1101),
   (18, 9, 5, 1101), (18, 9, 6, 1101), (18, 9, 7, 1101), (18, 9, 8, 935)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c8_pass :
    ∀ e ∈ tableRppWLin_18_s13_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 996), (18, 10, 1, 996), (18, 10, 2, 996), (18, 10, 3, 996), (18, 10, 4, 996),
   (18, 10, 5, 996), (18, 10, 6, 996), (18, 10, 7, 996), (18, 10, 8, 996), (18, 10, 9, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c9_pass :
    ∀ e ∈ tableRppWLin_18_s13_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 881), (18, 11, 1, 881), (18, 11, 2, 881), (18, 11, 3, 881), (18, 11, 4, 881),
   (18, 11, 5, 881), (18, 11, 6, 881), (18, 11, 7, 881), (18, 11, 8, 881), (18, 11, 9, 881),
   (18, 11, 10, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c10_pass :
    ∀ e ∈ tableRppWLin_18_s13_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 757), (18, 12, 1, 757), (18, 12, 2, 757), (18, 12, 3, 757), (18, 12, 4, 757),
   (18, 12, 5, 757), (18, 12, 6, 757), (18, 12, 7, 757), (18, 12, 8, 757), (18, 12, 9, 757),
   (18, 12, 10, 757), (18, 12, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c11_pass :
    ∀ e ∈ tableRppWLin_18_s13_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 627), (18, 13, 1, 627), (18, 13, 2, 627), (18, 13, 3, 627), (18, 13, 4, 627),
   (18, 13, 5, 627), (18, 13, 6, 627), (18, 13, 7, 627), (18, 13, 8, 627), (18, 13, 9, 627),
   (18, 13, 10, 627), (18, 13, 11, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c12_pass :
    ∀ e ∈ tableRppWLin_18_s13_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c13_pass :
    ∀ e ∈ tableRppWLin_18_s13_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 494), (18, 14, 1, 494), (18, 14, 2, 494), (18, 14, 3, 494), (18, 14, 4, 494),
   (18, 14, 5, 494), (18, 14, 6, 494), (18, 14, 7, 494), (18, 14, 8, 494), (18, 14, 9, 494),
   (18, 14, 10, 494), (18, 14, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c14_pass :
    ∀ e ∈ tableRppWLin_18_s13_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 494), (18, 14, 13, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c15_pass :
    ∀ e ∈ tableRppWLin_18_s13_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 363), (18, 15, 1, 363), (18, 15, 2, 363), (18, 15, 3, 363), (18, 15, 4, 363),
   (18, 15, 5, 363), (18, 15, 6, 363), (18, 15, 7, 363), (18, 15, 8, 363), (18, 15, 9, 363),
   (18, 15, 10, 363), (18, 15, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c16_pass :
    ∀ e ∈ tableRppWLin_18_s13_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 363), (18, 15, 13, 321), (18, 15, 14, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c17_pass :
    ∀ e ∈ tableRppWLin_18_s13_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c17 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c18_pass :
    ∀ e ∈ tableRppWLin_18_s13_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c18 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s13_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 149), (18, 16, 15, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s13_c19_pass :
    ∀ e ∈ tableRppWLin_18_s13_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 33 20 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s13_c19 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((33 : ℚ) / 20) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [33/20, 7/4]`, `M = 256`. -/
def tableRppWLin_18_s13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s13_c0, tableRppWLin_18_s13_c1, tableRppWLin_18_s13_c2, tableRppWLin_18_s13_c3, tableRppWLin_18_s13_c4, tableRppWLin_18_s13_c5, tableRppWLin_18_s13_c6, tableRppWLin_18_s13_c7, tableRppWLin_18_s13_c8, tableRppWLin_18_s13_c9, tableRppWLin_18_s13_c10, tableRppWLin_18_s13_c11, tableRppWLin_18_s13_c12, tableRppWLin_18_s13_c13, tableRppWLin_18_s13_c14, tableRppWLin_18_s13_c15, tableRppWLin_18_s13_c16, tableRppWLin_18_s13_c17, tableRppWLin_18_s13_c18, tableRppWLin_18_s13_c19].flatten

theorem tableRppWLin_18_s13_pass :
    ∀ e ∈ tableRppWLin_18_s13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((33 : ℚ) / 20) ((7 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_18_s13, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s13_c0_pass e hel
  · exact tableRppWLin_18_s13_c1_pass e hel
  · exact tableRppWLin_18_s13_c2_pass e hel
  · exact tableRppWLin_18_s13_c3_pass e hel
  · exact tableRppWLin_18_s13_c4_pass e hel
  · exact tableRppWLin_18_s13_c5_pass e hel
  · exact tableRppWLin_18_s13_c6_pass e hel
  · exact tableRppWLin_18_s13_c7_pass e hel
  · exact tableRppWLin_18_s13_c8_pass e hel
  · exact tableRppWLin_18_s13_c9_pass e hel
  · exact tableRppWLin_18_s13_c10_pass e hel
  · exact tableRppWLin_18_s13_c11_pass e hel
  · exact tableRppWLin_18_s13_c12_pass e hel
  · exact tableRppWLin_18_s13_c13_pass e hel
  · exact tableRppWLin_18_s13_c14_pass e hel
  · exact tableRppWLin_18_s13_c15_pass e hel
  · exact tableRppWLin_18_s13_c16_pass e hel
  · exact tableRppWLin_18_s13_c17_pass e hel
  · exact tableRppWLin_18_s13_c18_pass e hel
  · exact tableRppWLin_18_s13_c19_pass e hel

def tableRppWLin_18_s14_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c0_pass :
    ∀ e ∈ tableRppWLin_18_s14_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1191), (18, 2, 1, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c1_pass :
    ∀ e ∈ tableRppWLin_18_s14_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1277), (18, 3, 1, 1277), (18, 3, 2, 935)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c2_pass :
    ∀ e ∈ tableRppWLin_18_s14_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1331), (18, 4, 1, 1331), (18, 4, 2, 1331), (18, 4, 3, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c3_pass :
    ∀ e ∈ tableRppWLin_18_s14_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1341), (18, 5, 1, 1341), (18, 5, 2, 1341), (18, 5, 3, 1341), (18, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c4_pass :
    ∀ e ∈ tableRppWLin_18_s14_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1316), (18, 6, 1, 1316), (18, 6, 2, 1316), (18, 6, 3, 1316), (18, 6, 4, 1316),
   (18, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c5_pass :
    ∀ e ∈ tableRppWLin_18_s14_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1265), (18, 7, 1, 1265), (18, 7, 2, 1265), (18, 7, 3, 1265), (18, 7, 4, 1265),
   (18, 7, 5, 1265), (18, 7, 6, 1060)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c6_pass :
    ∀ e ∈ tableRppWLin_18_s14_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1191), (18, 8, 1, 1191), (18, 8, 2, 1191), (18, 8, 3, 1191), (18, 8, 4, 1191),
   (18, 8, 5, 1191), (18, 8, 6, 1191), (18, 8, 7, 1009)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c7_pass :
    ∀ e ∈ tableRppWLin_18_s14_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1101), (18, 9, 1, 1101), (18, 9, 2, 1101), (18, 9, 3, 1101), (18, 9, 4, 1101),
   (18, 9, 5, 1101), (18, 9, 6, 1101), (18, 9, 7, 1101), (18, 9, 8, 935)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c8_pass :
    ∀ e ∈ tableRppWLin_18_s14_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 996), (18, 10, 1, 996), (18, 10, 2, 996), (18, 10, 3, 996), (18, 10, 4, 996),
   (18, 10, 5, 996), (18, 10, 6, 996), (18, 10, 7, 996), (18, 10, 8, 996), (18, 10, 9, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c9_pass :
    ∀ e ∈ tableRppWLin_18_s14_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 881), (18, 11, 1, 881), (18, 11, 2, 881), (18, 11, 3, 881), (18, 11, 4, 881),
   (18, 11, 5, 881), (18, 11, 6, 881), (18, 11, 7, 881), (18, 11, 8, 881), (18, 11, 9, 881),
   (18, 11, 10, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c10_pass :
    ∀ e ∈ tableRppWLin_18_s14_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 757), (18, 12, 1, 757), (18, 12, 2, 757), (18, 12, 3, 757), (18, 12, 4, 757),
   (18, 12, 5, 757), (18, 12, 6, 757), (18, 12, 7, 757), (18, 12, 8, 757), (18, 12, 9, 757),
   (18, 12, 10, 757), (18, 12, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c11_pass :
    ∀ e ∈ tableRppWLin_18_s14_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 627), (18, 13, 1, 627), (18, 13, 2, 627), (18, 13, 3, 627), (18, 13, 4, 627),
   (18, 13, 5, 627), (18, 13, 6, 627), (18, 13, 7, 627), (18, 13, 8, 627), (18, 13, 9, 627),
   (18, 13, 10, 627), (18, 13, 11, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c12_pass :
    ∀ e ∈ tableRppWLin_18_s14_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c13_pass :
    ∀ e ∈ tableRppWLin_18_s14_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 494), (18, 14, 1, 494), (18, 14, 2, 494), (18, 14, 3, 494), (18, 14, 4, 494),
   (18, 14, 5, 494), (18, 14, 6, 494), (18, 14, 7, 494), (18, 14, 8, 494), (18, 14, 9, 494),
   (18, 14, 10, 494), (18, 14, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c14_pass :
    ∀ e ∈ tableRppWLin_18_s14_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 494), (18, 14, 13, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c15_pass :
    ∀ e ∈ tableRppWLin_18_s14_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 363), (18, 15, 1, 363), (18, 15, 2, 363), (18, 15, 3, 363), (18, 15, 4, 363),
   (18, 15, 5, 363), (18, 15, 6, 363), (18, 15, 7, 363), (18, 15, 8, 363), (18, 15, 9, 363),
   (18, 15, 10, 363), (18, 15, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c16_pass :
    ∀ e ∈ tableRppWLin_18_s14_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 363), (18, 15, 13, 321), (18, 15, 14, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c17_pass :
    ∀ e ∈ tableRppWLin_18_s14_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c17 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c18_pass :
    ∀ e ∈ tableRppWLin_18_s14_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c18 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s14_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 149), (18, 16, 15, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s14_c19_pass :
    ∀ e ∈ tableRppWLin_18_s14_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 17 10 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s14_c19 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((17 : ℚ) / 10) by norm_num, show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [17/10, 7/4]`, `M = 256`. -/
def tableRppWLin_18_s14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s14_c0, tableRppWLin_18_s14_c1, tableRppWLin_18_s14_c2, tableRppWLin_18_s14_c3, tableRppWLin_18_s14_c4, tableRppWLin_18_s14_c5, tableRppWLin_18_s14_c6, tableRppWLin_18_s14_c7, tableRppWLin_18_s14_c8, tableRppWLin_18_s14_c9, tableRppWLin_18_s14_c10, tableRppWLin_18_s14_c11, tableRppWLin_18_s14_c12, tableRppWLin_18_s14_c13, tableRppWLin_18_s14_c14, tableRppWLin_18_s14_c15, tableRppWLin_18_s14_c16, tableRppWLin_18_s14_c17, tableRppWLin_18_s14_c18, tableRppWLin_18_s14_c19].flatten

theorem tableRppWLin_18_s14_pass :
    ∀ e ∈ tableRppWLin_18_s14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((17 : ℚ) / 10) ((7 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_18_s14, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s14_c0_pass e hel
  · exact tableRppWLin_18_s14_c1_pass e hel
  · exact tableRppWLin_18_s14_c2_pass e hel
  · exact tableRppWLin_18_s14_c3_pass e hel
  · exact tableRppWLin_18_s14_c4_pass e hel
  · exact tableRppWLin_18_s14_c5_pass e hel
  · exact tableRppWLin_18_s14_c6_pass e hel
  · exact tableRppWLin_18_s14_c7_pass e hel
  · exact tableRppWLin_18_s14_c8_pass e hel
  · exact tableRppWLin_18_s14_c9_pass e hel
  · exact tableRppWLin_18_s14_c10_pass e hel
  · exact tableRppWLin_18_s14_c11_pass e hel
  · exact tableRppWLin_18_s14_c12_pass e hel
  · exact tableRppWLin_18_s14_c13_pass e hel
  · exact tableRppWLin_18_s14_c14_pass e hel
  · exact tableRppWLin_18_s14_c15_pass e hel
  · exact tableRppWLin_18_s14_c16_pass e hel
  · exact tableRppWLin_18_s14_c17_pass e hel
  · exact tableRppWLin_18_s14_c18_pass e hel
  · exact tableRppWLin_18_s14_c19_pass e hel

def tableRppWLin_18_s15_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c0_pass :
    ∀ e ∈ tableRppWLin_18_s15_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1195), (18, 2, 1, 848)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c1_pass :
    ∀ e ∈ tableRppWLin_18_s15_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1277), (18, 3, 1, 1277), (18, 3, 2, 939)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c2_pass :
    ∀ e ∈ tableRppWLin_18_s15_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1330), (18, 4, 1, 1330), (18, 4, 2, 1330), (18, 4, 3, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c3_pass :
    ∀ e ∈ tableRppWLin_18_s15_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1340), (18, 5, 1, 1340), (18, 5, 2, 1340), (18, 5, 3, 1340), (18, 5, 4, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c4_pass :
    ∀ e ∈ tableRppWLin_18_s15_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1316), (18, 6, 1, 1316), (18, 6, 2, 1316), (18, 6, 3, 1316), (18, 6, 4, 1316),
   (18, 6, 5, 1084)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c5_pass :
    ∀ e ∈ tableRppWLin_18_s15_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1264), (18, 7, 1, 1264), (18, 7, 2, 1264), (18, 7, 3, 1264), (18, 7, 4, 1264),
   (18, 7, 5, 1264), (18, 7, 6, 1060)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c6_pass :
    ∀ e ∈ tableRppWLin_18_s15_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1191), (18, 8, 1, 1191), (18, 8, 2, 1191), (18, 8, 3, 1191), (18, 8, 4, 1191),
   (18, 8, 5, 1191), (18, 8, 6, 1191), (18, 8, 7, 1008)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c7_pass :
    ∀ e ∈ tableRppWLin_18_s15_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1100), (18, 9, 1, 1100), (18, 9, 2, 1100), (18, 9, 3, 1100), (18, 9, 4, 1100),
   (18, 9, 5, 1100), (18, 9, 6, 1100), (18, 9, 7, 1100), (18, 9, 8, 935)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c8_pass :
    ∀ e ∈ tableRppWLin_18_s15_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 996), (18, 10, 1, 996), (18, 10, 2, 996), (18, 10, 3, 996), (18, 10, 4, 996),
   (18, 10, 5, 996), (18, 10, 6, 996), (18, 10, 7, 996), (18, 10, 8, 996), (18, 10, 9, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c9_pass :
    ∀ e ∈ tableRppWLin_18_s15_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 880), (18, 11, 1, 880), (18, 11, 2, 880), (18, 11, 3, 880), (18, 11, 4, 880),
   (18, 11, 5, 880), (18, 11, 6, 880), (18, 11, 7, 880), (18, 11, 8, 880), (18, 11, 9, 880),
   (18, 11, 10, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c10_pass :
    ∀ e ∈ tableRppWLin_18_s15_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 756), (18, 12, 1, 756), (18, 12, 2, 756), (18, 12, 3, 756), (18, 12, 4, 756),
   (18, 12, 5, 756), (18, 12, 6, 756), (18, 12, 7, 756), (18, 12, 8, 756), (18, 12, 9, 756),
   (18, 12, 10, 756), (18, 12, 11, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c11_pass :
    ∀ e ∈ tableRppWLin_18_s15_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 626), (18, 13, 1, 626), (18, 13, 2, 626), (18, 13, 3, 626), (18, 13, 4, 626),
   (18, 13, 5, 626), (18, 13, 6, 626), (18, 13, 7, 626), (18, 13, 8, 626), (18, 13, 9, 626),
   (18, 13, 10, 626), (18, 13, 11, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c12_pass :
    ∀ e ∈ tableRppWLin_18_s15_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c13_pass :
    ∀ e ∈ tableRppWLin_18_s15_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 494), (18, 14, 1, 494), (18, 14, 2, 494), (18, 14, 3, 494), (18, 14, 4, 494),
   (18, 14, 5, 494), (18, 14, 6, 494), (18, 14, 7, 494), (18, 14, 8, 494), (18, 14, 9, 494),
   (18, 14, 10, 494), (18, 14, 11, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c14_pass :
    ∀ e ∈ tableRppWLin_18_s15_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 494), (18, 14, 13, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c15_pass :
    ∀ e ∈ tableRppWLin_18_s15_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 362), (18, 15, 1, 362), (18, 15, 2, 362), (18, 15, 3, 362), (18, 15, 4, 362),
   (18, 15, 5, 362), (18, 15, 6, 362), (18, 15, 7, 362), (18, 15, 8, 362), (18, 15, 9, 362),
   (18, 15, 10, 362), (18, 15, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c16_pass :
    ∀ e ∈ tableRppWLin_18_s15_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 362), (18, 15, 13, 320), (18, 15, 14, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c17_pass :
    ∀ e ∈ tableRppWLin_18_s15_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c18_pass :
    ∀ e ∈ tableRppWLin_18_s15_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s15_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 148), (18, 16, 15, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s15_c19_pass :
    ∀ e ∈ tableRppWLin_18_s15_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 7 4 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s15_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num, show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [7/4, 37/20]`, `M = 256`. -/
def tableRppWLin_18_s15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s15_c0, tableRppWLin_18_s15_c1, tableRppWLin_18_s15_c2, tableRppWLin_18_s15_c3, tableRppWLin_18_s15_c4, tableRppWLin_18_s15_c5, tableRppWLin_18_s15_c6, tableRppWLin_18_s15_c7, tableRppWLin_18_s15_c8, tableRppWLin_18_s15_c9, tableRppWLin_18_s15_c10, tableRppWLin_18_s15_c11, tableRppWLin_18_s15_c12, tableRppWLin_18_s15_c13, tableRppWLin_18_s15_c14, tableRppWLin_18_s15_c15, tableRppWLin_18_s15_c16, tableRppWLin_18_s15_c17, tableRppWLin_18_s15_c18, tableRppWLin_18_s15_c19].flatten

theorem tableRppWLin_18_s15_pass :
    ∀ e ∈ tableRppWLin_18_s15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((7 : ℚ) / 4) ((37 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s15, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s15_c0_pass e hel
  · exact tableRppWLin_18_s15_c1_pass e hel
  · exact tableRppWLin_18_s15_c2_pass e hel
  · exact tableRppWLin_18_s15_c3_pass e hel
  · exact tableRppWLin_18_s15_c4_pass e hel
  · exact tableRppWLin_18_s15_c5_pass e hel
  · exact tableRppWLin_18_s15_c6_pass e hel
  · exact tableRppWLin_18_s15_c7_pass e hel
  · exact tableRppWLin_18_s15_c8_pass e hel
  · exact tableRppWLin_18_s15_c9_pass e hel
  · exact tableRppWLin_18_s15_c10_pass e hel
  · exact tableRppWLin_18_s15_c11_pass e hel
  · exact tableRppWLin_18_s15_c12_pass e hel
  · exact tableRppWLin_18_s15_c13_pass e hel
  · exact tableRppWLin_18_s15_c14_pass e hel
  · exact tableRppWLin_18_s15_c15_pass e hel
  · exact tableRppWLin_18_s15_c16_pass e hel
  · exact tableRppWLin_18_s15_c17_pass e hel
  · exact tableRppWLin_18_s15_c18_pass e hel
  · exact tableRppWLin_18_s15_c19_pass e hel

def tableRppWLin_18_s16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c0_pass :
    ∀ e ∈ tableRppWLin_18_s16_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1203), (18, 2, 1, 853)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c1_pass :
    ∀ e ∈ tableRppWLin_18_s16_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1276), (18, 3, 1, 1276), (18, 3, 2, 947)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c2_pass :
    ∀ e ∈ tableRppWLin_18_s16_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1330), (18, 4, 1, 1330), (18, 4, 2, 1330), (18, 4, 3, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c3_pass :
    ∀ e ∈ tableRppWLin_18_s16_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1340), (18, 5, 1, 1340), (18, 5, 2, 1340), (18, 5, 3, 1340), (18, 5, 4, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c4_pass :
    ∀ e ∈ tableRppWLin_18_s16_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1315), (18, 6, 1, 1315), (18, 6, 2, 1315), (18, 6, 3, 1315), (18, 6, 4, 1315),
   (18, 6, 5, 1084)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c5_pass :
    ∀ e ∈ tableRppWLin_18_s16_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1264), (18, 7, 1, 1264), (18, 7, 2, 1264), (18, 7, 3, 1264), (18, 7, 4, 1264),
   (18, 7, 5, 1264), (18, 7, 6, 1059)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c6_pass :
    ∀ e ∈ tableRppWLin_18_s16_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1190), (18, 8, 1, 1190), (18, 8, 2, 1190), (18, 8, 3, 1190), (18, 8, 4, 1190),
   (18, 8, 5, 1190), (18, 8, 6, 1190), (18, 8, 7, 1008)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c7_pass :
    ∀ e ∈ tableRppWLin_18_s16_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1100), (18, 9, 1, 1100), (18, 9, 2, 1100), (18, 9, 3, 1100), (18, 9, 4, 1100),
   (18, 9, 5, 1100), (18, 9, 6, 1100), (18, 9, 7, 1100), (18, 9, 8, 934)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c8_pass :
    ∀ e ∈ tableRppWLin_18_s16_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 995), (18, 10, 1, 995), (18, 10, 2, 995), (18, 10, 3, 995), (18, 10, 4, 995),
   (18, 10, 5, 995), (18, 10, 6, 995), (18, 10, 7, 995), (18, 10, 8, 995), (18, 10, 9, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c9_pass :
    ∀ e ∈ tableRppWLin_18_s16_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 879), (18, 11, 1, 879), (18, 11, 2, 879), (18, 11, 3, 879), (18, 11, 4, 879),
   (18, 11, 5, 879), (18, 11, 6, 879), (18, 11, 7, 879), (18, 11, 8, 879), (18, 11, 9, 879),
   (18, 11, 10, 739)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c10_pass :
    ∀ e ∈ tableRppWLin_18_s16_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 756), (18, 12, 1, 756), (18, 12, 2, 756), (18, 12, 3, 756), (18, 12, 4, 756),
   (18, 12, 5, 756), (18, 12, 6, 756), (18, 12, 7, 756), (18, 12, 8, 756), (18, 12, 9, 756),
   (18, 12, 10, 756), (18, 12, 11, 623)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c11_pass :
    ∀ e ∈ tableRppWLin_18_s16_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 626), (18, 13, 1, 626), (18, 13, 2, 626), (18, 13, 3, 626), (18, 13, 4, 626),
   (18, 13, 5, 626), (18, 13, 6, 626), (18, 13, 7, 626), (18, 13, 8, 626), (18, 13, 9, 626),
   (18, 13, 10, 626), (18, 13, 11, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c12_pass :
    ∀ e ∈ tableRppWLin_18_s16_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c13_pass :
    ∀ e ∈ tableRppWLin_18_s16_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 493), (18, 14, 1, 493), (18, 14, 2, 493), (18, 14, 3, 493), (18, 14, 4, 493),
   (18, 14, 5, 493), (18, 14, 6, 493), (18, 14, 7, 493), (18, 14, 8, 493), (18, 14, 9, 493),
   (18, 14, 10, 493), (18, 14, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c14_pass :
    ∀ e ∈ tableRppWLin_18_s16_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 493), (18, 14, 13, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c15_pass :
    ∀ e ∈ tableRppWLin_18_s16_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 361), (18, 15, 1, 361), (18, 15, 2, 361), (18, 15, 3, 361), (18, 15, 4, 361),
   (18, 15, 5, 361), (18, 15, 6, 361), (18, 15, 7, 361), (18, 15, 8, 361), (18, 15, 9, 361),
   (18, 15, 10, 361), (18, 15, 11, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c16_pass :
    ∀ e ∈ tableRppWLin_18_s16_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 361), (18, 15, 13, 319), (18, 15, 14, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c17_pass :
    ∀ e ∈ tableRppWLin_18_s16_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c17 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c18_pass :
    ∀ e ∈ tableRppWLin_18_s16_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c18 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

def tableRppWLin_18_s16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 147), (18, 16, 15, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s16_c19_pass :
    ∀ e ∈ tableRppWLin_18_s16_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s16_c19 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [37/20, 39/20]`, `M = 256`. -/
def tableRppWLin_18_s16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s16_c0, tableRppWLin_18_s16_c1, tableRppWLin_18_s16_c2, tableRppWLin_18_s16_c3, tableRppWLin_18_s16_c4, tableRppWLin_18_s16_c5, tableRppWLin_18_s16_c6, tableRppWLin_18_s16_c7, tableRppWLin_18_s16_c8, tableRppWLin_18_s16_c9, tableRppWLin_18_s16_c10, tableRppWLin_18_s16_c11, tableRppWLin_18_s16_c12, tableRppWLin_18_s16_c13, tableRppWLin_18_s16_c14, tableRppWLin_18_s16_c15, tableRppWLin_18_s16_c16, tableRppWLin_18_s16_c17, tableRppWLin_18_s16_c18, tableRppWLin_18_s16_c19].flatten

theorem tableRppWLin_18_s16_pass :
    ∀ e ∈ tableRppWLin_18_s16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((39 : ℚ) / 20) := by
  intro e he
  simp only [tableRppWLin_18_s16, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s16_c0_pass e hel
  · exact tableRppWLin_18_s16_c1_pass e hel
  · exact tableRppWLin_18_s16_c2_pass e hel
  · exact tableRppWLin_18_s16_c3_pass e hel
  · exact tableRppWLin_18_s16_c4_pass e hel
  · exact tableRppWLin_18_s16_c5_pass e hel
  · exact tableRppWLin_18_s16_c6_pass e hel
  · exact tableRppWLin_18_s16_c7_pass e hel
  · exact tableRppWLin_18_s16_c8_pass e hel
  · exact tableRppWLin_18_s16_c9_pass e hel
  · exact tableRppWLin_18_s16_c10_pass e hel
  · exact tableRppWLin_18_s16_c11_pass e hel
  · exact tableRppWLin_18_s16_c12_pass e hel
  · exact tableRppWLin_18_s16_c13_pass e hel
  · exact tableRppWLin_18_s16_c14_pass e hel
  · exact tableRppWLin_18_s16_c15_pass e hel
  · exact tableRppWLin_18_s16_c16_pass e hel
  · exact tableRppWLin_18_s16_c17_pass e hel
  · exact tableRppWLin_18_s16_c18_pass e hel
  · exact tableRppWLin_18_s16_c19_pass e hel

def tableRppWLin_18_s17_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c0_pass :
    ∀ e ∈ tableRppWLin_18_s17_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1203), (18, 2, 1, 853)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c1_pass :
    ∀ e ∈ tableRppWLin_18_s17_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1276), (18, 3, 1, 1276), (18, 3, 2, 947)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c2_pass :
    ∀ e ∈ tableRppWLin_18_s17_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1330), (18, 4, 1, 1330), (18, 4, 2, 1330), (18, 4, 3, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c3_pass :
    ∀ e ∈ tableRppWLin_18_s17_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1339), (18, 5, 1, 1339), (18, 5, 2, 1339), (18, 5, 3, 1339), (18, 5, 4, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c4_pass :
    ∀ e ∈ tableRppWLin_18_s17_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1315), (18, 6, 1, 1315), (18, 6, 2, 1315), (18, 6, 3, 1315), (18, 6, 4, 1315),
   (18, 6, 5, 1083)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c5_pass :
    ∀ e ∈ tableRppWLin_18_s17_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1263), (18, 7, 1, 1263), (18, 7, 2, 1263), (18, 7, 3, 1263), (18, 7, 4, 1263),
   (18, 7, 5, 1263), (18, 7, 6, 1059)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c6_pass :
    ∀ e ∈ tableRppWLin_18_s17_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1190), (18, 8, 1, 1190), (18, 8, 2, 1190), (18, 8, 3, 1190), (18, 8, 4, 1190),
   (18, 8, 5, 1190), (18, 8, 6, 1190), (18, 8, 7, 1007)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c7_pass :
    ∀ e ∈ tableRppWLin_18_s17_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1099), (18, 9, 1, 1099), (18, 9, 2, 1099), (18, 9, 3, 1099), (18, 9, 4, 1099),
   (18, 9, 5, 1099), (18, 9, 6, 1099), (18, 9, 7, 1099), (18, 9, 8, 934)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c8_pass :
    ∀ e ∈ tableRppWLin_18_s17_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 995), (18, 10, 1, 995), (18, 10, 2, 995), (18, 10, 3, 995), (18, 10, 4, 995),
   (18, 10, 5, 995), (18, 10, 6, 995), (18, 10, 7, 995), (18, 10, 8, 995), (18, 10, 9, 843)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c9_pass :
    ∀ e ∈ tableRppWLin_18_s17_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 879), (18, 11, 1, 879), (18, 11, 2, 879), (18, 11, 3, 879), (18, 11, 4, 879),
   (18, 11, 5, 879), (18, 11, 6, 879), (18, 11, 7, 879), (18, 11, 8, 879), (18, 11, 9, 879),
   (18, 11, 10, 739)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c10_pass :
    ∀ e ∈ tableRppWLin_18_s17_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 755), (18, 12, 1, 755), (18, 12, 2, 755), (18, 12, 3, 755), (18, 12, 4, 755),
   (18, 12, 5, 755), (18, 12, 6, 755), (18, 12, 7, 755), (18, 12, 8, 755), (18, 12, 9, 755),
   (18, 12, 10, 755), (18, 12, 11, 623)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c11_pass :
    ∀ e ∈ tableRppWLin_18_s17_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 625), (18, 13, 1, 625), (18, 13, 2, 625), (18, 13, 3, 625), (18, 13, 4, 625),
   (18, 13, 5, 625), (18, 13, 6, 625), (18, 13, 7, 625), (18, 13, 8, 625), (18, 13, 9, 625),
   (18, 13, 10, 625), (18, 13, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c12_pass :
    ∀ e ∈ tableRppWLin_18_s17_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c13_pass :
    ∀ e ∈ tableRppWLin_18_s17_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 493), (18, 14, 1, 493), (18, 14, 2, 493), (18, 14, 3, 493), (18, 14, 4, 493),
   (18, 14, 5, 493), (18, 14, 6, 493), (18, 14, 7, 493), (18, 14, 8, 493), (18, 14, 9, 493),
   (18, 14, 10, 493), (18, 14, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c14_pass :
    ∀ e ∈ tableRppWLin_18_s17_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 493), (18, 14, 13, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c15_pass :
    ∀ e ∈ tableRppWLin_18_s17_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 360), (18, 15, 1, 360), (18, 15, 2, 360), (18, 15, 3, 360), (18, 15, 4, 360),
   (18, 15, 5, 360), (18, 15, 6, 360), (18, 15, 7, 360), (18, 15, 8, 360), (18, 15, 9, 360),
   (18, 15, 10, 360), (18, 15, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c16_pass :
    ∀ e ∈ tableRppWLin_18_s17_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 360), (18, 15, 13, 319), (18, 15, 14, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c17_pass :
    ∀ e ∈ tableRppWLin_18_s17_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c17 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c18_pass :
    ∀ e ∈ tableRppWLin_18_s17_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c18 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def tableRppWLin_18_s17_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 168), (18, 16, 14, 147), (18, 16, 15, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s17_c19_pass :
    ∀ e ∈ tableRppWLin_18_s17_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 37 20 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s17_c19 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((37 : ℚ) / 20) by norm_num, show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [37/20, 2/1]`, `M = 256`. -/
def tableRppWLin_18_s17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s17_c0, tableRppWLin_18_s17_c1, tableRppWLin_18_s17_c2, tableRppWLin_18_s17_c3, tableRppWLin_18_s17_c4, tableRppWLin_18_s17_c5, tableRppWLin_18_s17_c6, tableRppWLin_18_s17_c7, tableRppWLin_18_s17_c8, tableRppWLin_18_s17_c9, tableRppWLin_18_s17_c10, tableRppWLin_18_s17_c11, tableRppWLin_18_s17_c12, tableRppWLin_18_s17_c13, tableRppWLin_18_s17_c14, tableRppWLin_18_s17_c15, tableRppWLin_18_s17_c16, tableRppWLin_18_s17_c17, tableRppWLin_18_s17_c18, tableRppWLin_18_s17_c19].flatten

theorem tableRppWLin_18_s17_pass :
    ∀ e ∈ tableRppWLin_18_s17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((37 : ℚ) / 20) ((2 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_18_s17, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s17_c0_pass e hel
  · exact tableRppWLin_18_s17_c1_pass e hel
  · exact tableRppWLin_18_s17_c2_pass e hel
  · exact tableRppWLin_18_s17_c3_pass e hel
  · exact tableRppWLin_18_s17_c4_pass e hel
  · exact tableRppWLin_18_s17_c5_pass e hel
  · exact tableRppWLin_18_s17_c6_pass e hel
  · exact tableRppWLin_18_s17_c7_pass e hel
  · exact tableRppWLin_18_s17_c8_pass e hel
  · exact tableRppWLin_18_s17_c9_pass e hel
  · exact tableRppWLin_18_s17_c10_pass e hel
  · exact tableRppWLin_18_s17_c11_pass e hel
  · exact tableRppWLin_18_s17_c12_pass e hel
  · exact tableRppWLin_18_s17_c13_pass e hel
  · exact tableRppWLin_18_s17_c14_pass e hel
  · exact tableRppWLin_18_s17_c15_pass e hel
  · exact tableRppWLin_18_s17_c16_pass e hel
  · exact tableRppWLin_18_s17_c17_pass e hel
  · exact tableRppWLin_18_s17_c18_pass e hel
  · exact tableRppWLin_18_s17_c19_pass e hel

def tableRppWLin_18_s18_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c0_pass :
    ∀ e ∈ tableRppWLin_18_s18_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1212), (18, 2, 1, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c1_pass :
    ∀ e ∈ tableRppWLin_18_s18_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1276), (18, 3, 1, 1276), (18, 3, 2, 956)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c2_pass :
    ∀ e ∈ tableRppWLin_18_s18_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1329), (18, 4, 1, 1329), (18, 4, 2, 1329), (18, 4, 3, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c3_pass :
    ∀ e ∈ tableRppWLin_18_s18_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1339), (18, 5, 1, 1339), (18, 5, 2, 1339), (18, 5, 3, 1339), (18, 5, 4, 1073)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c4_pass :
    ∀ e ∈ tableRppWLin_18_s18_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1315), (18, 6, 1, 1315), (18, 6, 2, 1315), (18, 6, 3, 1315), (18, 6, 4, 1315),
   (18, 6, 5, 1083)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c5_pass :
    ∀ e ∈ tableRppWLin_18_s18_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1263), (18, 7, 1, 1263), (18, 7, 2, 1263), (18, 7, 3, 1263), (18, 7, 4, 1263),
   (18, 7, 5, 1263), (18, 7, 6, 1059)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c6_pass :
    ∀ e ∈ tableRppWLin_18_s18_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1190), (18, 8, 1, 1190), (18, 8, 2, 1190), (18, 8, 3, 1190), (18, 8, 4, 1190),
   (18, 8, 5, 1190), (18, 8, 6, 1190), (18, 8, 7, 1007)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c7_pass :
    ∀ e ∈ tableRppWLin_18_s18_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1099), (18, 9, 1, 1099), (18, 9, 2, 1099), (18, 9, 3, 1099), (18, 9, 4, 1099),
   (18, 9, 5, 1099), (18, 9, 6, 1099), (18, 9, 7, 1099), (18, 9, 8, 934)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c8_pass :
    ∀ e ∈ tableRppWLin_18_s18_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 994), (18, 10, 1, 994), (18, 10, 2, 994), (18, 10, 3, 994), (18, 10, 4, 994),
   (18, 10, 5, 994), (18, 10, 6, 994), (18, 10, 7, 994), (18, 10, 8, 994), (18, 10, 9, 843)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c9_pass :
    ∀ e ∈ tableRppWLin_18_s18_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 879), (18, 11, 1, 879), (18, 11, 2, 879), (18, 11, 3, 879), (18, 11, 4, 879),
   (18, 11, 5, 879), (18, 11, 6, 879), (18, 11, 7, 879), (18, 11, 8, 879), (18, 11, 9, 879),
   (18, 11, 10, 738)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c10_pass :
    ∀ e ∈ tableRppWLin_18_s18_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 755), (18, 12, 1, 755), (18, 12, 2, 755), (18, 12, 3, 755), (18, 12, 4, 755),
   (18, 12, 5, 755), (18, 12, 6, 755), (18, 12, 7, 755), (18, 12, 8, 755), (18, 12, 9, 755),
   (18, 12, 10, 755), (18, 12, 11, 623)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c11_pass :
    ∀ e ∈ tableRppWLin_18_s18_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 625), (18, 13, 1, 625), (18, 13, 2, 625), (18, 13, 3, 625), (18, 13, 4, 625),
   (18, 13, 5, 625), (18, 13, 6, 625), (18, 13, 7, 625), (18, 13, 8, 625), (18, 13, 9, 625),
   (18, 13, 10, 625), (18, 13, 11, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c12_pass :
    ∀ e ∈ tableRppWLin_18_s18_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c13_pass :
    ∀ e ∈ tableRppWLin_18_s18_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 492), (18, 14, 1, 492), (18, 14, 2, 492), (18, 14, 3, 492), (18, 14, 4, 492),
   (18, 14, 5, 492), (18, 14, 6, 492), (18, 14, 7, 492), (18, 14, 8, 492), (18, 14, 9, 492),
   (18, 14, 10, 492), (18, 14, 11, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c14_pass :
    ∀ e ∈ tableRppWLin_18_s18_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 492), (18, 14, 13, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c15_pass :
    ∀ e ∈ tableRppWLin_18_s18_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 360), (18, 15, 1, 360), (18, 15, 2, 360), (18, 15, 3, 360), (18, 15, 4, 360),
   (18, 15, 5, 360), (18, 15, 6, 360), (18, 15, 7, 360), (18, 15, 8, 360), (18, 15, 9, 360),
   (18, 15, 10, 360), (18, 15, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c16_pass :
    ∀ e ∈ tableRppWLin_18_s18_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 360), (18, 15, 13, 318), (18, 15, 14, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c17_pass :
    ∀ e ∈ tableRppWLin_18_s18_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c17 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c18_pass :
    ∀ e ∈ tableRppWLin_18_s18_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c18 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s18_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 167), (18, 16, 14, 146), (18, 16, 15, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s18_c19_pass :
    ∀ e ∈ tableRppWLin_18_s18_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 39 20 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s18_c19 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((20 : ℕ) : ℚ)) = ((39 : ℚ) / 20) by norm_num, show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [39/20, 21/10]`, `M = 256`. -/
def tableRppWLin_18_s18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s18_c0, tableRppWLin_18_s18_c1, tableRppWLin_18_s18_c2, tableRppWLin_18_s18_c3, tableRppWLin_18_s18_c4, tableRppWLin_18_s18_c5, tableRppWLin_18_s18_c6, tableRppWLin_18_s18_c7, tableRppWLin_18_s18_c8, tableRppWLin_18_s18_c9, tableRppWLin_18_s18_c10, tableRppWLin_18_s18_c11, tableRppWLin_18_s18_c12, tableRppWLin_18_s18_c13, tableRppWLin_18_s18_c14, tableRppWLin_18_s18_c15, tableRppWLin_18_s18_c16, tableRppWLin_18_s18_c17, tableRppWLin_18_s18_c18, tableRppWLin_18_s18_c19].flatten

theorem tableRppWLin_18_s18_pass :
    ∀ e ∈ tableRppWLin_18_s18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((39 : ℚ) / 20) ((21 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_18_s18, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s18_c0_pass e hel
  · exact tableRppWLin_18_s18_c1_pass e hel
  · exact tableRppWLin_18_s18_c2_pass e hel
  · exact tableRppWLin_18_s18_c3_pass e hel
  · exact tableRppWLin_18_s18_c4_pass e hel
  · exact tableRppWLin_18_s18_c5_pass e hel
  · exact tableRppWLin_18_s18_c6_pass e hel
  · exact tableRppWLin_18_s18_c7_pass e hel
  · exact tableRppWLin_18_s18_c8_pass e hel
  · exact tableRppWLin_18_s18_c9_pass e hel
  · exact tableRppWLin_18_s18_c10_pass e hel
  · exact tableRppWLin_18_s18_c11_pass e hel
  · exact tableRppWLin_18_s18_c12_pass e hel
  · exact tableRppWLin_18_s18_c13_pass e hel
  · exact tableRppWLin_18_s18_c14_pass e hel
  · exact tableRppWLin_18_s18_c15_pass e hel
  · exact tableRppWLin_18_s18_c16_pass e hel
  · exact tableRppWLin_18_s18_c17_pass e hel
  · exact tableRppWLin_18_s18_c18_pass e hel
  · exact tableRppWLin_18_s18_c19_pass e hel

def tableRppWLin_18_s19_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c0_pass :
    ∀ e ∈ tableRppWLin_18_s19_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1215), (18, 2, 1, 860)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c1_pass :
    ∀ e ∈ tableRppWLin_18_s19_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1276), (18, 3, 1, 1276), (18, 3, 2, 959)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c2_pass :
    ∀ e ∈ tableRppWLin_18_s19_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1329), (18, 4, 1, 1329), (18, 4, 2, 1329), (18, 4, 3, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c3_pass :
    ∀ e ∈ tableRppWLin_18_s19_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1338), (18, 5, 1, 1338), (18, 5, 2, 1338), (18, 5, 3, 1338), (18, 5, 4, 1073)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c4_pass :
    ∀ e ∈ tableRppWLin_18_s19_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1314), (18, 6, 1, 1314), (18, 6, 2, 1314), (18, 6, 3, 1314), (18, 6, 4, 1314),
   (18, 6, 5, 1082)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c5_pass :
    ∀ e ∈ tableRppWLin_18_s19_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1262), (18, 7, 1, 1262), (18, 7, 2, 1262), (18, 7, 3, 1262), (18, 7, 4, 1262),
   (18, 7, 5, 1262), (18, 7, 6, 1058)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c6_pass :
    ∀ e ∈ tableRppWLin_18_s19_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1189), (18, 8, 1, 1189), (18, 8, 2, 1189), (18, 8, 3, 1189), (18, 8, 4, 1189),
   (18, 8, 5, 1189), (18, 8, 6, 1189), (18, 8, 7, 1006)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c7_pass :
    ∀ e ∈ tableRppWLin_18_s19_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1098), (18, 9, 1, 1098), (18, 9, 2, 1098), (18, 9, 3, 1098), (18, 9, 4, 1098),
   (18, 9, 5, 1098), (18, 9, 6, 1098), (18, 9, 7, 1098), (18, 9, 8, 933)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c8_pass :
    ∀ e ∈ tableRppWLin_18_s19_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 994), (18, 10, 1, 994), (18, 10, 2, 994), (18, 10, 3, 994), (18, 10, 4, 994),
   (18, 10, 5, 994), (18, 10, 6, 994), (18, 10, 7, 994), (18, 10, 8, 994), (18, 10, 9, 842)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c9_pass :
    ∀ e ∈ tableRppWLin_18_s19_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 878), (18, 11, 1, 878), (18, 11, 2, 878), (18, 11, 3, 878), (18, 11, 4, 878),
   (18, 11, 5, 878), (18, 11, 6, 878), (18, 11, 7, 878), (18, 11, 8, 878), (18, 11, 9, 878),
   (18, 11, 10, 738)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c10_pass :
    ∀ e ∈ tableRppWLin_18_s19_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c10 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 754), (18, 12, 1, 754), (18, 12, 2, 754), (18, 12, 3, 754), (18, 12, 4, 754),
   (18, 12, 5, 754), (18, 12, 6, 754), (18, 12, 7, 754), (18, 12, 8, 754), (18, 12, 9, 754),
   (18, 12, 10, 754), (18, 12, 11, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c11_pass :
    ∀ e ∈ tableRppWLin_18_s19_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c11 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 624), (18, 13, 1, 624), (18, 13, 2, 624), (18, 13, 3, 624), (18, 13, 4, 624),
   (18, 13, 5, 624), (18, 13, 6, 624), (18, 13, 7, 624), (18, 13, 8, 624), (18, 13, 9, 624),
   (18, 13, 10, 624), (18, 13, 11, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c12_pass :
    ∀ e ∈ tableRppWLin_18_s19_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c12 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c13_pass :
    ∀ e ∈ tableRppWLin_18_s19_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c13 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 491), (18, 14, 1, 491), (18, 14, 2, 491), (18, 14, 3, 491), (18, 14, 4, 491),
   (18, 14, 5, 491), (18, 14, 6, 491), (18, 14, 7, 491), (18, 14, 8, 491), (18, 14, 9, 491),
   (18, 14, 10, 491), (18, 14, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c14_pass :
    ∀ e ∈ tableRppWLin_18_s19_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c14 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 491), (18, 14, 13, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c15_pass :
    ∀ e ∈ tableRppWLin_18_s19_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c15 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 358), (18, 15, 1, 358), (18, 15, 2, 358), (18, 15, 3, 358), (18, 15, 4, 358),
   (18, 15, 5, 358), (18, 15, 6, 358), (18, 15, 7, 358), (18, 15, 8, 358), (18, 15, 9, 358),
   (18, 15, 10, 358), (18, 15, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c16_pass :
    ∀ e ∈ tableRppWLin_18_s19_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c16 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 358), (18, 15, 13, 317), (18, 15, 14, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c17_pass :
    ∀ e ∈ tableRppWLin_18_s19_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c17 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c18_pass :
    ∀ e ∈ tableRppWLin_18_s19_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c18 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def tableRppWLin_18_s19_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 166), (18, 16, 14, 145), (18, 16, 15, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s19_c19_pass :
    ∀ e ∈ tableRppWLin_18_s19_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 2 1 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s19_c19 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num, show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [2/1, 9/4]`, `M = 256`. -/
def tableRppWLin_18_s19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s19_c0, tableRppWLin_18_s19_c1, tableRppWLin_18_s19_c2, tableRppWLin_18_s19_c3, tableRppWLin_18_s19_c4, tableRppWLin_18_s19_c5, tableRppWLin_18_s19_c6, tableRppWLin_18_s19_c7, tableRppWLin_18_s19_c8, tableRppWLin_18_s19_c9, tableRppWLin_18_s19_c10, tableRppWLin_18_s19_c11, tableRppWLin_18_s19_c12, tableRppWLin_18_s19_c13, tableRppWLin_18_s19_c14, tableRppWLin_18_s19_c15, tableRppWLin_18_s19_c16, tableRppWLin_18_s19_c17, tableRppWLin_18_s19_c18, tableRppWLin_18_s19_c19].flatten

theorem tableRppWLin_18_s19_pass :
    ∀ e ∈ tableRppWLin_18_s19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((2 : ℚ)) ((9 : ℚ) / 4) := by
  intro e he
  simp only [tableRppWLin_18_s19, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s19_c0_pass e hel
  · exact tableRppWLin_18_s19_c1_pass e hel
  · exact tableRppWLin_18_s19_c2_pass e hel
  · exact tableRppWLin_18_s19_c3_pass e hel
  · exact tableRppWLin_18_s19_c4_pass e hel
  · exact tableRppWLin_18_s19_c5_pass e hel
  · exact tableRppWLin_18_s19_c6_pass e hel
  · exact tableRppWLin_18_s19_c7_pass e hel
  · exact tableRppWLin_18_s19_c8_pass e hel
  · exact tableRppWLin_18_s19_c9_pass e hel
  · exact tableRppWLin_18_s19_c10_pass e hel
  · exact tableRppWLin_18_s19_c11_pass e hel
  · exact tableRppWLin_18_s19_c12_pass e hel
  · exact tableRppWLin_18_s19_c13_pass e hel
  · exact tableRppWLin_18_s19_c14_pass e hel
  · exact tableRppWLin_18_s19_c15_pass e hel
  · exact tableRppWLin_18_s19_c16_pass e hel
  · exact tableRppWLin_18_s19_c17_pass e hel
  · exact tableRppWLin_18_s19_c18_pass e hel
  · exact tableRppWLin_18_s19_c19_pass e hel

def tableRppWLin_18_s20_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c0_pass :
    ∀ e ∈ tableRppWLin_18_s20_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1222), (18, 2, 1, 864)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c1_pass :
    ∀ e ∈ tableRppWLin_18_s20_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1276), (18, 3, 1, 1276), (18, 3, 2, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c2_pass :
    ∀ e ∈ tableRppWLin_18_s20_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1329), (18, 4, 1, 1329), (18, 4, 2, 1329), (18, 4, 3, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c3_pass :
    ∀ e ∈ tableRppWLin_18_s20_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1338), (18, 5, 1, 1338), (18, 5, 2, 1338), (18, 5, 3, 1338), (18, 5, 4, 1073)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c4_pass :
    ∀ e ∈ tableRppWLin_18_s20_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1314), (18, 6, 1, 1314), (18, 6, 2, 1314), (18, 6, 3, 1314), (18, 6, 4, 1314),
   (18, 6, 5, 1082)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c5_pass :
    ∀ e ∈ tableRppWLin_18_s20_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1262), (18, 7, 1, 1262), (18, 7, 2, 1262), (18, 7, 3, 1262), (18, 7, 4, 1262),
   (18, 7, 5, 1262), (18, 7, 6, 1058)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c6_pass :
    ∀ e ∈ tableRppWLin_18_s20_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1189), (18, 8, 1, 1189), (18, 8, 2, 1189), (18, 8, 3, 1189), (18, 8, 4, 1189),
   (18, 8, 5, 1189), (18, 8, 6, 1189), (18, 8, 7, 1006)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c7_pass :
    ∀ e ∈ tableRppWLin_18_s20_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1098), (18, 9, 1, 1098), (18, 9, 2, 1098), (18, 9, 3, 1098), (18, 9, 4, 1098),
   (18, 9, 5, 1098), (18, 9, 6, 1098), (18, 9, 7, 1098), (18, 9, 8, 933)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c8_pass :
    ∀ e ∈ tableRppWLin_18_s20_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 993), (18, 10, 1, 993), (18, 10, 2, 993), (18, 10, 3, 993), (18, 10, 4, 993),
   (18, 10, 5, 993), (18, 10, 6, 993), (18, 10, 7, 993), (18, 10, 8, 993), (18, 10, 9, 842)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c9_pass :
    ∀ e ∈ tableRppWLin_18_s20_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 878), (18, 11, 1, 878), (18, 11, 2, 878), (18, 11, 3, 878), (18, 11, 4, 878),
   (18, 11, 5, 878), (18, 11, 6, 878), (18, 11, 7, 878), (18, 11, 8, 878), (18, 11, 9, 878),
   (18, 11, 10, 737)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c10_pass :
    ∀ e ∈ tableRppWLin_18_s20_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 753), (18, 12, 1, 753), (18, 12, 2, 753), (18, 12, 3, 753), (18, 12, 4, 753),
   (18, 12, 5, 753), (18, 12, 6, 753), (18, 12, 7, 753), (18, 12, 8, 753), (18, 12, 9, 753),
   (18, 12, 10, 753), (18, 12, 11, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c11_pass :
    ∀ e ∈ tableRppWLin_18_s20_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c11 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 623), (18, 13, 1, 623), (18, 13, 2, 623), (18, 13, 3, 623), (18, 13, 4, 623),
   (18, 13, 5, 623), (18, 13, 6, 623), (18, 13, 7, 623), (18, 13, 8, 623), (18, 13, 9, 623),
   (18, 13, 10, 623), (18, 13, 11, 623)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c12_pass :
    ∀ e ∈ tableRppWLin_18_s20_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c12 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c13_pass :
    ∀ e ∈ tableRppWLin_18_s20_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c13 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 490), (18, 14, 1, 490), (18, 14, 2, 490), (18, 14, 3, 490), (18, 14, 4, 490),
   (18, 14, 5, 490), (18, 14, 6, 490), (18, 14, 7, 490), (18, 14, 8, 490), (18, 14, 9, 490),
   (18, 14, 10, 490), (18, 14, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c14_pass :
    ∀ e ∈ tableRppWLin_18_s20_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c14 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 490), (18, 14, 13, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c15_pass :
    ∀ e ∈ tableRppWLin_18_s20_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c15 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 358), (18, 15, 1, 358), (18, 15, 2, 358), (18, 15, 3, 358), (18, 15, 4, 358),
   (18, 15, 5, 358), (18, 15, 6, 358), (18, 15, 7, 358), (18, 15, 8, 358), (18, 15, 9, 358),
   (18, 15, 10, 358), (18, 15, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c16_pass :
    ∀ e ∈ tableRppWLin_18_s20_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c16 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 358), (18, 15, 13, 316), (18, 15, 14, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c17_pass :
    ∀ e ∈ tableRppWLin_18_s20_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c17 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c18_pass :
    ∀ e ∈ tableRppWLin_18_s20_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c18 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s20_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 166), (18, 16, 14, 144), (18, 16, 15, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s20_c19_pass :
    ∀ e ∈ tableRppWLin_18_s20_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 21 10 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s20_c19 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((21 : ℚ) / 10) by norm_num, show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [21/10, 23/10]`, `M = 256`. -/
def tableRppWLin_18_s20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s20_c0, tableRppWLin_18_s20_c1, tableRppWLin_18_s20_c2, tableRppWLin_18_s20_c3, tableRppWLin_18_s20_c4, tableRppWLin_18_s20_c5, tableRppWLin_18_s20_c6, tableRppWLin_18_s20_c7, tableRppWLin_18_s20_c8, tableRppWLin_18_s20_c9, tableRppWLin_18_s20_c10, tableRppWLin_18_s20_c11, tableRppWLin_18_s20_c12, tableRppWLin_18_s20_c13, tableRppWLin_18_s20_c14, tableRppWLin_18_s20_c15, tableRppWLin_18_s20_c16, tableRppWLin_18_s20_c17, tableRppWLin_18_s20_c18, tableRppWLin_18_s20_c19].flatten

theorem tableRppWLin_18_s20_pass :
    ∀ e ∈ tableRppWLin_18_s20, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((21 : ℚ) / 10) ((23 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_18_s20, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s20_c0_pass e hel
  · exact tableRppWLin_18_s20_c1_pass e hel
  · exact tableRppWLin_18_s20_c2_pass e hel
  · exact tableRppWLin_18_s20_c3_pass e hel
  · exact tableRppWLin_18_s20_c4_pass e hel
  · exact tableRppWLin_18_s20_c5_pass e hel
  · exact tableRppWLin_18_s20_c6_pass e hel
  · exact tableRppWLin_18_s20_c7_pass e hel
  · exact tableRppWLin_18_s20_c8_pass e hel
  · exact tableRppWLin_18_s20_c9_pass e hel
  · exact tableRppWLin_18_s20_c10_pass e hel
  · exact tableRppWLin_18_s20_c11_pass e hel
  · exact tableRppWLin_18_s20_c12_pass e hel
  · exact tableRppWLin_18_s20_c13_pass e hel
  · exact tableRppWLin_18_s20_c14_pass e hel
  · exact tableRppWLin_18_s20_c15_pass e hel
  · exact tableRppWLin_18_s20_c16_pass e hel
  · exact tableRppWLin_18_s20_c17_pass e hel
  · exact tableRppWLin_18_s20_c18_pass e hel
  · exact tableRppWLin_18_s20_c19_pass e hel

def tableRppWLin_18_s21_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c0_pass :
    ∀ e ∈ tableRppWLin_18_s21_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1232), (18, 2, 1, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c1_pass :
    ∀ e ∈ tableRppWLin_18_s21_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1278), (18, 3, 1, 1278), (18, 3, 2, 976)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c2_pass :
    ∀ e ∈ tableRppWLin_18_s21_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1326), (18, 4, 1, 1326), (18, 4, 2, 1326), (18, 4, 3, 1022)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c3_pass :
    ∀ e ∈ tableRppWLin_18_s21_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1336), (18, 5, 1, 1336), (18, 5, 2, 1336), (18, 5, 3, 1336), (18, 5, 4, 1070)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c4_pass :
    ∀ e ∈ tableRppWLin_18_s21_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1311), (18, 6, 1, 1311), (18, 6, 2, 1311), (18, 6, 3, 1311), (18, 6, 4, 1311),
   (18, 6, 5, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c5_pass :
    ∀ e ∈ tableRppWLin_18_s21_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1259), (18, 7, 1, 1259), (18, 7, 2, 1259), (18, 7, 3, 1259), (18, 7, 4, 1259),
   (18, 7, 5, 1259), (18, 7, 6, 1055)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c6_pass :
    ∀ e ∈ tableRppWLin_18_s21_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1186), (18, 8, 1, 1186), (18, 8, 2, 1186), (18, 8, 3, 1186), (18, 8, 4, 1186),
   (18, 8, 5, 1186), (18, 8, 6, 1186), (18, 8, 7, 1003)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c7_pass :
    ∀ e ∈ tableRppWLin_18_s21_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1095), (18, 9, 1, 1095), (18, 9, 2, 1095), (18, 9, 3, 1095), (18, 9, 4, 1095),
   (18, 9, 5, 1095), (18, 9, 6, 1095), (18, 9, 7, 1095), (18, 9, 8, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c8_pass :
    ∀ e ∈ tableRppWLin_18_s21_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 990), (18, 10, 1, 990), (18, 10, 2, 990), (18, 10, 3, 990), (18, 10, 4, 990),
   (18, 10, 5, 990), (18, 10, 6, 990), (18, 10, 7, 990), (18, 10, 8, 990), (18, 10, 9, 839)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c9_pass :
    ∀ e ∈ tableRppWLin_18_s21_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 874), (18, 11, 1, 874), (18, 11, 2, 874), (18, 11, 3, 874), (18, 11, 4, 874),
   (18, 11, 5, 874), (18, 11, 6, 874), (18, 11, 7, 874), (18, 11, 8, 874), (18, 11, 9, 874),
   (18, 11, 10, 734)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c10_pass :
    ∀ e ∈ tableRppWLin_18_s21_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 750), (18, 12, 1, 750), (18, 12, 2, 750), (18, 12, 3, 750), (18, 12, 4, 750),
   (18, 12, 5, 750), (18, 12, 6, 750), (18, 12, 7, 750), (18, 12, 8, 750), (18, 12, 9, 750),
   (18, 12, 10, 750), (18, 12, 11, 618)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c11_pass :
    ∀ e ∈ tableRppWLin_18_s21_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 620), (18, 13, 1, 620), (18, 13, 2, 620), (18, 13, 3, 620), (18, 13, 4, 620),
   (18, 13, 5, 620), (18, 13, 6, 620), (18, 13, 7, 620), (18, 13, 8, 620), (18, 13, 9, 620),
   (18, 13, 10, 620), (18, 13, 11, 620)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c12_pass :
    ∀ e ∈ tableRppWLin_18_s21_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c13_pass :
    ∀ e ∈ tableRppWLin_18_s21_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 486), (18, 14, 1, 486), (18, 14, 2, 486), (18, 14, 3, 486), (18, 14, 4, 486),
   (18, 14, 5, 486), (18, 14, 6, 486), (18, 14, 7, 486), (18, 14, 8, 486), (18, 14, 9, 486),
   (18, 14, 10, 486), (18, 14, 11, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c14_pass :
    ∀ e ∈ tableRppWLin_18_s21_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 486), (18, 14, 13, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c15_pass :
    ∀ e ∈ tableRppWLin_18_s21_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 353), (18, 15, 1, 353), (18, 15, 2, 353), (18, 15, 3, 353), (18, 15, 4, 353),
   (18, 15, 5, 353), (18, 15, 6, 353), (18, 15, 7, 353), (18, 15, 8, 353), (18, 15, 9, 353),
   (18, 15, 10, 353), (18, 15, 11, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c16_pass :
    ∀ e ∈ tableRppWLin_18_s21_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 353), (18, 15, 13, 312), (18, 15, 14, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c17_pass :
    ∀ e ∈ tableRppWLin_18_s21_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c18_pass :
    ∀ e ∈ tableRppWLin_18_s21_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

def tableRppWLin_18_s21_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 160), (18, 16, 14, 139), (18, 16, 15, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s21_c19_pass :
    ∀ e ∈ tableRppWLin_18_s21_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 4 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s21_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num, show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [9/4, 29/10]`, `M = 256`. -/
def tableRppWLin_18_s21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s21_c0, tableRppWLin_18_s21_c1, tableRppWLin_18_s21_c2, tableRppWLin_18_s21_c3, tableRppWLin_18_s21_c4, tableRppWLin_18_s21_c5, tableRppWLin_18_s21_c6, tableRppWLin_18_s21_c7, tableRppWLin_18_s21_c8, tableRppWLin_18_s21_c9, tableRppWLin_18_s21_c10, tableRppWLin_18_s21_c11, tableRppWLin_18_s21_c12, tableRppWLin_18_s21_c13, tableRppWLin_18_s21_c14, tableRppWLin_18_s21_c15, tableRppWLin_18_s21_c16, tableRppWLin_18_s21_c17, tableRppWLin_18_s21_c18, tableRppWLin_18_s21_c19].flatten

theorem tableRppWLin_18_s21_pass :
    ∀ e ∈ tableRppWLin_18_s21, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 4) ((29 : ℚ) / 10) := by
  intro e he
  simp only [tableRppWLin_18_s21, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s21_c0_pass e hel
  · exact tableRppWLin_18_s21_c1_pass e hel
  · exact tableRppWLin_18_s21_c2_pass e hel
  · exact tableRppWLin_18_s21_c3_pass e hel
  · exact tableRppWLin_18_s21_c4_pass e hel
  · exact tableRppWLin_18_s21_c5_pass e hel
  · exact tableRppWLin_18_s21_c6_pass e hel
  · exact tableRppWLin_18_s21_c7_pass e hel
  · exact tableRppWLin_18_s21_c8_pass e hel
  · exact tableRppWLin_18_s21_c9_pass e hel
  · exact tableRppWLin_18_s21_c10_pass e hel
  · exact tableRppWLin_18_s21_c11_pass e hel
  · exact tableRppWLin_18_s21_c12_pass e hel
  · exact tableRppWLin_18_s21_c13_pass e hel
  · exact tableRppWLin_18_s21_c14_pass e hel
  · exact tableRppWLin_18_s21_c15_pass e hel
  · exact tableRppWLin_18_s21_c16_pass e hel
  · exact tableRppWLin_18_s21_c17_pass e hel
  · exact tableRppWLin_18_s21_c18_pass e hel
  · exact tableRppWLin_18_s21_c19_pass e hel

def tableRppWLin_18_s22_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c0_pass :
    ∀ e ∈ tableRppWLin_18_s22_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1235), (18, 2, 1, 870)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c1_pass :
    ∀ e ∈ tableRppWLin_18_s22_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1280), (18, 3, 1, 1280), (18, 3, 2, 979)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c2_pass :
    ∀ e ∈ tableRppWLin_18_s22_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1327), (18, 4, 1, 1327), (18, 4, 2, 1327), (18, 4, 3, 1024)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c3_pass :
    ∀ e ∈ tableRppWLin_18_s22_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1336), (18, 5, 1, 1336), (18, 5, 2, 1336), (18, 5, 3, 1336), (18, 5, 4, 1071)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c4_pass :
    ∀ e ∈ tableRppWLin_18_s22_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1311), (18, 6, 1, 1311), (18, 6, 2, 1311), (18, 6, 3, 1311), (18, 6, 4, 1311),
   (18, 6, 5, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c5_pass :
    ∀ e ∈ tableRppWLin_18_s22_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1260), (18, 7, 1, 1260), (18, 7, 2, 1260), (18, 7, 3, 1260), (18, 7, 4, 1260),
   (18, 7, 5, 1260), (18, 7, 6, 1055)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c6_pass :
    ∀ e ∈ tableRppWLin_18_s22_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1186), (18, 8, 1, 1186), (18, 8, 2, 1186), (18, 8, 3, 1186), (18, 8, 4, 1186),
   (18, 8, 5, 1186), (18, 8, 6, 1186), (18, 8, 7, 1004)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c7_pass :
    ∀ e ∈ tableRppWLin_18_s22_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1095), (18, 9, 1, 1095), (18, 9, 2, 1095), (18, 9, 3, 1095), (18, 9, 4, 1095),
   (18, 9, 5, 1095), (18, 9, 6, 1095), (18, 9, 7, 1095), (18, 9, 8, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c8_pass :
    ∀ e ∈ tableRppWLin_18_s22_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 991), (18, 10, 1, 991), (18, 10, 2, 991), (18, 10, 3, 991), (18, 10, 4, 991),
   (18, 10, 5, 991), (18, 10, 6, 991), (18, 10, 7, 991), (18, 10, 8, 991), (18, 10, 9, 839)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c9_pass :
    ∀ e ∈ tableRppWLin_18_s22_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 875), (18, 11, 1, 875), (18, 11, 2, 875), (18, 11, 3, 875), (18, 11, 4, 875),
   (18, 11, 5, 875), (18, 11, 6, 875), (18, 11, 7, 875), (18, 11, 8, 875), (18, 11, 9, 875),
   (18, 11, 10, 735)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c10_pass :
    ∀ e ∈ tableRppWLin_18_s22_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 750), (18, 12, 1, 750), (18, 12, 2, 750), (18, 12, 3, 750), (18, 12, 4, 750),
   (18, 12, 5, 750), (18, 12, 6, 750), (18, 12, 7, 750), (18, 12, 8, 750), (18, 12, 9, 750),
   (18, 12, 10, 750), (18, 12, 11, 619)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c11_pass :
    ∀ e ∈ tableRppWLin_18_s22_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 620), (18, 13, 1, 620), (18, 13, 2, 620), (18, 13, 3, 620), (18, 13, 4, 620),
   (18, 13, 5, 620), (18, 13, 6, 620), (18, 13, 7, 620), (18, 13, 8, 620), (18, 13, 9, 620),
   (18, 13, 10, 620), (18, 13, 11, 620)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c12_pass :
    ∀ e ∈ tableRppWLin_18_s22_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c13_pass :
    ∀ e ∈ tableRppWLin_18_s22_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 487), (18, 14, 1, 487), (18, 14, 2, 487), (18, 14, 3, 487), (18, 14, 4, 487),
   (18, 14, 5, 487), (18, 14, 6, 487), (18, 14, 7, 487), (18, 14, 8, 487), (18, 14, 9, 487),
   (18, 14, 10, 487), (18, 14, 11, 487)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c14_pass :
    ∀ e ∈ tableRppWLin_18_s22_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 487), (18, 14, 13, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c15_pass :
    ∀ e ∈ tableRppWLin_18_s22_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 354), (18, 15, 1, 354), (18, 15, 2, 354), (18, 15, 3, 354), (18, 15, 4, 354),
   (18, 15, 5, 354), (18, 15, 6, 354), (18, 15, 7, 354), (18, 15, 8, 354), (18, 15, 9, 354),
   (18, 15, 10, 354), (18, 15, 11, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c16_pass :
    ∀ e ∈ tableRppWLin_18_s22_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 354), (18, 15, 13, 313), (18, 15, 14, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c17_pass :
    ∀ e ∈ tableRppWLin_18_s22_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c18_pass :
    ∀ e ∈ tableRppWLin_18_s22_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c18 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s22_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 168), (18, 16, 13, 161), (18, 16, 14, 140), (18, 16, 15, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s22_c19_pass :
    ∀ e ∈ tableRppWLin_18_s22_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 23 10 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s22_c19 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((23 : ℚ) / 10) by norm_num, show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [23/10, 14/5]`, `M = 256`. -/
def tableRppWLin_18_s22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s22_c0, tableRppWLin_18_s22_c1, tableRppWLin_18_s22_c2, tableRppWLin_18_s22_c3, tableRppWLin_18_s22_c4, tableRppWLin_18_s22_c5, tableRppWLin_18_s22_c6, tableRppWLin_18_s22_c7, tableRppWLin_18_s22_c8, tableRppWLin_18_s22_c9, tableRppWLin_18_s22_c10, tableRppWLin_18_s22_c11, tableRppWLin_18_s22_c12, tableRppWLin_18_s22_c13, tableRppWLin_18_s22_c14, tableRppWLin_18_s22_c15, tableRppWLin_18_s22_c16, tableRppWLin_18_s22_c17, tableRppWLin_18_s22_c18, tableRppWLin_18_s22_c19].flatten

theorem tableRppWLin_18_s22_pass :
    ∀ e ∈ tableRppWLin_18_s22, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((23 : ℚ) / 10) ((14 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_18_s22, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s22_c0_pass e hel
  · exact tableRppWLin_18_s22_c1_pass e hel
  · exact tableRppWLin_18_s22_c2_pass e hel
  · exact tableRppWLin_18_s22_c3_pass e hel
  · exact tableRppWLin_18_s22_c4_pass e hel
  · exact tableRppWLin_18_s22_c5_pass e hel
  · exact tableRppWLin_18_s22_c6_pass e hel
  · exact tableRppWLin_18_s22_c7_pass e hel
  · exact tableRppWLin_18_s22_c8_pass e hel
  · exact tableRppWLin_18_s22_c9_pass e hel
  · exact tableRppWLin_18_s22_c10_pass e hel
  · exact tableRppWLin_18_s22_c11_pass e hel
  · exact tableRppWLin_18_s22_c12_pass e hel
  · exact tableRppWLin_18_s22_c13_pass e hel
  · exact tableRppWLin_18_s22_c14_pass e hel
  · exact tableRppWLin_18_s22_c15_pass e hel
  · exact tableRppWLin_18_s22_c16_pass e hel
  · exact tableRppWLin_18_s22_c17_pass e hel
  · exact tableRppWLin_18_s22_c18_pass e hel
  · exact tableRppWLin_18_s22_c19_pass e hel

def tableRppWLin_18_s23_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c0_pass :
    ∀ e ∈ tableRppWLin_18_s23_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c0 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1261), (18, 2, 1, 882)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c1_pass :
    ∀ e ∈ tableRppWLin_18_s23_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c1 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1307), (18, 3, 1, 1307), (18, 3, 2, 1005)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c2_pass :
    ∀ e ∈ tableRppWLin_18_s23_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c2 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1326), (18, 4, 1, 1326), (18, 4, 2, 1326), (18, 4, 3, 1051)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c3_pass :
    ∀ e ∈ tableRppWLin_18_s23_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c3 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1332), (18, 5, 1, 1332), (18, 5, 2, 1332), (18, 5, 3, 1332), (18, 5, 4, 1070)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c4_pass :
    ∀ e ∈ tableRppWLin_18_s23_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c4 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1304), (18, 6, 1, 1304), (18, 6, 2, 1304), (18, 6, 3, 1304), (18, 6, 4, 1304),
   (18, 6, 5, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c5_pass :
    ∀ e ∈ tableRppWLin_18_s23_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c5 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1252), (18, 7, 1, 1252), (18, 7, 2, 1252), (18, 7, 3, 1252), (18, 7, 4, 1252),
   (18, 7, 5, 1252), (18, 7, 6, 1048)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c6_pass :
    ∀ e ∈ tableRppWLin_18_s23_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c6 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1178), (18, 8, 1, 1178), (18, 8, 2, 1178), (18, 8, 3, 1178), (18, 8, 4, 1178),
   (18, 8, 5, 1178), (18, 8, 6, 1178), (18, 8, 7, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c7_pass :
    ∀ e ∈ tableRppWLin_18_s23_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c7 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1087), (18, 9, 1, 1087), (18, 9, 2, 1087), (18, 9, 3, 1087), (18, 9, 4, 1087),
   (18, 9, 5, 1087), (18, 9, 6, 1087), (18, 9, 7, 1087), (18, 9, 8, 922)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c8_pass :
    ∀ e ∈ tableRppWLin_18_s23_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c8 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 982), (18, 10, 1, 982), (18, 10, 2, 982), (18, 10, 3, 982), (18, 10, 4, 982),
   (18, 10, 5, 982), (18, 10, 6, 982), (18, 10, 7, 982), (18, 10, 8, 982), (18, 10, 9, 831)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c9_pass :
    ∀ e ∈ tableRppWLin_18_s23_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c9 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 865), (18, 11, 1, 865), (18, 11, 2, 865), (18, 11, 3, 865), (18, 11, 4, 865),
   (18, 11, 5, 865), (18, 11, 6, 865), (18, 11, 7, 865), (18, 11, 8, 865), (18, 11, 9, 865),
   (18, 11, 10, 726)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c10_pass :
    ∀ e ∈ tableRppWLin_18_s23_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c10 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 740), (18, 12, 1, 740), (18, 12, 2, 740), (18, 12, 3, 740), (18, 12, 4, 740),
   (18, 12, 5, 740), (18, 12, 6, 740), (18, 12, 7, 740), (18, 12, 8, 740), (18, 12, 9, 740),
   (18, 12, 10, 740), (18, 12, 11, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c11_pass :
    ∀ e ∈ tableRppWLin_18_s23_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c11 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 609), (18, 13, 1, 609), (18, 13, 2, 609), (18, 13, 3, 609), (18, 13, 4, 609),
   (18, 13, 5, 609), (18, 13, 6, 609), (18, 13, 7, 609), (18, 13, 8, 609), (18, 13, 9, 609),
   (18, 13, 10, 609), (18, 13, 11, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c12_pass :
    ∀ e ∈ tableRppWLin_18_s23_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c12 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c13_pass :
    ∀ e ∈ tableRppWLin_18_s23_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c13 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 475), (18, 14, 1, 475), (18, 14, 2, 475), (18, 14, 3, 475), (18, 14, 4, 475),
   (18, 14, 5, 475), (18, 14, 6, 475), (18, 14, 7, 475), (18, 14, 8, 475), (18, 14, 9, 475),
   (18, 14, 10, 475), (18, 14, 11, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c14_pass :
    ∀ e ∈ tableRppWLin_18_s23_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c14 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 475), (18, 14, 13, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c15_pass :
    ∀ e ∈ tableRppWLin_18_s23_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c15 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 340), (18, 15, 1, 340), (18, 15, 2, 340), (18, 15, 3, 340), (18, 15, 4, 340),
   (18, 15, 5, 340), (18, 15, 6, 340), (18, 15, 7, 340), (18, 15, 8, 340), (18, 15, 9, 340),
   (18, 15, 10, 340), (18, 15, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c16_pass :
    ∀ e ∈ tableRppWLin_18_s23_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c16 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 340), (18, 15, 13, 300), (18, 15, 14, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c17_pass :
    ∀ e ∈ tableRppWLin_18_s23_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c17 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c18_pass :
    ∀ e ∈ tableRppWLin_18_s23_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c18 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s23_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 159), (18, 16, 13, 146), (18, 16, 14, 126), (18, 16, 15, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s23_c19_pass :
    ∀ e ∈ tableRppWLin_18_s23_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 14 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s23_c19 (by decide +kernel)
  rwa [show (((14 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((14 : ℚ) / 5) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [14/5, 9/2]`, `M = 256`. -/
def tableRppWLin_18_s23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s23_c0, tableRppWLin_18_s23_c1, tableRppWLin_18_s23_c2, tableRppWLin_18_s23_c3, tableRppWLin_18_s23_c4, tableRppWLin_18_s23_c5, tableRppWLin_18_s23_c6, tableRppWLin_18_s23_c7, tableRppWLin_18_s23_c8, tableRppWLin_18_s23_c9, tableRppWLin_18_s23_c10, tableRppWLin_18_s23_c11, tableRppWLin_18_s23_c12, tableRppWLin_18_s23_c13, tableRppWLin_18_s23_c14, tableRppWLin_18_s23_c15, tableRppWLin_18_s23_c16, tableRppWLin_18_s23_c17, tableRppWLin_18_s23_c18, tableRppWLin_18_s23_c19].flatten

theorem tableRppWLin_18_s23_pass :
    ∀ e ∈ tableRppWLin_18_s23, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((14 : ℚ) / 5) ((9 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_18_s23, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s23_c0_pass e hel
  · exact tableRppWLin_18_s23_c1_pass e hel
  · exact tableRppWLin_18_s23_c2_pass e hel
  · exact tableRppWLin_18_s23_c3_pass e hel
  · exact tableRppWLin_18_s23_c4_pass e hel
  · exact tableRppWLin_18_s23_c5_pass e hel
  · exact tableRppWLin_18_s23_c6_pass e hel
  · exact tableRppWLin_18_s23_c7_pass e hel
  · exact tableRppWLin_18_s23_c8_pass e hel
  · exact tableRppWLin_18_s23_c9_pass e hel
  · exact tableRppWLin_18_s23_c10_pass e hel
  · exact tableRppWLin_18_s23_c11_pass e hel
  · exact tableRppWLin_18_s23_c12_pass e hel
  · exact tableRppWLin_18_s23_c13_pass e hel
  · exact tableRppWLin_18_s23_c14_pass e hel
  · exact tableRppWLin_18_s23_c15_pass e hel
  · exact tableRppWLin_18_s23_c16_pass e hel
  · exact tableRppWLin_18_s23_c17_pass e hel
  · exact tableRppWLin_18_s23_c18_pass e hel
  · exact tableRppWLin_18_s23_c19_pass e hel

def tableRppWLin_18_s24_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c0_pass :
    ∀ e ∈ tableRppWLin_18_s24_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1265), (18, 2, 1, 884)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c1_pass :
    ∀ e ∈ tableRppWLin_18_s24_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1313), (18, 3, 1, 1313), (18, 3, 2, 1009)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c2_pass :
    ∀ e ∈ tableRppWLin_18_s24_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1326), (18, 4, 1, 1326), (18, 4, 2, 1326), (18, 4, 3, 1057)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c3_pass :
    ∀ e ∈ tableRppWLin_18_s24_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1332), (18, 5, 1, 1332), (18, 5, 2, 1332), (18, 5, 3, 1332), (18, 5, 4, 1070)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c4_pass :
    ∀ e ∈ tableRppWLin_18_s24_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1304), (18, 6, 1, 1304), (18, 6, 2, 1304), (18, 6, 3, 1304), (18, 6, 4, 1304),
   (18, 6, 5, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c5_pass :
    ∀ e ∈ tableRppWLin_18_s24_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1252), (18, 7, 1, 1252), (18, 7, 2, 1252), (18, 7, 3, 1252), (18, 7, 4, 1252),
   (18, 7, 5, 1252), (18, 7, 6, 1048)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c6_pass :
    ∀ e ∈ tableRppWLin_18_s24_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1178), (18, 8, 1, 1178), (18, 8, 2, 1178), (18, 8, 3, 1178), (18, 8, 4, 1178),
   (18, 8, 5, 1178), (18, 8, 6, 1178), (18, 8, 7, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c7_pass :
    ∀ e ∈ tableRppWLin_18_s24_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1087), (18, 9, 1, 1087), (18, 9, 2, 1087), (18, 9, 3, 1087), (18, 9, 4, 1087),
   (18, 9, 5, 1087), (18, 9, 6, 1087), (18, 9, 7, 1087), (18, 9, 8, 922)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c8_pass :
    ∀ e ∈ tableRppWLin_18_s24_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 982), (18, 10, 1, 982), (18, 10, 2, 982), (18, 10, 3, 982), (18, 10, 4, 982),
   (18, 10, 5, 982), (18, 10, 6, 982), (18, 10, 7, 982), (18, 10, 8, 982), (18, 10, 9, 831)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c9_pass :
    ∀ e ∈ tableRppWLin_18_s24_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 865), (18, 11, 1, 865), (18, 11, 2, 865), (18, 11, 3, 865), (18, 11, 4, 865),
   (18, 11, 5, 865), (18, 11, 6, 865), (18, 11, 7, 865), (18, 11, 8, 865), (18, 11, 9, 865),
   (18, 11, 10, 726)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c10_pass :
    ∀ e ∈ tableRppWLin_18_s24_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 740), (18, 12, 1, 740), (18, 12, 2, 740), (18, 12, 3, 740), (18, 12, 4, 740),
   (18, 12, 5, 740), (18, 12, 6, 740), (18, 12, 7, 740), (18, 12, 8, 740), (18, 12, 9, 740),
   (18, 12, 10, 740), (18, 12, 11, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c11_pass :
    ∀ e ∈ tableRppWLin_18_s24_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 609), (18, 13, 1, 609), (18, 13, 2, 609), (18, 13, 3, 609), (18, 13, 4, 609),
   (18, 13, 5, 609), (18, 13, 6, 609), (18, 13, 7, 609), (18, 13, 8, 609), (18, 13, 9, 609),
   (18, 13, 10, 609), (18, 13, 11, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c12_pass :
    ∀ e ∈ tableRppWLin_18_s24_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c13_pass :
    ∀ e ∈ tableRppWLin_18_s24_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 475), (18, 14, 1, 475), (18, 14, 2, 475), (18, 14, 3, 475), (18, 14, 4, 475),
   (18, 14, 5, 475), (18, 14, 6, 475), (18, 14, 7, 475), (18, 14, 8, 475), (18, 14, 9, 475),
   (18, 14, 10, 475), (18, 14, 11, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c14_pass :
    ∀ e ∈ tableRppWLin_18_s24_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 475), (18, 14, 13, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c15_pass :
    ∀ e ∈ tableRppWLin_18_s24_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 340), (18, 15, 1, 340), (18, 15, 2, 340), (18, 15, 3, 340), (18, 15, 4, 340),
   (18, 15, 5, 340), (18, 15, 6, 340), (18, 15, 7, 340), (18, 15, 8, 340), (18, 15, 9, 340),
   (18, 15, 10, 340), (18, 15, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c16_pass :
    ∀ e ∈ tableRppWLin_18_s24_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 340), (18, 15, 13, 300), (18, 15, 14, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c17_pass :
    ∀ e ∈ tableRppWLin_18_s24_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 168), (18, 16, 6, 168), (18, 16, 7, 168), (18, 16, 8, 168), (18, 16, 9, 168),
   (18, 16, 10, 168), (18, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c18_pass :
    ∀ e ∈ tableRppWLin_18_s24_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c18 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def tableRppWLin_18_s24_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 159), (18, 16, 13, 146), (18, 16, 14, 126), (18, 16, 15, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s24_c19_pass :
    ∀ e ∈ tableRppWLin_18_s24_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 29 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s24_c19 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((10 : ℕ) : ℚ)) = ((29 : ℚ) / 10) by norm_num, show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [29/10, 9/2]`, `M = 256`. -/
def tableRppWLin_18_s24 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s24_c0, tableRppWLin_18_s24_c1, tableRppWLin_18_s24_c2, tableRppWLin_18_s24_c3, tableRppWLin_18_s24_c4, tableRppWLin_18_s24_c5, tableRppWLin_18_s24_c6, tableRppWLin_18_s24_c7, tableRppWLin_18_s24_c8, tableRppWLin_18_s24_c9, tableRppWLin_18_s24_c10, tableRppWLin_18_s24_c11, tableRppWLin_18_s24_c12, tableRppWLin_18_s24_c13, tableRppWLin_18_s24_c14, tableRppWLin_18_s24_c15, tableRppWLin_18_s24_c16, tableRppWLin_18_s24_c17, tableRppWLin_18_s24_c18, tableRppWLin_18_s24_c19].flatten

theorem tableRppWLin_18_s24_pass :
    ∀ e ∈ tableRppWLin_18_s24, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((29 : ℚ) / 10) ((9 : ℚ) / 2) := by
  intro e he
  simp only [tableRppWLin_18_s24, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s24_c0_pass e hel
  · exact tableRppWLin_18_s24_c1_pass e hel
  · exact tableRppWLin_18_s24_c2_pass e hel
  · exact tableRppWLin_18_s24_c3_pass e hel
  · exact tableRppWLin_18_s24_c4_pass e hel
  · exact tableRppWLin_18_s24_c5_pass e hel
  · exact tableRppWLin_18_s24_c6_pass e hel
  · exact tableRppWLin_18_s24_c7_pass e hel
  · exact tableRppWLin_18_s24_c8_pass e hel
  · exact tableRppWLin_18_s24_c9_pass e hel
  · exact tableRppWLin_18_s24_c10_pass e hel
  · exact tableRppWLin_18_s24_c11_pass e hel
  · exact tableRppWLin_18_s24_c12_pass e hel
  · exact tableRppWLin_18_s24_c13_pass e hel
  · exact tableRppWLin_18_s24_c14_pass e hel
  · exact tableRppWLin_18_s24_c15_pass e hel
  · exact tableRppWLin_18_s24_c16_pass e hel
  · exact tableRppWLin_18_s24_c17_pass e hel
  · exact tableRppWLin_18_s24_c18_pass e hel
  · exact tableRppWLin_18_s24_c19_pass e hel

def tableRppWLin_18_s25_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c0_pass :
    ∀ e ∈ tableRppWLin_18_s25_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1303), (18, 2, 1, 883)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c1_pass :
    ∀ e ∈ tableRppWLin_18_s25_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1366), (18, 3, 1, 1366), (18, 3, 2, 1047)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c2_pass :
    ∀ e ∈ tableRppWLin_18_s25_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1374), (18, 4, 1, 1374), (18, 4, 2, 1374), (18, 4, 3, 1110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c3_pass :
    ∀ e ∈ tableRppWLin_18_s25_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1347), (18, 5, 1, 1347), (18, 5, 2, 1347), (18, 5, 3, 1347), (18, 5, 4, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c4_pass :
    ∀ e ∈ tableRppWLin_18_s25_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1304), (18, 6, 1, 1304), (18, 6, 2, 1304), (18, 6, 3, 1304), (18, 6, 4, 1304),
   (18, 6, 5, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c5_pass :
    ∀ e ∈ tableRppWLin_18_s25_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1248), (18, 7, 1, 1248), (18, 7, 2, 1248), (18, 7, 3, 1248), (18, 7, 4, 1248),
   (18, 7, 5, 1248), (18, 7, 6, 1048)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c6_pass :
    ∀ e ∈ tableRppWLin_18_s25_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1169), (18, 8, 1, 1169), (18, 8, 2, 1169), (18, 8, 3, 1169), (18, 8, 4, 1169),
   (18, 8, 5, 1169), (18, 8, 6, 1169), (18, 8, 7, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c7_pass :
    ∀ e ∈ tableRppWLin_18_s25_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1072), (18, 9, 1, 1072), (18, 9, 2, 1072), (18, 9, 3, 1072), (18, 9, 4, 1072),
   (18, 9, 5, 1072), (18, 9, 6, 1072), (18, 9, 7, 1072), (18, 9, 8, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c8_pass :
    ∀ e ∈ tableRppWLin_18_s25_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 960), (18, 10, 1, 960), (18, 10, 2, 960), (18, 10, 3, 960), (18, 10, 4, 960),
   (18, 10, 5, 960), (18, 10, 6, 960), (18, 10, 7, 960), (18, 10, 8, 960), (18, 10, 9, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c9_pass :
    ∀ e ∈ tableRppWLin_18_s25_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 841), (18, 11, 1, 841), (18, 11, 2, 841), (18, 11, 3, 841), (18, 11, 4, 841),
   (18, 11, 5, 841), (18, 11, 6, 841), (18, 11, 7, 841), (18, 11, 8, 841), (18, 11, 9, 841),
   (18, 11, 10, 704)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c10_pass :
    ∀ e ∈ tableRppWLin_18_s25_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 714), (18, 12, 1, 714), (18, 12, 2, 714), (18, 12, 3, 714), (18, 12, 4, 714),
   (18, 12, 5, 714), (18, 12, 6, 714), (18, 12, 7, 714), (18, 12, 8, 714), (18, 12, 9, 714),
   (18, 12, 10, 714), (18, 12, 11, 585)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c11_pass :
    ∀ e ∈ tableRppWLin_18_s25_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 582), (18, 13, 1, 582), (18, 13, 2, 582), (18, 13, 3, 582), (18, 13, 4, 582),
   (18, 13, 5, 582), (18, 13, 6, 582), (18, 13, 7, 582), (18, 13, 8, 582), (18, 13, 9, 582),
   (18, 13, 10, 582), (18, 13, 11, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c12_pass :
    ∀ e ∈ tableRppWLin_18_s25_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c13_pass :
    ∀ e ∈ tableRppWLin_18_s25_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 444), (18, 14, 1, 444), (18, 14, 2, 444), (18, 14, 3, 444), (18, 14, 4, 444),
   (18, 14, 5, 444), (18, 14, 6, 444), (18, 14, 7, 444), (18, 14, 8, 444), (18, 14, 9, 444),
   (18, 14, 10, 444), (18, 14, 11, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c14_pass :
    ∀ e ∈ tableRppWLin_18_s25_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 444), (18, 14, 13, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c15_pass :
    ∀ e ∈ tableRppWLin_18_s25_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 309), (18, 15, 1, 309), (18, 15, 2, 309), (18, 15, 3, 309), (18, 15, 4, 309),
   (18, 15, 5, 309), (18, 15, 6, 309), (18, 15, 7, 309), (18, 15, 8, 309), (18, 15, 9, 309),
   (18, 15, 10, 309), (18, 15, 11, 309)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c16_pass :
    ∀ e ∈ tableRppWLin_18_s25_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 309), (18, 15, 13, 268), (18, 15, 14, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c17_pass :
    ∀ e ∈ tableRppWLin_18_s25_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 168), (18, 16, 3, 168), (18, 16, 4, 168),
   (18, 16, 5, 165), (18, 16, 6, 162), (18, 16, 7, 160), (18, 16, 8, 157), (18, 16, 9, 153),
   (18, 16, 10, 148), (18, 16, 11, 141)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c18_pass :
    ∀ e ∈ tableRppWLin_18_s25_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def tableRppWLin_18_s25_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 132), (18, 16, 13, 119), (18, 16, 14, 96), (18, 16, 15, 53)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s25_c19_pass :
    ∀ e ∈ tableRppWLin_18_s25_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s25_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [9/2, 9/1]`, `M = 256`. -/
def tableRppWLin_18_s25 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s25_c0, tableRppWLin_18_s25_c1, tableRppWLin_18_s25_c2, tableRppWLin_18_s25_c3, tableRppWLin_18_s25_c4, tableRppWLin_18_s25_c5, tableRppWLin_18_s25_c6, tableRppWLin_18_s25_c7, tableRppWLin_18_s25_c8, tableRppWLin_18_s25_c9, tableRppWLin_18_s25_c10, tableRppWLin_18_s25_c11, tableRppWLin_18_s25_c12, tableRppWLin_18_s25_c13, tableRppWLin_18_s25_c14, tableRppWLin_18_s25_c15, tableRppWLin_18_s25_c16, tableRppWLin_18_s25_c17, tableRppWLin_18_s25_c18, tableRppWLin_18_s25_c19].flatten

theorem tableRppWLin_18_s25_pass :
    ∀ e ∈ tableRppWLin_18_s25, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((9 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_18_s25, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s25_c0_pass e hel
  · exact tableRppWLin_18_s25_c1_pass e hel
  · exact tableRppWLin_18_s25_c2_pass e hel
  · exact tableRppWLin_18_s25_c3_pass e hel
  · exact tableRppWLin_18_s25_c4_pass e hel
  · exact tableRppWLin_18_s25_c5_pass e hel
  · exact tableRppWLin_18_s25_c6_pass e hel
  · exact tableRppWLin_18_s25_c7_pass e hel
  · exact tableRppWLin_18_s25_c8_pass e hel
  · exact tableRppWLin_18_s25_c9_pass e hel
  · exact tableRppWLin_18_s25_c10_pass e hel
  · exact tableRppWLin_18_s25_c11_pass e hel
  · exact tableRppWLin_18_s25_c12_pass e hel
  · exact tableRppWLin_18_s25_c13_pass e hel
  · exact tableRppWLin_18_s25_c14_pass e hel
  · exact tableRppWLin_18_s25_c15_pass e hel
  · exact tableRppWLin_18_s25_c16_pass e hel
  · exact tableRppWLin_18_s25_c17_pass e hel
  · exact tableRppWLin_18_s25_c18_pass e hel
  · exact tableRppWLin_18_s25_c19_pass e hel

def tableRppWLin_18_s26_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c0_pass :
    ∀ e ∈ tableRppWLin_18_s26_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1303), (18, 2, 1, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c1_pass :
    ∀ e ∈ tableRppWLin_18_s26_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1366), (18, 3, 1, 1366), (18, 3, 2, 1047)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c2_pass :
    ∀ e ∈ tableRppWLin_18_s26_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1374), (18, 4, 1, 1374), (18, 4, 2, 1374), (18, 4, 3, 1110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c3_pass :
    ∀ e ∈ tableRppWLin_18_s26_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1347), (18, 5, 1, 1347), (18, 5, 2, 1347), (18, 5, 3, 1347), (18, 5, 4, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c4_pass :
    ∀ e ∈ tableRppWLin_18_s26_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1304), (18, 6, 1, 1304), (18, 6, 2, 1304), (18, 6, 3, 1304), (18, 6, 4, 1304),
   (18, 6, 5, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c5_pass :
    ∀ e ∈ tableRppWLin_18_s26_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1248), (18, 7, 1, 1248), (18, 7, 2, 1248), (18, 7, 3, 1248), (18, 7, 4, 1248),
   (18, 7, 5, 1248), (18, 7, 6, 1048)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c6_pass :
    ∀ e ∈ tableRppWLin_18_s26_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1169), (18, 8, 1, 1169), (18, 8, 2, 1169), (18, 8, 3, 1169), (18, 8, 4, 1169),
   (18, 8, 5, 1169), (18, 8, 6, 1169), (18, 8, 7, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c7_pass :
    ∀ e ∈ tableRppWLin_18_s26_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1072), (18, 9, 1, 1072), (18, 9, 2, 1072), (18, 9, 3, 1072), (18, 9, 4, 1072),
   (18, 9, 5, 1072), (18, 9, 6, 1072), (18, 9, 7, 1072), (18, 9, 8, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c8_pass :
    ∀ e ∈ tableRppWLin_18_s26_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 957), (18, 10, 1, 957), (18, 10, 2, 957), (18, 10, 3, 957), (18, 10, 4, 957),
   (18, 10, 5, 957), (18, 10, 6, 957), (18, 10, 7, 957), (18, 10, 8, 957), (18, 10, 9, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c9_pass :
    ∀ e ∈ tableRppWLin_18_s26_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 832), (18, 11, 1, 832), (18, 11, 2, 832), (18, 11, 3, 832), (18, 11, 4, 832),
   (18, 11, 5, 832), (18, 11, 6, 832), (18, 11, 7, 832), (18, 11, 8, 832), (18, 11, 9, 832),
   (18, 11, 10, 701)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c10_pass :
    ∀ e ∈ tableRppWLin_18_s26_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 703), (18, 12, 1, 703), (18, 12, 2, 703), (18, 12, 3, 703), (18, 12, 4, 703),
   (18, 12, 5, 703), (18, 12, 6, 703), (18, 12, 7, 703), (18, 12, 8, 703), (18, 12, 9, 703),
   (18, 12, 10, 703), (18, 12, 11, 576)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c11_pass :
    ∀ e ∈ tableRppWLin_18_s26_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 570), (18, 13, 1, 570), (18, 13, 2, 570), (18, 13, 3, 570), (18, 13, 4, 570),
   (18, 13, 5, 570), (18, 13, 6, 570), (18, 13, 7, 570), (18, 13, 8, 570), (18, 13, 9, 570),
   (18, 13, 10, 570), (18, 13, 11, 570)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c12_pass :
    ∀ e ∈ tableRppWLin_18_s26_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 447)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c13_pass :
    ∀ e ∈ tableRppWLin_18_s26_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 433), (18, 14, 1, 433), (18, 14, 2, 433), (18, 14, 3, 433), (18, 14, 4, 433),
   (18, 14, 5, 433), (18, 14, 6, 433), (18, 14, 7, 433), (18, 14, 8, 433), (18, 14, 9, 433),
   (18, 14, 10, 433), (18, 14, 11, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c14_pass :
    ∀ e ∈ tableRppWLin_18_s26_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 433), (18, 14, 13, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c15_pass :
    ∀ e ∈ tableRppWLin_18_s26_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 302), (18, 15, 1, 302), (18, 15, 2, 302), (18, 15, 3, 302), (18, 15, 4, 302),
   (18, 15, 5, 302), (18, 15, 6, 302), (18, 15, 7, 302), (18, 15, 8, 302), (18, 15, 9, 302),
   (18, 15, 10, 302), (18, 15, 11, 302)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c16_pass :
    ∀ e ∈ tableRppWLin_18_s26_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 302), (18, 15, 13, 260), (18, 15, 14, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c17_pass :
    ∀ e ∈ tableRppWLin_18_s26_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 168), (18, 16, 2, 165), (18, 16, 3, 164), (18, 16, 4, 162),
   (18, 16, 5, 160), (18, 16, 6, 158), (18, 16, 7, 155), (18, 16, 8, 152), (18, 16, 9, 148),
   (18, 16, 10, 143), (18, 16, 11, 136)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c18_pass :
    ∀ e ∈ tableRppWLin_18_s26_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

def tableRppWLin_18_s26_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 127), (18, 16, 13, 113), (18, 16, 14, 90), (18, 16, 15, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s26_c19_pass :
    ∀ e ∈ tableRppWLin_18_s26_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 2 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s26_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num, show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [9/2, 11/1]`, `M = 256`. -/
def tableRppWLin_18_s26 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s26_c0, tableRppWLin_18_s26_c1, tableRppWLin_18_s26_c2, tableRppWLin_18_s26_c3, tableRppWLin_18_s26_c4, tableRppWLin_18_s26_c5, tableRppWLin_18_s26_c6, tableRppWLin_18_s26_c7, tableRppWLin_18_s26_c8, tableRppWLin_18_s26_c9, tableRppWLin_18_s26_c10, tableRppWLin_18_s26_c11, tableRppWLin_18_s26_c12, tableRppWLin_18_s26_c13, tableRppWLin_18_s26_c14, tableRppWLin_18_s26_c15, tableRppWLin_18_s26_c16, tableRppWLin_18_s26_c17, tableRppWLin_18_s26_c18, tableRppWLin_18_s26_c19].flatten

theorem tableRppWLin_18_s26_pass :
    ∀ e ∈ tableRppWLin_18_s26, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ) / 2) ((11 : ℚ)) := by
  intro e he
  simp only [tableRppWLin_18_s26, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s26_c0_pass e hel
  · exact tableRppWLin_18_s26_c1_pass e hel
  · exact tableRppWLin_18_s26_c2_pass e hel
  · exact tableRppWLin_18_s26_c3_pass e hel
  · exact tableRppWLin_18_s26_c4_pass e hel
  · exact tableRppWLin_18_s26_c5_pass e hel
  · exact tableRppWLin_18_s26_c6_pass e hel
  · exact tableRppWLin_18_s26_c7_pass e hel
  · exact tableRppWLin_18_s26_c8_pass e hel
  · exact tableRppWLin_18_s26_c9_pass e hel
  · exact tableRppWLin_18_s26_c10_pass e hel
  · exact tableRppWLin_18_s26_c11_pass e hel
  · exact tableRppWLin_18_s26_c12_pass e hel
  · exact tableRppWLin_18_s26_c13_pass e hel
  · exact tableRppWLin_18_s26_c14_pass e hel
  · exact tableRppWLin_18_s26_c15_pass e hel
  · exact tableRppWLin_18_s26_c16_pass e hel
  · exact tableRppWLin_18_s26_c17_pass e hel
  · exact tableRppWLin_18_s26_c18_pass e hel
  · exact tableRppWLin_18_s26_c19_pass e hel

def tableRppWLin_18_s27_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c0_pass :
    ∀ e ∈ tableRppWLin_18_s27_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1302), (18, 2, 1, 865)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c1_pass :
    ∀ e ∈ tableRppWLin_18_s27_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1393), (18, 3, 1, 1393), (18, 3, 2, 1046)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c2_pass :
    ∀ e ∈ tableRppWLin_18_s27_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1421), (18, 4, 1, 1421), (18, 4, 2, 1421), (18, 4, 3, 1137)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c3_pass :
    ∀ e ∈ tableRppWLin_18_s27_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1400), (18, 5, 1, 1400), (18, 5, 2, 1400), (18, 5, 3, 1400), (18, 5, 4, 1165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c4_pass :
    ∀ e ∈ tableRppWLin_18_s27_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1348), (18, 6, 1, 1348), (18, 6, 2, 1348), (18, 6, 3, 1348), (18, 6, 4, 1348),
   (18, 6, 5, 1144)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c5_pass :
    ∀ e ∈ tableRppWLin_18_s27_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1272), (18, 7, 1, 1272), (18, 7, 2, 1272), (18, 7, 3, 1272), (18, 7, 4, 1272),
   (18, 7, 5, 1272), (18, 7, 6, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c6_pass :
    ∀ e ∈ tableRppWLin_18_s27_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1179), (18, 8, 1, 1179), (18, 8, 2, 1179), (18, 8, 3, 1179), (18, 8, 4, 1179),
   (18, 8, 5, 1179), (18, 8, 6, 1179), (18, 8, 7, 1016)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c7_pass :
    ∀ e ∈ tableRppWLin_18_s27_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1073), (18, 9, 1, 1073), (18, 9, 2, 1073), (18, 9, 3, 1073), (18, 9, 4, 1073),
   (18, 9, 5, 1073), (18, 9, 6, 1073), (18, 9, 7, 1073), (18, 9, 8, 923)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c8_pass :
    ∀ e ∈ tableRppWLin_18_s27_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 955), (18, 10, 1, 955), (18, 10, 2, 955), (18, 10, 3, 955), (18, 10, 4, 955),
   (18, 10, 5, 955), (18, 10, 6, 955), (18, 10, 7, 955), (18, 10, 8, 955), (18, 10, 9, 817)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c9_pass :
    ∀ e ∈ tableRppWLin_18_s27_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 828), (18, 11, 1, 828), (18, 11, 2, 828), (18, 11, 3, 828), (18, 11, 4, 828),
   (18, 11, 5, 828), (18, 11, 6, 828), (18, 11, 7, 828), (18, 11, 8, 828), (18, 11, 9, 828),
   (18, 11, 10, 699)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c10_pass :
    ∀ e ∈ tableRppWLin_18_s27_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 695), (18, 12, 1, 695), (18, 12, 2, 695), (18, 12, 3, 695), (18, 12, 4, 695),
   (18, 12, 5, 695), (18, 12, 6, 695), (18, 12, 7, 695), (18, 12, 8, 695), (18, 12, 9, 695),
   (18, 12, 10, 695), (18, 12, 11, 572)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c11_pass :
    ∀ e ∈ tableRppWLin_18_s27_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 561), (18, 13, 1, 561), (18, 13, 2, 561), (18, 13, 3, 561), (18, 13, 4, 561),
   (18, 13, 5, 561), (18, 13, 6, 561), (18, 13, 7, 561), (18, 13, 8, 561), (18, 13, 9, 561),
   (18, 13, 10, 561), (18, 13, 11, 561)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c12_pass :
    ∀ e ∈ tableRppWLin_18_s27_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c13_pass :
    ∀ e ∈ tableRppWLin_18_s27_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 427), (18, 14, 1, 427), (18, 14, 2, 427), (18, 14, 3, 427), (18, 14, 4, 427),
   (18, 14, 5, 427), (18, 14, 6, 427), (18, 14, 7, 427), (18, 14, 8, 427), (18, 14, 9, 427),
   (18, 14, 10, 427), (18, 14, 11, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c14_pass :
    ∀ e ∈ tableRppWLin_18_s27_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 427), (18, 14, 13, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c15_pass :
    ∀ e ∈ tableRppWLin_18_s27_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 298), (18, 15, 1, 298), (18, 15, 2, 298), (18, 15, 3, 298), (18, 15, 4, 298),
   (18, 15, 5, 298), (18, 15, 6, 298), (18, 15, 7, 298), (18, 15, 8, 298), (18, 15, 9, 298),
   (18, 15, 10, 298), (18, 15, 11, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c16_pass :
    ∀ e ∈ tableRppWLin_18_s27_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 298), (18, 15, 13, 255), (18, 15, 14, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c17_pass :
    ∀ e ∈ tableRppWLin_18_s27_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 164), (18, 16, 2, 163), (18, 16, 3, 161), (18, 16, 4, 160),
   (18, 16, 5, 158), (18, 16, 6, 156), (18, 16, 7, 153), (18, 16, 8, 150), (18, 16, 9, 146),
   (18, 16, 10, 141), (18, 16, 11, 134)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c18_pass :
    ∀ e ∈ tableRppWLin_18_s27_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s27_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 124), (18, 16, 13, 110), (18, 16, 14, 87), (18, 16, 15, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s27_c19_pass :
    ∀ e ∈ tableRppWLin_18_s27_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 9 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s27_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [9/1, 63/5]`, `M = 256`. -/
def tableRppWLin_18_s27 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s27_c0, tableRppWLin_18_s27_c1, tableRppWLin_18_s27_c2, tableRppWLin_18_s27_c3, tableRppWLin_18_s27_c4, tableRppWLin_18_s27_c5, tableRppWLin_18_s27_c6, tableRppWLin_18_s27_c7, tableRppWLin_18_s27_c8, tableRppWLin_18_s27_c9, tableRppWLin_18_s27_c10, tableRppWLin_18_s27_c11, tableRppWLin_18_s27_c12, tableRppWLin_18_s27_c13, tableRppWLin_18_s27_c14, tableRppWLin_18_s27_c15, tableRppWLin_18_s27_c16, tableRppWLin_18_s27_c17, tableRppWLin_18_s27_c18, tableRppWLin_18_s27_c19].flatten

theorem tableRppWLin_18_s27_pass :
    ∀ e ∈ tableRppWLin_18_s27, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((9 : ℚ)) ((63 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_18_s27, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s27_c0_pass e hel
  · exact tableRppWLin_18_s27_c1_pass e hel
  · exact tableRppWLin_18_s27_c2_pass e hel
  · exact tableRppWLin_18_s27_c3_pass e hel
  · exact tableRppWLin_18_s27_c4_pass e hel
  · exact tableRppWLin_18_s27_c5_pass e hel
  · exact tableRppWLin_18_s27_c6_pass e hel
  · exact tableRppWLin_18_s27_c7_pass e hel
  · exact tableRppWLin_18_s27_c8_pass e hel
  · exact tableRppWLin_18_s27_c9_pass e hel
  · exact tableRppWLin_18_s27_c10_pass e hel
  · exact tableRppWLin_18_s27_c11_pass e hel
  · exact tableRppWLin_18_s27_c12_pass e hel
  · exact tableRppWLin_18_s27_c13_pass e hel
  · exact tableRppWLin_18_s27_c14_pass e hel
  · exact tableRppWLin_18_s27_c15_pass e hel
  · exact tableRppWLin_18_s27_c16_pass e hel
  · exact tableRppWLin_18_s27_c17_pass e hel
  · exact tableRppWLin_18_s27_c18_pass e hel
  · exact tableRppWLin_18_s27_c19_pass e hel

def tableRppWLin_18_s28_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c0_pass :
    ∀ e ∈ tableRppWLin_18_s28_c0, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1302), (18, 2, 1, 865)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c1_pass :
    ∀ e ∈ tableRppWLin_18_s28_c1, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1393), (18, 3, 1, 1393), (18, 3, 2, 1046)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c2_pass :
    ∀ e ∈ tableRppWLin_18_s28_c2, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1421), (18, 4, 1, 1421), (18, 4, 2, 1421), (18, 4, 3, 1137)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c3_pass :
    ∀ e ∈ tableRppWLin_18_s28_c3, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1403), (18, 5, 1, 1403), (18, 5, 2, 1403), (18, 5, 3, 1403), (18, 5, 4, 1165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c4_pass :
    ∀ e ∈ tableRppWLin_18_s28_c4, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1353), (18, 6, 1, 1353), (18, 6, 2, 1353), (18, 6, 3, 1353), (18, 6, 4, 1353),
   (18, 6, 5, 1147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c5_pass :
    ∀ e ∈ tableRppWLin_18_s28_c5, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1277), (18, 7, 1, 1277), (18, 7, 2, 1277), (18, 7, 3, 1277), (18, 7, 4, 1277),
   (18, 7, 5, 1277), (18, 7, 6, 1097)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c6_pass :
    ∀ e ∈ tableRppWLin_18_s28_c6, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1183), (18, 8, 1, 1183), (18, 8, 2, 1183), (18, 8, 3, 1183), (18, 8, 4, 1183),
   (18, 8, 5, 1183), (18, 8, 6, 1183), (18, 8, 7, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c7_pass :
    ∀ e ∈ tableRppWLin_18_s28_c7, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 1075), (18, 9, 1, 1075), (18, 9, 2, 1075), (18, 9, 3, 1075), (18, 9, 4, 1075),
   (18, 9, 5, 1075), (18, 9, 6, 1075), (18, 9, 7, 1075), (18, 9, 8, 927)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c8_pass :
    ∀ e ∈ tableRppWLin_18_s28_c8, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 955), (18, 10, 1, 955), (18, 10, 2, 955), (18, 10, 3, 955), (18, 10, 4, 955),
   (18, 10, 5, 955), (18, 10, 6, 955), (18, 10, 7, 955), (18, 10, 8, 955), (18, 10, 9, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c9_pass :
    ∀ e ∈ tableRppWLin_18_s28_c9, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 828), (18, 11, 1, 828), (18, 11, 2, 828), (18, 11, 3, 828), (18, 11, 4, 828),
   (18, 11, 5, 828), (18, 11, 6, 828), (18, 11, 7, 828), (18, 11, 8, 828), (18, 11, 9, 828),
   (18, 11, 10, 699)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c10_pass :
    ∀ e ∈ tableRppWLin_18_s28_c10, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 695), (18, 12, 1, 695), (18, 12, 2, 695), (18, 12, 3, 695), (18, 12, 4, 695),
   (18, 12, 5, 695), (18, 12, 6, 695), (18, 12, 7, 695), (18, 12, 8, 695), (18, 12, 9, 695),
   (18, 12, 10, 695), (18, 12, 11, 572)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c11_pass :
    ∀ e ∈ tableRppWLin_18_s28_c11, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 561), (18, 13, 1, 561), (18, 13, 2, 561), (18, 13, 3, 561), (18, 13, 4, 561),
   (18, 13, 5, 561), (18, 13, 6, 561), (18, 13, 7, 561), (18, 13, 8, 561), (18, 13, 9, 561),
   (18, 13, 10, 561), (18, 13, 11, 561)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c12_pass :
    ∀ e ∈ tableRppWLin_18_s28_c12, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c13_pass :
    ∀ e ∈ tableRppWLin_18_s28_c13, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 427), (18, 14, 1, 427), (18, 14, 2, 427), (18, 14, 3, 427), (18, 14, 4, 427),
   (18, 14, 5, 427), (18, 14, 6, 427), (18, 14, 7, 427), (18, 14, 8, 427), (18, 14, 9, 427),
   (18, 14, 10, 427), (18, 14, 11, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c14_pass :
    ∀ e ∈ tableRppWLin_18_s28_c14, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 427), (18, 14, 13, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c15_pass :
    ∀ e ∈ tableRppWLin_18_s28_c15, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 298), (18, 15, 1, 298), (18, 15, 2, 298), (18, 15, 3, 298), (18, 15, 4, 298),
   (18, 15, 5, 298), (18, 15, 6, 298), (18, 15, 7, 298), (18, 15, 8, 298), (18, 15, 9, 298),
   (18, 15, 10, 298), (18, 15, 11, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c16_pass :
    ∀ e ∈ tableRppWLin_18_s28_c16, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 298), (18, 15, 13, 255), (18, 15, 14, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c17_pass :
    ∀ e ∈ tableRppWLin_18_s28_c17, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c17 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 165), (18, 16, 1, 164), (18, 16, 2, 163), (18, 16, 3, 161), (18, 16, 4, 160),
   (18, 16, 5, 158), (18, 16, 6, 156), (18, 16, 7, 153), (18, 16, 8, 150), (18, 16, 9, 146),
   (18, 16, 10, 141), (18, 16, 11, 134)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c18_pass :
    ∀ e ∈ tableRppWLin_18_s28_c18, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c18 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

def tableRppWLin_18_s28_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 124), (18, 16, 13, 110), (18, 16, 14, 87), (18, 16, 15, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem tableRppWLin_18_s28_c19_pass :
    ∀ e ∈ tableRppWLin_18_s28_c19, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  have h := rppPassTableFastWLinQ_sound 256 2 256 11 1 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableRppWLin_18_s28_c19 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((11 : ℚ)) by norm_num, show (((63 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) = ((63 : ℚ) / 5) by norm_num] at h

/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [11/1, 63/5]`, `M = 256`. -/
def tableRppWLin_18_s28 : List (ℕ × ℕ × ℕ × ℕ) :=
  [tableRppWLin_18_s28_c0, tableRppWLin_18_s28_c1, tableRppWLin_18_s28_c2, tableRppWLin_18_s28_c3, tableRppWLin_18_s28_c4, tableRppWLin_18_s28_c5, tableRppWLin_18_s28_c6, tableRppWLin_18_s28_c7, tableRppWLin_18_s28_c8, tableRppWLin_18_s28_c9, tableRppWLin_18_s28_c10, tableRppWLin_18_s28_c11, tableRppWLin_18_s28_c12, tableRppWLin_18_s28_c13, tableRppWLin_18_s28_c14, tableRppWLin_18_s28_c15, tableRppWLin_18_s28_c16, tableRppWLin_18_s28_c17, tableRppWLin_18_s28_c18, tableRppWLin_18_s28_c19].flatten

theorem tableRppWLin_18_s28_pass :
    ∀ e ∈ tableRppWLin_18_s28, RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 ((11 : ℚ)) ((63 : ℚ) / 5) := by
  intro e he
  simp only [tableRppWLin_18_s28, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨l, hl, hel⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s28_c0_pass e hel
  · exact tableRppWLin_18_s28_c1_pass e hel
  · exact tableRppWLin_18_s28_c2_pass e hel
  · exact tableRppWLin_18_s28_c3_pass e hel
  · exact tableRppWLin_18_s28_c4_pass e hel
  · exact tableRppWLin_18_s28_c5_pass e hel
  · exact tableRppWLin_18_s28_c6_pass e hel
  · exact tableRppWLin_18_s28_c7_pass e hel
  · exact tableRppWLin_18_s28_c8_pass e hel
  · exact tableRppWLin_18_s28_c9_pass e hel
  · exact tableRppWLin_18_s28_c10_pass e hel
  · exact tableRppWLin_18_s28_c11_pass e hel
  · exact tableRppWLin_18_s28_c12_pass e hel
  · exact tableRppWLin_18_s28_c13_pass e hel
  · exact tableRppWLin_18_s28_c14_pass e hel
  · exact tableRppWLin_18_s28_c15_pass e hel
  · exact tableRppWLin_18_s28_c16_pass e hel
  · exact tableRppWLin_18_s28_c17_pass e hel
  · exact tableRppWLin_18_s28_c18_pass e hel
  · exact tableRppWLin_18_s28_c19_pass e hel

/-- Master list of verified `(n, W_lo, W_hi, rows)` linear-metric slices (`n = 18`, `M = 256`). -/
def rppWLinSliceTables : List (ℕ × ℚ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (18, (7 : ℚ) / 10, (9 : ℚ) / 10, tableRppWLin_18_s0),
  (18, (7 : ℚ) / 10, (1 : ℚ), tableRppWLin_18_s1),
  (18, (9 : ℚ) / 10, (1 : ℚ), tableRppWLin_18_s2),
  (18, (1 : ℚ), (23 : ℚ) / 20, tableRppWLin_18_s3),
  (18, (23 : ℚ) / 20, (5 : ℚ) / 4, tableRppWLin_18_s4),
  (18, (5 : ℚ) / 4, (27 : ℚ) / 20, tableRppWLin_18_s5),
  (18, (27 : ℚ) / 20, (7 : ℚ) / 5, tableRppWLin_18_s6),
  (18, (7 : ℚ) / 5, (29 : ℚ) / 20, tableRppWLin_18_s7),
  (18, (29 : ℚ) / 20, (3 : ℚ) / 2, tableRppWLin_18_s8),
  (18, (3 : ℚ) / 2, (31 : ℚ) / 20, tableRppWLin_18_s9),
  (18, (31 : ℚ) / 20, (8 : ℚ) / 5, tableRppWLin_18_s10),
  (18, (8 : ℚ) / 5, (33 : ℚ) / 20, tableRppWLin_18_s11),
  (18, (33 : ℚ) / 20, (17 : ℚ) / 10, tableRppWLin_18_s12),
  (18, (33 : ℚ) / 20, (7 : ℚ) / 4, tableRppWLin_18_s13),
  (18, (17 : ℚ) / 10, (7 : ℚ) / 4, tableRppWLin_18_s14),
  (18, (7 : ℚ) / 4, (37 : ℚ) / 20, tableRppWLin_18_s15),
  (18, (37 : ℚ) / 20, (39 : ℚ) / 20, tableRppWLin_18_s16),
  (18, (37 : ℚ) / 20, (2 : ℚ), tableRppWLin_18_s17),
  (18, (39 : ℚ) / 20, (21 : ℚ) / 10, tableRppWLin_18_s18),
  (18, (2 : ℚ), (9 : ℚ) / 4, tableRppWLin_18_s19),
  (18, (21 : ℚ) / 10, (23 : ℚ) / 10, tableRppWLin_18_s20),
  (18, (9 : ℚ) / 4, (29 : ℚ) / 10, tableRppWLin_18_s21),
  (18, (23 : ℚ) / 10, (14 : ℚ) / 5, tableRppWLin_18_s22),
  (18, (14 : ℚ) / 5, (9 : ℚ) / 2, tableRppWLin_18_s23),
  (18, (29 : ℚ) / 10, (9 : ℚ) / 2, tableRppWLin_18_s24),
  (18, (9 : ℚ) / 2, (9 : ℚ), tableRppWLin_18_s25),
  (18, (9 : ℚ) / 2, (11 : ℚ), tableRppWLin_18_s26),
  (18, (9 : ℚ), (63 : ℚ) / 5, tableRppWLin_18_s27),
  (18, (11 : ℚ), (63 : ℚ) / 5, tableRppWLin_18_s28)
]

/-- Global soundness of `rppWLinSliceTables`. -/
theorem rppAllOKWLinQ_table_sound :
    ∀ entry ∈ rppWLinSliceTables, ∀ e ∈ entry.2.2.2,
      RppAllOKWLinQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 256 entry.2.1 entry.2.2.1 := by
  intro entry hentry e he
  simp only [rppWLinSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppWLin_18_s0_pass e he
  · exact tableRppWLin_18_s1_pass e he
  · exact tableRppWLin_18_s2_pass e he
  · exact tableRppWLin_18_s3_pass e he
  · exact tableRppWLin_18_s4_pass e he
  · exact tableRppWLin_18_s5_pass e he
  · exact tableRppWLin_18_s6_pass e he
  · exact tableRppWLin_18_s7_pass e he
  · exact tableRppWLin_18_s8_pass e he
  · exact tableRppWLin_18_s9_pass e he
  · exact tableRppWLin_18_s10_pass e he
  · exact tableRppWLin_18_s11_pass e he
  · exact tableRppWLin_18_s12_pass e he
  · exact tableRppWLin_18_s13_pass e he
  · exact tableRppWLin_18_s14_pass e he
  · exact tableRppWLin_18_s15_pass e he
  · exact tableRppWLin_18_s16_pass e he
  · exact tableRppWLin_18_s17_pass e he
  · exact tableRppWLin_18_s18_pass e he
  · exact tableRppWLin_18_s19_pass e he
  · exact tableRppWLin_18_s20_pass e he
  · exact tableRppWLin_18_s21_pass e he
  · exact tableRppWLin_18_s22_pass e he
  · exact tableRppWLin_18_s23_pass e he
  · exact tableRppWLin_18_s24_pass e he
  · exact tableRppWLin_18_s25_pass e he
  · exact tableRppWLin_18_s26_pass e he
  · exact tableRppWLin_18_s27_pass e he
  · exact tableRppWLin_18_s28_pass e he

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

end LonelyRunner.BudgetTablesWLin18
